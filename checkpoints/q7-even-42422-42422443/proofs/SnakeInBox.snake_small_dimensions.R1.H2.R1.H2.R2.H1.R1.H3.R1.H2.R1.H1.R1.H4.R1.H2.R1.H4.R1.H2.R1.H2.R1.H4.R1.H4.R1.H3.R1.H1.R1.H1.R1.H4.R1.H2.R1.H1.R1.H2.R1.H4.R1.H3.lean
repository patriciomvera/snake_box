import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s40901 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408175) (lf 155655) (lf 155655)) (node (lf 15906349229) (lf 102265051545658) (lf 15906349229) (lf 15906349229)) (node (lf 3763487111394867298310) (lf 74774777298952) (lf 3763487111394867298310) (lf 3763487111394867298310)) (node (lf 8121016421) (lf 1062937480238071840) (lf 8121016421) (lf 8121016421))) (node (node (lf 97317584773257) (lf 107212585435160) (lf 97317584773257) (lf 97317584773257)) (node (lf 1532083) (lf 1080969473886257176) (lf 1532083) (lf 1532083)) (node (lf 5704933395) (lf 103366106153020) (lf 5704933395) (lf 5704933395)) (node (lf 140203773255855) (lf 8191345264005464424508) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121506840682651) (lf 131951999082526) (lf 121506840682651) (lf 121506840682651)) (node (lf 138001528610971) (lf 131956831649894) (lf 138001528610971) (lf 138001528610971)) (node (lf 8255168603) (lf 999920071542030428) (lf 8255168603) (lf 8255168603)) (lf 13872528070710259515448)) (node (node (lf 1306097771362959395) (lf 1008913531800387648) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 1581121) (lf 1144046259230720058) (lf 1581121) (lf 1581121)) (node (lf 9371954918370892693662) (lf 9445795890026731372552) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358887615))) (node (node (node (lf 2617319431) (lf 3440955) (lf 2617319431) (lf 2617319431)) (node (lf 16040452263) (lf 1116985076229275688) (lf 16040452263) (lf 16040452263)) (node (lf 44535120437257) (lf 135800021450778) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 8191201142220318539824) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 126456924602470) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 1035920283741765672) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 990899682174271556) (lf 14295916741) (lf 14295916741)) (node (lf 958515) (lf 999906875724660804) (lf 958515) (lf 958515))) (node (node (lf 105014166282395) (lf 1144021519011135528) (lf 105014166282395) (lf 105014166282395)) (node (lf 558479892791328812) (lf 9298275992726942973982) (lf 558479892791328812) (lf 558479892791328812)) (node (lf 68725987057755) (lf 6936696422425988169736) (lf 68725987057755) (lf 68725987057755)) (lf 17114816731)) (node (node (lf 3154452519) (lf 1144024269602144328) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228420168508112928) (lf 1080980472223924296) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 141302345490653) (lf 8191237158922709663770) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590881))) (node (node (node (lf 39584029286406) (lf 3539287) (lf 39584029286406) (lf 39584029286406)) (node (lf 35187660783656) (lf 900825488254632000) (lf 35187660783656) (lf 35187660783656)) (node (lf 1925325) (lf 999897534305124384) (lf 1925325) (lf 1925325)) (node (lf 139104396091627) (lf 990888681219424304) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1677910025) (lf 1035935126880305176) (lf 1677910025) (lf 1677910025)) (node (lf 3825639465) (lf 131953073553454) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 990900775847247923) (lf 14430036119) (lf 14430036119)) (node (lf 1859763) (lf 1062958370958999622) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293663) (lf 954870335063883822) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 1144046258022760488) (lf 139101174472877) (lf 139101174472877)) (node (lf 121510330736797) (lf 9445525674049088651272) (lf 121510330736797) (lf 121510330736797)) (lf 114852675792886373586534460)) (node (node (lf 3825541129) (lf 1026943873429831776) (lf 3825541129) (lf 3825541129)) (node (lf 141300197630113) (lf 9372081006510169096264) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 8781650062872800903194) (lf 15772475619) (lf 15772475619)) (lf 141304224751809))) (node (node (node (lf 7379454317793767399558) (lf 3408249) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751733905) (lf 1144037460319125600) (lf 106114751733905) (lf 106114751733905)) (node (lf 6375989319) (lf 990890336124108848) (lf 6375989319) (lf 6375989319)) (node (lf 567514583058399310) (lf 8117450201319434911804) (lf 567514583058399310) (lf 567514583058399310))) (node (node (lf 49481915785234) (lf 126456924700774) (lf 49481915785234) (lf 49481915785234)) (node (lf 12416524441) (lf 1035937875927810120) (lf 12416524441) (lf 12416524441)) (node (lf 16711852233) (lf 135804450734160) (lf 16711852233) (lf 16711852233)) (node (lf 16980549861) (lf 1153042459476590672) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521223381137) (lf 131954483036212) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341807) (lf 1117024660526923820) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418591) (lf 8707754990291166740488) (lf 69825364418591) (lf 69825364418591)) (lf 139104127525053)) (node (node (lf 15704998062) (lf 136355549569144) (lf 15704998062) (lf 15704998062)) (node (lf 55531042054213) (lf 1135043461646352504) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 9445579730438756728864) (lf 1892455) (lf 1892455)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 1360121175547961382) (lf 123155772473440) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8486466157489772093634) (lf 999897532694511624) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121016361) (lf 8707854082677108604960) (lf 8121016361) (lf 8121016361))) (node (node (lf 679955) (lf 107213659177000) (lf 679955) (lf 679955)) (node (lf 11363716799950966136882) (lf 1135039057694261272) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916691) (lf 999902477677985843) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 8781650081564498575420) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120957017759898) (lf 878296496611885096) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738222026805) (lf 139654084132990) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967087323) (lf 1071978764487606323) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284664)) (node (node (lf 15369412777) (lf 131954483134528) (lf 15369412777) (lf 15369412777)) (node (lf 70922862583857) (lf 9371846814931498893376) (lf 70922862583857) (lf 70922862583857)) (node (lf 70925010329693) (lf 7305631313796454940698) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099734106334))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 1116987275252531244) (lf 16040452263) (lf 16040452263)) (node (lf 110514274869385) (lf 806241101060374560) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943843) (lf 882802289357127728) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838725143) (lf 138551552508028) (lf 5838725143) (lf 5838725143)) (node (lf 1564851) (lf 1144006674798854184) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 1112511166905303108) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 8191345268403510935620) (lf 2056437) (lf 2056437))) (node (node (lf 12819112095) (lf 900827139401121836) (lf 12819112095) (lf 12819112095)) (node (lf 106115557187741) (lf 1080973873006575656) (lf 106115557187741) (lf 106115557187741)) (node (lf 68176164135002) (lf 8117288043145546956808) (lf 68176164135002) (lf 68176164135002)) (lf 2072701)) (node (node (lf 11745435815) (lf 1035944475614822484) (lf 11745435815) (lf 11745435815)) (node (lf 106115691323553) (lf 1080987069293789256) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490593) (lf 8117459189826991996954) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002361))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751783081) (lf 1135012668878323776) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794243) (lf 1153009474127421472) (lf 1794243) (lf 1794243)) (node (lf 139104396091565) (lf 1153018270220681264) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520954929289) (lf 1144021517937393688) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543129) (lf 131953476206644) (lf 4362543129) (lf 4362543129)) (node (lf 14430150857) (lf 1112511167039520838) (lf 14430150857) (lf 14430150857)) (node (lf 8121131093) (lf 8707854103567829532742) (lf 8121131093) (lf 8121131093))) (node (node (lf 52780853370910) (lf 131954482987054) (lf 52780853370910) (lf 52780853370910)) (node (lf 139100905971869) (lf 9371810775139363586092) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265136760400524181660) (lf 8191201120230085984264) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139105067180253)) (node (node (lf 97318121824393) (lf 1117015865977405536) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595480224) (lf 9150621006130030886998) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 59930162520133) (lf 7305703374689027883040) (lf 59930162520133) (lf 59930162520133)) (lf 141303956250849))) (node (node (node (lf 11745353873) (lf 3539321) (lf 11745353873) (lf 11745353873)) (node (lf 7084346957107568115856) (lf 136355549151352) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16040714439) (lf 1071955129416925232) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 9445615774628938547260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120407194837147) (lf 138551552606332) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 1144024266984898632) (lf 1531963) (lf 1531963)) (node (lf 15101141145) (lf 129749620490291) (lf 15101141145) (lf 15101141145)) (node (lf 16443547829) (lf 1071986461069115472) (lf 16443547829) (lf 16443547829))) (node (node (lf 123705863938193) (lf 878307492936286266) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523341871) (lf 1080973873409228846) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 999873890375827464) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513899808129212)) (node (node (lf 7315267629) (lf 1144050657881211000) (lf 7315267629) (lf 7315267629)) (node (lf 125908377215173) (lf 98418102820912) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 8191237162221244547104) (lf 7449927719) (lf 7449927719)) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 136349912006776) (lf 11879702695) (lf 11879702695)) (node (lf 1646665) (lf 1153019920025387016) (lf 1646665) (lf 1646665)) (node (lf 6778593321) (lf 8781650066171335786528) (lf 6778593321) (lf 6778593321))) (node (node (lf 14161240211) (lf 107214464483380) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925874) (lf 1008893188419354654) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1744981) (lf 891820483057057843) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 9445804925813288452156) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120958896832669) (lf 900827139132686376) (lf 120958896832669) (lf 120958896832669)) (node (lf 68723570860085) (lf 8486276979910565527582) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070931) (lf 1071986465699643500) (lf 14967070931) (lf 14967070931)) (lf 8389615675)) (node (node (lf 15369412741) (lf 954873085252239432) (lf 15369412741) (lf 15369412741)) (node (lf 70922862567457) (lf 1080987068756918336) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010329633) (lf 8707583863400931000346) (lf 70925010329633) (lf 70925010329633)) (lf 9408965512754617893054))) (node (node (node (lf 1237127) (lf 3522881) (lf 1237127) (lf 1237127)) (node (lf 35737416622125) (lf 864790094165835828) (lf 35737416622125) (lf 35737416622125)) (node (lf 647235) (lf 1112496870838009888) (lf 647235) (lf 647235)) (node (lf 2056427) (lf 8781532981377116962864) (lf 2056427) (lf 2056427))) (node (node (lf 14429659287) (lf 878297595049787416) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 900814493943660588) (lf 1564823) (lf 1564823)) (node (lf 52232641470535) (lf 1071964475467087940) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056439) (lf 8707863109667572662340) (lf 2056439) (lf 2056439))) (node (node (lf 12819095707) (lf 131952938606636) (lf 12819095707) (lf 12819095707)) (node (lf 139100906021045) (lf 9298167911833444024360) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103053766869) (lf 6936768480020026228744) (lf 139103053766869) (lf 139103053766869)) (lf 70926889361469)) (node (node (lf 15503515783) (lf 1144030866671910996) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171361) (lf 9150611991234194735176) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248821409) (lf 9445624763136495632410) (lf 17248821409) (lf 17248821409)) (lf 141304358969585))) (node (node (node (lf 92919001391241) (lf 3457387) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607919) (lf 1117002668415320136) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832738501) (lf 891809487940640816) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167116) (lf 9445723854422925869104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10805780617) (lf 107214464581684) (lf 10805780617) (lf 10805780617)) (node (lf 8120639513) (lf 900825489059938368) (lf 8120639513) (lf 8120639513)) (node (lf 16711950551) (lf 1071965574978715718) (lf 16711950551) (lf 16711950551)) (node (lf 8389566517) (lf 8781650087062056714310) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357631633) (lf 878304193998700596) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401632412) (lf 9371846803936382615596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298167940976408625308) (lf 8117450172732132589576) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224719069)) (node (node (lf 101716705222793) (lf 131956697751652) (lf 101716705222793) (lf 101716705222793)) (node (lf 581699) (lf 1117024664016584800) (lf 581699) (lf 581699)) (node (lf 130307497681093) (lf 8781442900588476366880) (lf 130307497681093) (lf 130307497681093)) (lf 9482770506747171700960))) (node (node (node (lf 95668115996806) (lf 3441021) (lf 95668115996806) (lf 95668115996806)) (node (lf 8855301943827497287824) (lf 1144052853481914492) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1958095) (lf 1153018270221000752) (lf 1958095) (lf 1958095)) (node (lf 140203907735759) (lf 8707755018878469062716) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120409073901723) (lf 878304192522305566) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341499) (lf 1008923974744932438) (lf 12819341499) (lf 12819341499)) (node (lf 1008923978503880856) (lf 130853897093200) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1040503) (lf 8781650099156684619868) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454617) (lf 1008913531397734458) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 9371810779537410097204) (lf 12953575583) (lf 12953575583)) (node (lf 122610245099679) (lf 8191345235418162102280) (lf 122610245099679) (lf 122610245099679)) (lf 70927023726687)) (node (node (lf 12685025453) (lf 864774701003046936) (lf 12685025453) (lf 12685025453)) (node (lf 8412634141899923931268) (lf 882803942382665736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 891800692518862880) (lf 131407143526599) (lf 131407143526599)) (lf 3408159)))) (node (node (node (node (lf 13221568645) (lf 3506487) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 1144001176435408926) (lf 11879702695) (lf 11879702695)) (node (lf 5436416071) (lf 806241100657721370) (lf 5436416071) (lf 5436416071)) (node (lf 7449976939) (lf 7231970450385677025328) (lf 7449976939) (lf 7449976939))) (node (node (lf 5637341202) (lf 116561319952468) (lf 5637341202) (lf 5637341202)) (node (lf 417815) (lf 783718704608559144) (lf 417815) (lf 417815)) (node (lf 7852499029) (lf 107764152664132) (lf 7852499029) (lf 7852499029)) (node (lf 1153054011731837104) (lf 8707755023276515573828) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10551960982613844549658) (lf 1035935127954047016) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 68723839311917) (lf 1080987066475216926) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846119067) (lf 7231817306008113594376) (lf 16846119067) (lf 16846119067)) (lf 16980599019)) (node (node (lf 125356406538372) (lf 1035937878545055816) (lf 125356406538372) (lf 125356406538372)) (node (lf 96718788228421268288241712) (lf 1080990367291850816) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010214945) (lf 9445525683944693301274) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841345))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 288257317273960488) (lf 1008908580776837178) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 58280156708930) (lf 98417028759584) (lf 58280156708930) (lf 58280156708930)) (node (lf 59930498072620) (lf 8191246178216592326704) (lf 59930498072620) (lf 59930498072620))) (node (node (lf 14429708439) (lf 954870333587488792) (lf 14429708439) (lf 14429708439)) (node (lf 2023575) (lf 1135001674567352364) (lf 2023575) (lf 2023575)) (node (lf 14967038163) (lf 108857020432435) (lf 14967038163) (lf 14967038163)) (node (lf 2056419) (lf 9445795923012080205892) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140627843104918) (lf 878300895061114926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138605) (lf 9150611973642008690728) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890928797) (lf 8117360100739585015816) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658419772)) (node (node (lf 2751782921) (lf 131955758227542) (lf 2751782921) (lf 2751782921)) (node (lf 141300197728417) (lf 9371981927318366765128) (lf 141300197728417) (lf 141300197728417)) (node (lf 7181475939) (lf 1071941381092147226) (lf 7181475939) (lf 7181475939)) (lf 141304358904001))) (node (node (node (lf 6198790635083801870468) (lf 3424627) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132503030833321) (lf 1144031962760986710) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695823) (lf 98418102501424) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 8781713125362212110384) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269787) (lf 116561320050772) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1144019868938387520) (lf 16711622837) (lf 16711622837)) (node (lf 16711868569) (lf 1153057307581481030) (lf 16711868569) (lf 16711868569)) (node (lf 16980582645) (lf 9445804931310846591046) (lf 16980582645) (lf 16980582645))) (node (node (lf 106113677910169) (lf 963877534721294388) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 9298167914032467279916) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034719) (lf 9445615746041636225032) (lf 53332690034719) (lf 53332690034719)) (lf 141304224522429)) (node (node (lf 12483674284) (lf 131956831969382) (lf 12483674284) (lf 12483674284)) (node (lf 1630403) (lf 9150621013826612281444) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 846764696245076000) (lf 16443613413) (lf 16443613413)) (lf 9482770504547611443392))) (node (node (node (lf 113261375897734) (lf 3408255) (lf 113261375897734) (lf 113261375897734)) (node (lf 483379) (lf 1008892088639291416) (lf 483379) (lf 483379)) (node (lf 5436457032) (lf 891816085010481203) (lf 5436457032) (lf 5436457032)) (node (lf 131407411994799) (lf 999902477678149692) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 981886983952629915) (lf 963877533244899358) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845873339) (lf 1135030261869674592) (lf 16845873339) (lf 16845873339)) (node (lf 1117015867118911640) (lf 140746079264848) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2089207) (lf 9445795937305731367006) (lf 2089207) (lf 2089207))) (node (node (lf 8265006124671624773784) (lf 1144021520219095098) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325179) (lf 1144046258828066868) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161194702) (lf 8707863076682223829000) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358985967)) (node (node (lf 15906349229) (lf 92369446895656) (lf 15906349229) (lf 15906349229)) (node (lf 43435608825863) (lf 891787500996575240) (lf 43435608825863) (lf 43435608825863)) (node (lf 1108016365720846502) (lf 8781541979780278698016) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457315))))) (node (node (node (node (node (lf 548871) (lf 3440943) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 105563586428992) (lf 1433647) (lf 1433647)) (node (lf 3763523140191886262278) (lf 135798813491208) (lf 3763523140191886262278) (lf 3763523140191886262278)) (node (lf 6913040457) (lf 1071944679627030560) (lf 6913040457) (lf 6913040457))) (node (node (lf 96767761850504) (lf 10470162499) (lf 96767761850504) (lf 96767761850504)) (node (lf 1466515) (lf 1080973871932833816) (lf 1466515) (lf 1466515)) (node (lf 3320801289020732096530) (lf 103362079621180) (lf 3320801289020732096530) (lf 3320801289020732096530)) (node (lf 9372026984762366017742) (lf 8707854098070271393852) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121508719730843) (lf 1116999920575774750) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845856923) (lf 1117019161895043174) (lf 16845856923) (lf 16845856923)) (node (lf 6376087579) (lf 1112511168515915868) (lf 6376087579) (lf 6376087579)) (lf 17249018101)) (node (node (lf 12148121769) (lf 1026927930309902400) (lf 12148121769) (lf 12148121769)) (node (lf 35738356260913) (lf 9298276008120105762874) (lf 35738356260913) (lf 35738356260913)) (node (lf 9371950412022486253726) (lf 9445804897225986129928) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358756543))) (node (node (node (lf 4764803079) (lf 3473723) (lf 4764803079) (lf 4764803079)) (node (lf 1564847) (lf 864785696119324716) (lf 1564847) (lf 1564847)) (node (lf 4899512329) (lf 990876586591281178) (lf 4899512329) (lf 4899512329)) (node (lf 15906726115) (lf 8781496952580097933360) (lf 15906726115) (lf 15906726115))) (node (node (lf 1677910023) (lf 16107307075) (lf 1677910023) (lf 1677910023)) (node (lf 1515687) (lf 131952670900264) (lf 1515687) (lf 1515687)) (node (lf 121510330785989) (lf 999906875724562483) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007667) (lf 1062957271447371844) (lf 1007667) (lf 1007667))) (node (node (lf 122606352326811) (lf 878300894926897196) (lf 122606352326811) (lf 122606352326811)) (node (lf 558481542260097068) (lf 1080969474959999016) (lf 558481542260097068) (lf 558481542260097068)) (node (lf 68725987057749) (lf 7231844327605877866504) (lf 68725987057749) (lf 68725987057749)) (lf 17114816699)) (node (node (lf 6912548903) (lf 963886881576763476) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421873) (lf 9298113886230101524552) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212065) (lf 8781532969282489057306) (lf 123710025212065) (lf 123710025212065)) (lf 70926889590849))) (node (node (node (lf 39585103028230) (lf 3375457) (lf 39585103028230) (lf 39585103028230)) (node (lf 106114751783085) (lf 1008911879311720512) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695939) (lf 1112511164489383968) (lf 1695939) (lf 1695939)) (node (lf 139104127639781) (lf 999895880608383024) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2214797321) (lf 131954482806808) (lf 2214797321) (lf 2214797321)) (node (lf 3825639449) (lf 1116988375569465390) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 990900781685899334) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 1071965570347958342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53330676293657) (lf 1008913530592428078) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 9298275998224501112872) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053717661) (lf 7231970428395444469768) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768237)) (node (node (lf 10920724719606218145800) (lf 1035951072684589152) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7121298999747529801888) (lf 1144046260975550548) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1053968771944571074) (lf 8781713113267584204826) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304224686305))) (node (node (node (lf 7379454317793767399556) (lf 3424633) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132504104607913) (lf 131956697333860) (lf 132504104607913) (lf 132504104607913)) (node (lf 7449731143) (lf 999895880608145456) (lf 7449731143) (lf 7449731143)) (node (lf 499957839600140334) (lf 8191237177614407335996) (lf 499957839600140334) (lf 499957839600140334))) (node (node (lf 405355854314037266) (lf 16107405379) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 16711622825) (lf 131954818383944) (lf 16711622825) (lf 16711622825)) (node (lf 14295834777) (lf 122052099571763) (lf 14295834777) (lf 14295834777)) (node (lf 16980549845) (lf 1062971565098647632) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677893785) (lf 1116999922052169780) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 1144046258291195948) (lf 4228341791) (lf 4228341791)) (node (lf 3542202753600629358622) (lf 8781541966586139164680) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 9445872513900345131228)) (node (node (lf 1417261) (lf 138554572824700) (lf 1417261) (lf 1417261)) (node (lf 46184320770114) (lf 1144050660901109880) (lf 46184320770114) (lf 46184320770114)) (node (lf 7449927779) (lf 7305793446681575456800) (lf 7449927779) (lf 7449927779)) (lf 3424519)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 11142328850567662002214) (lf 125354795728996) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7896134315035445444742) (lf 1062947927477813256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912811049) (lf 8781641058972081029152) (lf 6912811049) (lf 6912811049))) (node (node (lf 1812127763) (lf 94567664214060) (lf 1812127763) (lf 1812127763)) (node (lf 12685090997) (lf 1144046256949018648) (lf 12685090997) (lf 12685090997)) (node (lf 14698602707) (lf 999902483382517820) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363565) (lf 9445732868219250393148) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 990895282853224602) (lf 878297596123529256) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738222026797) (lf 1135043456009207928) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853203) (lf 1071978769118249054) (lf 14832853203) (lf 14832853203)) (lf 2056315)) (node (node (lf 15369314437) (lf 1116999922857476160) (lf 15369314437) (lf 15369314437)) (node (lf 35738222010417) (lf 1080980471687053376) (lf 35738222010417) (lf 35738222010417)) (node (lf 53332690051105) (lf 720660608143589402) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099734106302))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10134560903) (lf 10134560903)) (node (lf 16040583343) (lf 1135001673762045996) (lf 16040583343) (lf 16040583343)) (node (lf 13490512009) (lf 846764694902824992) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 8117450194722365145136) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 139651064135806) (lf 10268893331) (lf 10268893331)) (node (lf 1466535) (lf 810742501396086828) (lf 1466535) (lf 1466535)) (node (lf 134705007206597) (lf 1062957276212330564) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007267) (lf 8707854102468317904964) (lf 2007267) (lf 2007267))) (node (node (lf 14966595743) (lf 954870334929666092) (lf 14966595743) (lf 14966595743)) (node (lf 139101174472891) (lf 9150485872852442087464) (lf 139101174472891) (lf 139101174472891)) (node (lf 68175962783828) (lf 8191075019440519381000) (lf 68175962783828) (lf 68175962783828)) (lf 68727732019293)) (node (node (lf 11342766215) (lf 131955624009812) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744817) (lf 9371954905720602493000) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821469) (lf 8191246166121964421146) (lf 17248821469) (lf 17248821469)) (lf 141304359002353))) (node (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318524493969) (lf 1144019868133081152) (lf 97318524493969) (lf 97318524493969)) (node (lf 1925315) (lf 846775148047990832) (lf 1925315) (lf 1925315)) (node (lf 132507057627309) (lf 8191345257408394657840) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10805780631) (lf 107212988186654) (lf 10805780631) (lf 10805780631)) (node (lf 8120705081) (lf 864793393506025530) (lf 8120705081) (lf 8120705081)) (node (lf 16711868629) (lf 1062958375723958342) (lf 16711868629) (lf 16711868629)) (node (lf 8121131061) (lf 8781641079862801956934) (lf 8121131061) (lf 8121131061))) (node (node (lf 432380750814494744) (lf 1116999921649516590) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 139100905906333) (lf 8265042159511796252716) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976811344028) (lf 9445579717244617195528) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139105067180221)) (node (node (lf 12416589993) (lf 1135030264486920288) (lf 12416589993) (lf 12416589993)) (node (lf 9445602264933327044768) (lf 1144046261109768278) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315693637) (lf 792721500716531744) (lf 7315693637) (lf 7315693637)) (lf 141303956250817))) (node (node (node (lf 13892968593) (lf 3375485) (lf 13892968593) (lf 13892968593)) (node (lf 8855301943827497320616) (lf 138554572406908) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1695943) (lf 1112519961656279088) (lf 1695943) (lf 1695943)) (node (lf 132507192090799) (lf 891816085681651772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102814874558611) (lf 139651064234110) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834534455804051482) (lf 1035944472997576788) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711950489) (lf 129754385449040) (lf 16711950489) (lf 16711950489)) (node (lf 16443416757) (lf 1153051255569743952) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454621) (lf 900827140340645946) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341855) (lf 9371846805035894243374) (lf 8523341855) (lf 8523341855)) (node (lf 123710025162911) (lf 1062924286098538504) (lf 123710025162911) (lf 123710025162911)) (lf 9335178535360133824700)) (node (node (lf 7315365933) (lf 1144052856904466556) (lf 7315365933) (lf 7315365933)) (node (lf 117111747289221) (lf 16576544819) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 8707745996286051516448) (lf 6912794663) (lf 6912794663)) (lf 3490073)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 138548935262332) (lf 12819243183) (lf 12819243183)) (node (lf 44535120453701) (lf 1153057303420731400) (lf 44535120453701) (lf 44535120453701)) (node (lf 8120770601) (lf 9445732852826087604256) (lf 8120770601) (lf 8120770601))) (node (node (lf 945853788618670227) (lf 107214867136570) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 516153) (lf 131951999811614) (lf 516153) (lf 516153)) (node (lf 6241820755) (lf 891820490371940420) (lf 6241820755) (lf 6241820755)) (node (lf 140753663541484) (lf 891820483728162884) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1302559) (lf 954870334661230632) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 9371720695450234617886) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846151899) (lf 1112519965682810988) (lf 16846151899) (lf 16846151899)) (lf 8523833403)) (node (node (lf 98967590600836) (lf 963880284506996808) (lf 98967590600836) (lf 98967590600836)) (node (lf 35737953509409) (lf 9298167925027583557696) (lf 35737953509409) (lf 35737953509409)) (node (lf 70925010313297) (lf 8781370839695903424538) (lf 70925010313297) (lf 70925010313297)) (lf 2105473))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 35737416622121) (lf 1008905282241953844) (lf 35737416622121) (lf 35737416622121)) (node (lf 745551) (lf 891811143248035872) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 9445615768031868780592) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 878300893584719896) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 954857689472204844) (lf 2023615) (lf 2023615)) (node (lf 52232641372183) (lf 1112519962998456388) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 8781650085962545086532) (lf 2023651) (lf 2023651))) (node (node (lf 14966579355) (lf 131954482970668) (lf 14966579355) (lf 14966579355)) (node (lf 103916399599773) (lf 9371954888128416448552) (lf 103916399599773) (lf 103916399599773)) (node (lf 121510733455517) (lf 7231916385199915925512) (lf 121510733455517) (lf 121510733455517)) (lf 68727329366109)) (node (node (lf 1035923583082487942) (lf 1008923977362178134) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 141300197728441) (lf 9371972920119112007752) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564941984) (lf 990876586591518746) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358969569))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030849681) (lf 1144024266179592264) (lf 132503030849681) (lf 132503030849681)) (node (lf 15906480325) (lf 891811144321777712) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 8707863098672456384560) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12416458905) (lf 107214867234874) (lf 12416458905) (lf 12416458905)) (node (lf 12953526453) (lf 1008911880117026880) (lf 12953526453) (lf 12953526453)) (node (lf 15101255833) (lf 1071965570952183878) (lf 15101255833) (lf 15101255833)) (node (lf 7852564565) (lf 9445732873716808532038) (lf 7852564565) (lf 7852564565))) (node (node (lf 106113677910173) (lf 878307492533633076) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298010295745849426076) (lf 8265105209906579554348) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1826911) (lf 8191237149027105013768) (lf 1826911) (lf 1826911)) (lf 141304224719037)) (node (node (lf 828759099802173576) (lf 1117018065000661092) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 680003) (lf 1135039062526099552) (lf 680003) (lf 680003)) (node (lf 15906676963) (lf 9445525687243228184608) (lf 15906676963) (lf 15906676963)) (lf 9482770506747171700928))) (node (node (node (lf 113260302041222) (lf 3539325) (lf 113260302041222) (lf 113260302041222)) (node (lf 8855301943827363070096) (lf 711654513232298008) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53331750412361) (lf 1153057306105086000) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735727) (lf 8781541995173441486908) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120409073868947) (lf 878307491057238046) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 131955757908054) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867253227672) (lf 135805658841168) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 974951) (lf 9445732885811436437596) (lf 974951) (lf 974951))) (node (node (lf 123708011454609) (lf 1026927929907249210) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114341567) (lf 8265042163909842763828) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612319) (lf 8707854069482969071624) (lf 140202699612319) (lf 140202699612319)) (lf 115457138711704186634747998)) (node (node (lf 15906250925) (lf 900803498022076440) (lf 15906250925) (lf 15906250925)) (node (lf 8412670170696942895236) (lf 1112496869227397128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 8117459193125526880288) (lf 131407143526567) (lf 131407143526567)) (lf 3440927)))) (node (node (node (node (lf 1613957) (lf 3522871) (lf 1613957) (lf 1613957)) (node (lf 12819243183) (lf 864783497096069160) (lf 12819243183) (lf 12819243183)) (node (lf 44535120453641) (lf 846761396367941658) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960547) (lf 7305757426680649449520) (lf 7449960547) (lf 7449960547))) (node (node (lf 5637570578) (lf 117660831580246) (lf 5637570578) (lf 5637570578)) (node (lf 516119) (lf 837761900137103400) (lf 516119) (lf 516119)) (node (lf 7852433477) (lf 107760126132292) (lf 7852433477) (lf 7852433477)) (node (lf 140753663541424) (lf 8781541999571487998020) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10551960982613844549654) (lf 131954482937896) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 68723570810925) (lf 1080990365010149406) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675162) (lf 7305604282303086018568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599003)) (node (node (lf 125356406571140) (lf 131954818703432) (lf 125356406571140) (lf 125356406571140)) (node (lf 96718788228421268288241696) (lf 1117024661869101120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12987084341976450695200) (lf 846761397710192666) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70927023808609))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 26941122248744) (lf 1035930178541109306) (lf 26941122248744) (lf 26941122248744)) (node (lf 1695949) (lf 87968916832288) (lf 1695949) (lf 1695949)) (node (lf 68177036656684) (lf 8707755012281399296048) (lf 68177036656684) (lf 68177036656684))) (node (node (lf 14429642887) (lf 963877532842246168) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 1144008873822109740) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134471) (lf 108863664291910) (lf 14430134471) (lf 14430134471)) (node (lf 2056403) (lf 9445804930211334963268) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 878304193596047406) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 1080990365681238056) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218701) (lf 8191147077034557440008) (lf 139103322218701) (lf 139103322218701)) (lf 114852675792889672658288700)) (node (node (lf 31339370061833) (lf 1117010368419266646) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115288670369) (lf 1117024662405972040) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806307) (lf 1153006175592775706) (lf 6778806307) (lf 6778806307)) (lf 141304358772929))) (node (node (node (lf 7379382255801213173892) (lf 3473779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 131956428898400) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465223) (lf 96765009854512) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 9445804919216218685488) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31887850692626) (lf 117660831678550) (lf 31887850692626) (lf 31887850692626)) (node (lf 12953526441) (lf 954873082634993736) (lf 12953526441) (lf 12953526441)) (node (lf 15101239497) (lf 120952453726259) (lf 15101239497) (lf 15101239497)) (node (lf 16712114405) (lf 999920069864292432) (lf 16712114405) (lf 16712114405))) (node (node (lf 123705863954585) (lf 1008913530995081268) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592303) (lf 9371954890327439704108) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701911) (lf 891787498379329544) (lf 69825498701911) (lf 69825498701911)) (lf 139104664527069)) (node (node (lf 15704899756) (lf 1117019164512288870) (lf 15704899756) (lf 15704899756)) (node (lf 1728707) (lf 1117024664285020260) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 8117414157129253093408) (lf 15906676933) (lf 15906676933)) (lf 9482761497348356702400))) (node (node (node (lf 10805715081) (lf 3441023) (lf 10805715081) (lf 10805715081)) (node (lf 417827) (lf 131951865561112) (lf 417827) (lf 417827)) (node (lf 6443114574) (lf 891816092325429308) (lf 6443114574) (lf 6443114574)) (node (lf 140203773485231) (lf 1062952873400860732) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 981886983818403986) (lf 1008913529518686238) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001394393243) (lf 1144037461124431968) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 140754065293392) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 9445804944504986124382) (lf 2023655) (lf 2023655))) (node (node (lf 8265006124671624773776) (lf 900827140743299136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819226783) (lf 1080969476167958586) (lf 12819226783) (lf 12819226783)) (node (lf 8265145767599913156766) (lf 8781650052977196253192) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358985951)) (node (node (lf 12685025453) (lf 94568470151212) (lf 12685025453) (lf 12685025453)) (node (lf 56630687899719) (lf 1112497968739041288) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 9445624766435030515744) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457321))))) (node (node (node (node (node (lf 548883) (lf 3457327) (lf 548883) (lf 548883)) (node (lf 61026184060967) (lf 109961632940104) (lf 61026184060967) (lf 61026184060967)) (node (lf 3763523143490421145606) (lf 990866690986631176) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 6913040425) (lf 1153009474127659040) (lf 6913040425) (lf 6913040425))) (node (node (lf 1204243) (lf 13087506576) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9371846792941266337816) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 135802303152188) (lf 14430150867) (lf 14430150867)) (node (lf 8855513644349823500462) (lf 9445723861019995635772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121508719763613) (lf 1135014319085289502) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029082) (lf 136355549249656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107586587) (lf 1062970470351863900) (lf 6107586587) (lf 6107586587)) (lf 16712114361)) (node (node (lf 11611218053) (lf 1035935129564659776) (lf 11611218053) (lf 11611218053)) (node (lf 35738356260897) (lf 8265042170506912530496) (lf 35738356260897) (lf 35738356260897)) (node (lf 1843297) (lf 6493974574551758274586) (lf 1843297) (lf 1843297)) (lf 140204578824415))) (node (node (node (lf 4764917767) (lf 3506491) (lf 4764917767) (lf 4764917767)) (node (lf 16040583343) (lf 1008900884195442732) (lf 16040583343) (lf 16040583343)) (node (lf 5436416009) (lf 1062947928685772826) (lf 5436416009) (lf 5436416009)) (node (lf 16846266603) (lf 9445579739234849751088) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838675991) (lf 16107724944) (lf 5838675991) (lf 5838675991)) (node (lf 1515671) (lf 1116985077034582056) (lf 1515671) (lf 1515671)) (node (lf 14832804037) (lf 999906881429028932) (lf 14832804037) (lf 14832804037)) (node (lf 111830139851395718072385586) (lf 1071964470836330564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829783) (lf 878304193461829676) (lf 10805829783) (lf 10805829783)) (node (lf 106115557187765) (lf 8412616109902717845544) (lf 106115557187765) (lf 106115557187765)) (node (lf 558499136593936468) (lf 7305631303900850290696) (lf 558499136593936468) (lf 558499136593936468)) (lf 16846119099)) (node (node (lf 3154436131) (lf 1008922877850550356) (lf 3154436131) (lf 3154436131)) (node (lf 106115691421857) (lf 9371900862525073948744) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248821471) (lf 9445615755937240875034) (lf 17248821471) (lf 17248821471)) (lf 70926889394241))) (node (node (node (lf 39585103151113) (lf 3440993) (lf 39585103151113) (lf 39585103151113)) (node (lf 97318524526737) (lf 131954281414720) (lf 97318524526737) (lf 97318524526737)) (node (lf 1794255) (lf 1062947929088426016) (lf 1794255) (lf 1794255)) (node (lf 139104396091621) (lf 1062946276331094064) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3825410057) (lf 1116999920173121560) (lf 3825410057) (lf 3825410057)) (node (lf 8120639541) (lf 837768497206870068) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 1112510067527876678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 1153030364848586822) (lf 2007157) (lf 2007157))) (node (node (lf 35186586927128) (lf 1026927929101942830) (lf 35186586927128) (lf 35186586927128)) (node (lf 103915996946589) (lf 9372080988917983051816) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103053652125) (lf 7305757404690416893960) (lf 139103053652125) (lf 139103053652125)) (lf 141304224768221)) (node (node (lf 11879653543) (lf 131956428505155) (lf 11879653543) (lf 11879653543)) (node (lf 9445602264933595545776) (lf 1080987070233313366) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 6936768493214165762080) (lf 1876069) (lf 1876069)) (lf 141304224686273))) (node (node (node (lf 10671497351) (lf 3449251) (lf 10671497351) (lf 10671497351)) (node (lf 132503030800529) (lf 1117018061578109028) (lf 132503030800529) (lf 132503030800529)) (node (lf 7449862223) (lf 999897535378866224) (lf 7449862223) (lf 7449862223)) (node (lf 567514583058202670) (lf 8707746011679214305340) (lf 567514583058202670) (lf 567514583058202670))) (node (node (lf 87421711769747) (lf 16107724956) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622809) (lf 1117002669220626504) (lf 16711622809) (lf 16711622809)) (node (lf 16711852185) (lf 122057803939920) (lf 16711852185) (lf 16711852185)) (node (lf 16980549813) (lf 1071978764487606352) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863938201) (lf 1135014320561684532) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341883) (lf 9298276000423524368428) (lf 8523341883) (lf 8523341883)) (node (lf 4649011904371877330974) (lf 9445624753240890982408) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 9445872513900345131196)) (node (node (lf 4094042157) (lf 139654084452478) (lf 4094042157) (lf 4094042157)) (node (lf 54980413792322) (lf 1144052859924365436) (lf 54980413792322) (lf 54980413792322)) (node (lf 6913024071) (lf 882793493264105504) (lf 6913024071) (lf 6913024071)) (lf 3457287)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 11142328850567662002214) (lf 126454307356774) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8486430125394151096454) (lf 1112518859460280328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121000009) (lf 9445723845626832846880) (lf 8121000009) (lf 8121000009))) (node (node (lf 10403111059) (lf 107213927612460) (lf 10403111059) (lf 10403111059)) (node (lf 16443187381) (lf 864778000343236638) (lf 16443187381) (lf 16443187381)) (node (lf 14430134419) (lf 999902479355985980) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 8781713131959281877052) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 990895282853224602) (lf 878300894658461736) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311931) (lf 7895981169550786134046) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846135515) (lf 1112519964743286878) (lf 16846135515) (lf 16846135515)) (lf 8523849851)) (node (node (lf 12148121733) (lf 1135014321366990912) (lf 12148121733) (lf 12148121733)) (node (lf 35738221944865) (lf 9371900858127027437632) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010329681) (lf 8117288053041151606810) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099733975230))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 1144008873016803372) (lf 1450033) (lf 1450033)) (node (lf 13490495625) (lf 1112492472791433248) (lf 13490495625) (lf 13490495625)) (node (lf 1958123) (lf 8191237171017337569328) (lf 1958123) (lf 1958123))) (node (node (lf 10671562903) (lf 107212853936152) (lf 10671562903) (lf 10671562903)) (node (lf 1466519) (lf 837764099160358956) (lf 1466519) (lf 1466519)) (node (lf 1098999269653364932) (lf 1112518863486812228) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007251) (lf 8781641078763290329156) (lf 2007251) (lf 2007251))) (node (node (lf 122608365609119) (lf 1026927928967725100) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 9371846801737359360040) (lf 103916399665325) (lf 103916399665325)) (node (lf 68176164134996) (lf 8707583853505326350344) (lf 68176164134996) (lf 68176164134996)) (lf 70926889492573)) (node (node (lf 15503532199) (lf 1117009268907638868) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 8486529204579442917448) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101304993) (lf 8707755000186771390490) (lf 15101304993) (lf 15101304993)) (lf 141304359002337))) (node (node (node (lf 92919001325701) (lf 3539301) (lf 92919001325701) (lf 92919001325701)) (node (lf 132503030849705) (lf 1008916277358231624) (lf 132503030849705) (lf 132503030849705)) (node (lf 1925339) (lf 1112492473865175088) (lf 1925339) (lf 1925339)) (node (lf 139104127590605) (lf 8707854091473201627184) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893321) (lf 107213659275304) (lf 10268893321) (lf 10268893321)) (node (lf 3825541145) (lf 131953878859834) (lf 3825541145) (lf 3825541145)) (node (lf 14430150809) (lf 1112518863621029958) (lf 14430150809) (lf 14430150809)) (node (lf 8389566565) (lf 9445723866517553774662) (lf 8389566565) (lf 8389566565))) (node (node (lf 52780853370904) (lf 1135014320159031342) (lf 52780853370904) (lf 52780853370904)) (node (lf 9298023808194401697964) (lf 8486403088396713525292) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976811278492) (lf 7305793433487435923464) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139105067049149)) (node (node (lf 11879653513) (lf 1144037463741677664) (lf 11879653513) (lf 11879653513)) (node (lf 9445602263833815416992) (lf 1080989269927690336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7852564549) (lf 8117360113933724549152) (lf 7852564549) (lf 7852564549)) (lf 141303956119745))) (node (node (node (lf 13892968583) (lf 3391869) (lf 13892968583) (lf 13892968583)) (node (lf 8855234388183685070992) (lf 139654084034686) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16040845519) (lf 1153018270220443696) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 8117459208518689669180) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120409073885339) (lf 878297595452440606) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751533025091634) (lf 131955623690324) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711753881) (lf 129750358917200) (lf 16711753881) (lf 16711753881)) (node (lf 9298276040562678857908) (lf 1153052355081388112) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 106113677861009) (lf 954870335869190202) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575611) (lf 8412580087702768582708) (lf 12953575611) (lf 12953575611)) (node (lf 123710025097375) (lf 1071931485487497224) (lf 123710025097375) (lf 123710025097375)) (lf 9445872510601273245884)) (node (node (lf 1351139265865973805) (lf 85772108693528) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 8412670172896167502018) (lf 806232303356608520) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808365639) (lf 8781532972581023940640) (lf 61029808365639) (lf 61029808365639)) (lf 3522841)))) (node (node (node (node (lf 106662426886276) (lf 3408183) (lf 106662426886276) (lf 106662426886276)) (node (lf 1450159) (lf 963857191340261406) (lf 1450159) (lf 1450159)) (node (lf 4899528773) (lf 720660606197432346) (lf 4899528773) (lf 4899528773)) (node (lf 65977543360552) (lf 8781713116566119088160) (lf 65977543360552) (lf 65977543360552))) (node (node (lf 5704687641) (lf 107215269789760) (lf 5704687641) (lf 5704687641)) (node (lf 516147) (lf 1144001177240715294) (lf 516147) (lf 516147)) (node (lf 5704933445) (lf 1112497972765573188) (lf 5704933445) (lf 5704933445)) (node (lf 1153054011731837104) (lf 8117459212916736180292) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 52229017165851) (lf 1008913530189774888) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977645) (lf 1080973872335487006) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967070875) (lf 5903651732698609958920) (lf 14967070875) (lf 14967070875)) (lf 8255266875)) (node (node (lf 125356406571176) (lf 1008916280780783688) (lf 125356406571176) (lf 125356406571176)) (node (lf 70922862469153) (lf 9371954901322555981888) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332555735073) (lf 6936768489915630878746) (lf 53332555735073) (lf 53332555735073)) (lf 70927023841401))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 131953476108340) (lf 35737416605737) (lf 35737416605737)) (node (lf 876623) (lf 1112497970349654048) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 891809488611885104) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642899) (lf 878307490654584856) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 131952939335724) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248672278) (lf 1153029268759904324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023635) (lf 9445732872617296904260) (lf 2023635) (lf 2023635))) (node (node (lf 14966579351) (lf 1116999921515298860) (lf 14966579351) (lf 14966579351)) (node (lf 139100906021037) (lf 8486529186987256873000) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053766813) (lf 7305703361494888349704) (lf 139103053766813) (lf 139103053766813)) (lf 68726792364093)) (node (node (lf 1384489) (lf 1026938375871692886) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 1080990367828721736) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859683) (lf 999883785980477466) (lf 1859683) (lf 1859683)) (lf 141304358969537))) (node (node (node (lf 110512261177481) (lf 3359091) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751766697) (lf 131955623592020) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906611405) (lf 1112497971423395888) (lf 15906611405) (lf 15906611405)) (node (lf 8855504637150434525356) (lf 8781650074967428808752) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12416393353) (lf 107215269888064) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 131954281513024) (lf 12416622761) (lf 12416622761)) (node (lf 16711868617) (lf 1112519963132674118) (lf 16711868617) (lf 16711868617)) (node (lf 7852564533) (lf 8781713137456840015942) (lf 7852564533) (lf 7852564533))) (node (node (lf 123705863954589) (lf 900827139937992756) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808193998979228) (lf 9371909854331165917228) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690034775) (lf 8707745983091911983112) (lf 53332690034775) (lf 53332690034775)) (lf 141304224653533)) (node (node (lf 12550791341) (lf 1135032463510175844) (lf 12550791341) (lf 12550791341)) (node (lf 811075) (lf 1144046261780856928) (lf 811075) (lf 811075)) (node (lf 15369789637) (lf 7231970441589584003104) (lf 15369789637) (lf 15369789637)) (lf 9482770506747171569856))) (node (node (node (lf 113261375783046) (lf 3359103) (lf 113261375783046) (lf 113261375783046)) (node (lf 1466419) (lf 864776900563173400) (lf 1466419) (lf 1466419)) (node (lf 52781994590280) (lf 882808893070671932) (lf 52781994590280) (lf 52781994590280)) (node (lf 132507191861423) (lf 9445624781828193304636) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 837756402579759250) (lf 900827138461597726) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001528627387) (lf 1144031963566293078) (lf 138001528627387) (lf 138001528627387)) (node (lf 1117010369560772760) (lf 140746078945331) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 974935) (lf 8781713149551467921500) (lf 974935) (lf 974935))) (node (node (lf 7084274890716363292816) (lf 1035935129162006586) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819325103) (lf 1080973873811882036) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579551) (lf 8781641045777941495816) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634747966)) (node (node (lf 1548461) (lf 1008889889079164952) (lf 1548461) (lf 1548461)) (node (lf 8412670172895966150788) (lf 891787497708085256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 8191246169420499304480) (lf 131407143297191) (lf 131407143297191)) (lf 3473695)))) (node (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 900812294115098664) (lf 16040468655) (lf 16040468655)) (node (lf 4899528713) (lf 84667764465690) (lf 4899528713) (lf 4899528713)) (node (lf 8255299691) (lf 846773492338098224) (lf 8255299691) (lf 8255299691))) (node (node (lf 5637570584) (lf 123158389719136) (lf 5637570584) (lf 5637570584)) (node (lf 93696104730989123072213014) (lf 900812294920405032) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12544308438262509879364) (lf 135802840023108) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753663525040) (lf 9445624786226239815748) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10551960982613777399830) (lf 1116999921246863400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 288263915149099052) (lf 1135039058096914462) (lf 288263915149099052) (lf 288263915149099052)) (node (lf 1810525) (lf 693629114774667272) (lf 1810525) (lf 1810525)) (lf 16980598971)) (node (node (lf 1368103) (lf 1117002671837872200) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288176160) (lf 1135039060378615872) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 12987084341976450596896) (lf 7305793443383040573466) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70927023808577))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 35187660800044) (lf 131953878761530) (lf 35187660800044) (lf 35187660800044)) (node (lf 1679555) (lf 135800424103968) (lf 1679555) (lf 1679555)) (node (lf 558506284292014124) (lf 8781541988576371720240) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 900815593455288366) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 108859637760070) (lf 14967038151) (lf 14967038151)) (node (lf 2056371) (lf 990900775847329862) (lf 2056371) (lf 2056371))) (node (node (lf 35736342749209) (lf 878307492130979886) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 9150620980841263448104) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218653) (lf 8707655911099364409352) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792889672121417788)) (node (node (lf 3825606697) (lf 1135024766928781398) (lf 3825606697) (lf 3825606697)) (node (lf 141300197695665) (lf 1135039060915486792) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 8781641055673546145818) (lf 15504023779) (lf 15504023779)) (lf 141304224751857))) (node (node (node (lf 7379454313395251101828) (lf 3539315) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607917) (lf 1117015862554853472) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376005711) (lf 135801497845808) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 7305793462074738245692) (lf 1957999) (lf 1957999))) (node (node (lf 49480036737042) (lf 123158389817440) (lf 49480036737042) (lf 49480036737042)) (node (lf 12953526425) (lf 1008916278163537992) (lf 12953526425) (lf 12953526425)) (node (lf 16711950549) (lf 120958292295760) (lf 16711950549) (lf 16711950549)) (node (lf 16712114389) (lf 1062970465587003472) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677910161) (lf 1026927929504596020) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592287) (lf 1080989266438029356) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001951) (lf 8117459179931387346952) (lf 53332690001951) (lf 53332690001951)) (lf 139104664527037)) (node (node (lf 128655344124076) (lf 1135033563021803622) (lf 128655344124076) (lf 128655344124076)) (node (lf 1859779) (lf 1117024664419237990) (lf 1859779) (lf 1859779)) (node (lf 16443547845) (lf 8191201133424225517600) (lf 16443547845) (lf 16443547845)) (lf 3514795))) (node (node (node (lf 11879456905) (lf 3506559) (lf 11879456905) (lf 11879456905)) (node (lf 417811) (lf 1080950782188306456) (lf 417811) (lf 417811)) (node (lf 6443114568) (lf 1112497972228702268) (lf 6443114568) (lf 6443114568)) (node (lf 140203773452495) (lf 1071960072789819452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 981886983952621714) (lf 1026927928028200990) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 131956697432164) (lf 12819325083) (lf 12819325083)) (node (lf 6376104027) (lf 999920069864292403) (lf 6376104027) (lf 6376104027)) (lf 2023639)) (node (node (lf 8265006124671624741008) (lf 954870336271843392) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325167) (lf 9371846811632964010042) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194654) (lf 9445732839631948070920) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985919)) (node (node (lf 15906250925) (lf 95667981778990) (lf 15906250925) (lf 15906250925)) (node (lf 3763523143490488295490) (lf 74772159815688) (lf 3763523143490488295490) (lf 3763523143490488295490)) (node (lf 1108016365720617126) (lf 990879885126402080) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457325))))) (node (node (node (node (node (lf 36286165565446) (lf 3375413) (lf 36286165565446) (lf 36286165565446)) (node (lf 61027123601455) (lf 116558702706772) (lf 61027123601455) (lf 61027123601455)) (node (lf 127008023060679) (lf 990890333439754248) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121016393) (lf 8191345248612301635616) (lf 8121016393) (lf 8121016393))) (node (node (lf 221203) (lf 107212988088350) (lf 221203) (lf 221203)) (node (lf 4094107701) (lf 1080987066072563736) (lf 4094107701) (lf 4094107701)) (node (lf 14698586323) (lf 990895278289027123) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762365821102) (lf 8707863105269526151228) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 103364831715482) (lf 1144021518340046878) (lf 103364831715482) (lf 103364831715482)) (node (lf 1548349) (lf 138554572505212) (lf 1548349) (lf 1548349)) (node (lf 8255135771) (lf 1062971569863491678) (lf 8255135771) (lf 8255135771)) (lf 17249018041)) (node (node (lf 15369347241) (lf 131954280783936) (lf 15369347241) (lf 15369347241)) (node (lf 35738356162593) (lf 1080973874617188416) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051153) (lf 7231844337501482516506) (lf 53332690051153) (lf 53332690051153)) (lf 140203773386943))) (node (node (node (lf 9666409167489918369799) (lf 3522875) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 1958063) (lf 131952939237420) (lf 1958063) (lf 1958063)) (node (lf 13490512069) (lf 792721498770374688) (lf 13490512069) (lf 13490512069)) (node (lf 1941739) (lf 7305793455477668479024) (lf 1941739) (lf 1941739))) (node (node (lf 2080563219) (lf 136352529252472) (lf 2080563219) (lf 2080563219)) (node (lf 2023609) (lf 1134999475544096808) (lf 2023609) (lf 2023609)) (node (lf 16443482325) (lf 999906877402497092) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 1153029265336959044) (lf 2023669) (lf 2023669))) (node (node (lf 122606352326807) (lf 878307491996762156) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187757) (lf 8486403086197690269736) (lf 106115557187757) (lf 106115557187757)) (node (lf 52782799994964) (lf 720650712538939400) (lf 52782799994964) (lf 52782799994964)) (lf 9372081034554964132026)) (node (node (lf 6912598055) (lf 1026937276360065108) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744829) (lf 9371909869724328706120) (lf 141300197744829) (lf 141300197744829)) (node (lf 15101321377) (lf 891797393983979546) (lf 15101321377) (lf 15101321377)) (lf 70926620958785))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (node (lf 132503030849709) (lf 1116998270368809024) (lf 132503030849709) (lf 132503030849709)) (node (lf 1925327) (lf 1112518861070893088) (lf 1925327) (lf 1925327)) (node (lf 132507057823917) (lf 1071953475720052784) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330428900450345598984) (lf 1135014318682636312) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543145) (lf 864790094971142196) (lf 4362543145) (lf 4362543145)) (node (lf 15101255893) (lf 999907980940656710) (lf 15101255893) (lf 15101255893)) (node (lf 8389599349) (lf 8191345269503022563398) (lf 8389599349) (lf 8389599349))) (node (node (lf 52778772971544) (lf 1035935128356700206) (lf 52778772971544) (lf 52778772971544)) (node (lf 139100905971885) (lf 1080969475228434476) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811344076) (lf 846751502105542664) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224768189)) (node (node (lf 11342766217) (lf 131956429316192) (lf 11342766217) (lf 11342766217)) (node (lf 9445602264933595545760) (lf 1080990368768245846) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778806341) (lf 7231916398394055458848) (lf 6778806341) (lf 6778806341)) (lf 141304224555201))) (node (node (node (lf 11745239175) (lf 3506553) (lf 11745239175) (lf 11745239175)) (node (lf 132504104607889) (lf 131956831551590) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 1062947930162167856) (lf 14966972615) (lf 14966972615)) (node (lf 567514582789767214) (lf 8781532987974186729532) (lf 567514582789767214) (lf 567514582789767214))) (node (node (lf 102815008792731) (lf 136352529350776) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 1135017067730141256) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950537) (lf 135804584968272) (lf 16711950537) (lf 16711950537)) (node (lf 16443547861) (lf 1153043558988234832) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677893777) (lf 1144021519816441908) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228243487) (lf 9150422825756193669166) (lf 4228243487) (lf 4228243487)) (node (lf 123710025195735) (lf 990866690986868744) (lf 123710025195735) (lf 123710025195735)) (lf 9445872513900345000124)) (node (node (lf 59927477755949) (lf 1135043458626453624) (lf 59927477755949) (lf 59927477755949)) (node (lf 54981219098690) (lf 9372081032898448162936) (lf 54981219098690) (lf 54981219098690)) (node (lf 7449927751) (lf 8117450185926272122912) (lf 7449927751) (lf 7449927751)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 1360147564766552102) (lf 16107405456) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 8486466157489704943750) (lf 1071955126732570632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8120999977) (lf 8707863089876363362336) (lf 8120999977) (lf 8120999977))) (node (node (lf 14161207443) (lf 107214061830190) (lf 14161207443) (lf 14161207443)) (node (lf 16443220149) (lf 963857192145567774) (lf 16443220149) (lf 16443220149)) (node (lf 8043744303020015894674) (lf 1112511166368432188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363505) (lf 9445795918614033694780) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120958896808090) (lf 878307491728326696) (lf 120958896808090) (lf 120958896808090)) (node (lf 33539064504365) (lf 8264916051025648255006) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853147) (lf 1153043562411065438) (lf 14832853147) (lf 14832853147)) (lf 8389615707)) (node (node (lf 15369412781) (lf 1144021520621748288) (lf 15369412781) (lf 15369412781)) (node (lf 70922862567473) (lf 1080981571198697536) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332689952801) (lf 8191075029336124031002) (lf 53332689952801) (lf 53332689952801)) (lf 9445881518900173848766))) (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365801) (lf 131953073455150) (lf 26941189365801) (lf 26941189365801)) (node (lf 110514207752328) (lf 882803943993278496) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925347) (lf 8707746005082144538672) (lf 1925347) (lf 1925347))) (node (node (lf 10268893319) (lf 878294296514854936) (lf 10268893319) (lf 10268893319)) (node (lf 1564839) (lf 864785696924631084) (lf 1564839) (lf 1564839)) (node (lf 1761367) (lf 1071964470836232243) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 9445723865418042146884) (lf 2007219) (lf 2007219))) (node (node (lf 10671579287) (lf 1035935128222482476) (lf 10671579287) (lf 10671579287)) (node (lf 103916399665309) (lf 1080987067146305576) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103322218715) (lf 8781370829800298774536) (lf 139103322218715) (lf 139103322218715)) (lf 70926889492541)) (node (node (lf 15503581351) (lf 1135023667417153620) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 1080989268317077576) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345474209) (lf 8781541976481743814682) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002305))) (node (node (node (lf 110511187370117) (lf 3441003) (lf 110511187370117) (lf 110511187370117)) (node (lf 106114751783057) (lf 131954818285640) (lf 106114751783057) (lf 106114751783057)) (node (lf 1053962173398220994) (lf 882803945067020336) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127590573) (lf 8781641067768174051376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715631349897) (lf 107214061928494) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639529) (lf 1116994972639232058) (lf 8120639529) (lf 8120639529)) (node (lf 15101255881) (lf 1071965570347876403) (lf 15101255881) (lf 15101255881)) (node (lf 8389566549) (lf 8707863110767084290118) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357631641) (lf 1144021519413788718) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697948) (lf 1080973873275011116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298154428528259072156) (lf 882780299124572168) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224719085)) (node (node (lf 12416524425) (lf 1035953271707844708) (lf 12416524425) (lf 12416524425)) (node (lf 565315) (lf 1080990369439334496) (lf 565315) (lf 565315)) (node (lf 13134604257418382426180) (lf 8191147090228696973344) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141303419248833))) (node (node (node (lf 13892968607) (lf 3416479) (lf 13892968607) (lf 13892968607)) (node (lf 8855301943827497320592) (lf 1135043455203901560) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1827023) (lf 1153019922709741616) (lf 1827023) (lf 1827023)) (node (lf 132507192058031) (lf 8191246184813662093372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102815008776339) (lf 878300893987373086) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 1135023664799907924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867253227720) (lf 135805524607056) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 991351) (lf 8707863122861712195676) (lf 991351) (lf 991351))) (node (node (lf 123705863905425) (lf 963877535123947578) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575599) (lf 1080969475765305396) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862815) (lf 1152996279988125704) (lf 140202833862815) (lf 140202833862815)) (lf 2089087)) (node (node (lf 1450157) (lf 774702708455473176) (lf 1450157) (lf 1450157)) (node (lf 7822338331541218279556) (lf 806241099449761800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 9445615759235775758368) (lf 61029808136231) (lf 61029808136231)) (lf 3359007)))) (node (node (node (node (lf 1122437) (lf 3424567) (lf 1122437) (lf 1122437)) (node (lf 16040468655) (lf 1008893187614048286) (lf 16040468655) (lf 16040468655)) (node (lf 40136939708425) (lf 792718200235491354) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 9445795903220870905888) (lf 1925227) (lf 1925227))) (node (node (lf 3489857554) (lf 109964250185800) (lf 3489857554) (lf 3489857554)) (node (lf 417831) (lf 774711505353801768) (lf 417831) (lf 417831)) (node (lf 6241820741) (lf 107757508788275) (lf 6241820741) (lf 6241820741)) (node (lf 132507124990128) (lf 8191246189211708604484) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 52231030431771) (lf 1026927928699289640) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723839311925) (lf 9371846796239801221150) (lf 68723839311925) (lf 68723839311925)) (node (lf 14698569883) (lf 6493947543058389352456) (lf 14698569883) (lf 14698569883)) (lf 17114833147)) (node (node (lf 125355869667460) (lf 1026930679290298440) (lf 125355869667460) (lf 125355869667460)) (node (lf 96716463925156082222497824) (lf 1080989267780206656) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010313249) (lf 792718202181648410) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841377))) (node (node (node (lf 13355901063) (lf 3424597) (lf 13355901063) (lf 13355901063)) (node (lf 288257317273960488) (lf 864793392700719162) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 876635) (lf 87966299349024) (lf 876635) (lf 876635)) (node (lf 68177036656740) (lf 8117459201921619902512) (lf 68177036656740) (lf 68177036656740))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 10671546503) (lf 10671546503)) (node (lf 2023591) (lf 1116987276057837612) (lf 2023591) (lf 2023591)) (node (lf 12618104422856248573974) (lf 1153057307447263300) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023603) (lf 8781713136357328388164) (lf 2023603) (lf 2023603))) (node (node (lf 14966841503) (lf 1135014320024813612) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021021) (lf 1080989266169593896) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218709) (lf 792708306576998408) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658419804)) (node (node (lf 26940786663433) (lf 1035945575126450262) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728433) (lf 9150620998433449492552) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913040483) (lf 1062934181703188506) (lf 6913040483) (lf 6913040483)) (lf 141304358904033))) (node (node (node (lf 110512261243017) (lf 3391859) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390276241) (lf 1008923973939626070) (lf 97318390276241) (lf 97318390276241)) (node (lf 129757137707204) (lf 96762392371248) (lf 129757137707204) (lf 129757137707204)) (node (lf 9298240007368015970476) (lf 9445732861622180626480) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 828750302635278472) (lf 109964250284104) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 1135012669683630144) (lf 12416622745) (lf 12416622745)) (node (lf 14430052505) (lf 1153030368271532102) (lf 14430052505) (lf 14430052505)) (node (lf 7852433461) (lf 9445795924111591833670) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357598865) (lf 954870335466537012) (lf 88521357598865) (lf 88521357598865)) (node (lf 1564735) (lf 1080987067414741036) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 8781532959386884407304) (lf 69825498701915) (lf 69825498701915)) (lf 141304224653501)) (node (node (lf 15772115119) (lf 1144039662764933220) (lf 15772115119) (lf 15772115119)) (node (lf 1614019) (lf 1080990369707769956) (lf 1614019) (lf 1614019)) (node (lf 134706081079493) (lf 7305757417884556427296) (lf 134706081079493) (lf 134706081079493)) (lf 9482770506746634698944))) (node (node (node (lf 113261375897744) (lf 3383707) (lf 113261375897744) (lf 113261375897744)) (node (lf 434227) (lf 900805697582202904) (lf 434227) (lf 434227)) (node (lf 52781994590280) (lf 1112496872717058108) (lf 52781994590280) (lf 52781994590280)) (node (lf 140203773485287) (lf 990895278289190972) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 981871590655615122) (lf 954870333990141982) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107355) (lf 131956428996704) (lf 12685107355) (lf 12685107355)) (node (lf 1117015867253129368) (lf 140749501890640) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2040055) (lf 8781713150650979549278) (lf 2040055) (lf 2040055))) (node (node (lf 8264866511433774596240) (lf 1116999922454822970) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819325087) (lf 9371846808334429126708) (lf 12819325087) (lf 12819325087)) (node (lf 140202699514015) (lf 9445723832432693313544) (lf 140202699514015) (lf 140202699514015)) (lf 115457138711704186634616894)) (node (node (lf 1941677) (lf 131951597060120) (lf 1941677) (lf 1941677)) (node (lf 1630279) (lf 891811141637423112) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 8707755003485306273824) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490079)))) (node (node (node (node (lf 1543577607) (lf 3391803) (lf 1543577607) (lf 1543577607)) (node (lf 1433767) (lf 131952670801960) (lf 1433767) (lf 1433767)) (node (lf 5436416069) (lf 98416626106394) (lf 5436416069) (lf 5436416069)) (node (lf 13355992209000642732130) (lf 8117414165925346115632) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1237015) (lf 125357412974692) (lf 1237015) (lf 1237015)) (node (lf 1515699) (lf 1026913084487008296) (lf 1515699) (lf 1515699)) (node (lf 14832804051) (lf 990899676335603763) (lf 14832804051) (lf 14832804051)) (node (lf 1007733) (lf 990899676335702084) (lf 1007733) (lf 1007733))) (node (node (lf 10805829787) (lf 1135014319756378152) (lf 10805829787) (lf 10805829787)) (node (lf 558481542260146220) (lf 1144046257351671838) (lf 558481542260146220) (lf 558481542260146220)) (node (lf 53332555817045) (lf 6493974564656153624584) (lf 53332555817045) (lf 53332555817045)) (lf 17114816747)) (node (node (lf 2751782947) (lf 1135017070347386952) (lf 2751782947) (lf 2751782947)) (node (lf 96718788228421268019740704) (lf 1144046259633373248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15101321437) (lf 882790194729222170) (lf 15101321437) (lf 15101321437)) (lf 70927023611969))) (node (node (node (lf 21991843241990) (lf 3490135) (lf 21991843241990) (lf 21991843241990)) (node (lf 35187660800040) (lf 1135009370343440442) (lf 35187660800040) (lf 35187660800040)) (node (lf 1794253) (lf 990879885126164512) (lf 1794253) (lf 1794253)) (node (lf 68177036607532) (lf 9445624775231123537968) (lf 68177036607532) (lf 68177036607532))) (node (node (lf 1253401) (lf 1026927927625547800) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 963865988238589998) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 135802974240838) (lf 14967038103) (lf 14967038103)) (node (lf 1859795) (lf 999907975236288582) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793625) (lf 900827139535339566) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557073053) (lf 1117024660258488360) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053717709) (lf 8781442887394336833544) (lf 139103053717709) (lf 139103053717709)) (lf 114852565098911132447113276)) (node (node (lf 3288670217) (lf 1144031966183538774) (lf 3288670217) (lf 3288670217)) (node (lf 141300197695649) (lf 1144046260170244168) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772459235) (lf 8707863086577828479002) (lf 15772459235) (lf 15772459235)) (lf 141304224751841))) (node (node (node (lf 7379454317793297612932) (lf 3375481) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030833297) (lf 1135030261064368224) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449747535) (lf 990888681219186736) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 882808886426894396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 49481915809819) (lf 125357413072996) (lf 49481915809819) (lf 49481915809819)) (node (lf 16711688377) (lf 1026930676673052744) (lf 16711688377) (lf 16711688377)) (node (lf 15101239449) (lf 120954265763920) (lf 15101239449) (lf 15101239449)) (node (lf 16712114357) (lf 1071977664975962192) (lf 16712114357) (lf 16712114357))) (node (node (lf 123705863954577) (lf 1035935128759353396) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523358271) (lf 1080990365949673516) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701855) (lf 8191246156226359771144) (lf 69825498701855) (lf 69825498701855)) (lf 139104664395965)) (node (node (lf 15704998060) (lf 1144040762276560998) (lf 15704998060) (lf 15704998060)) (node (lf 1613893) (lf 1144046262183510118) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 8781496943784004911136) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3547567))) (node (node (node (lf 11879587985) (lf 3539327) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 1080966175351324696) (lf 1482931) (lf 1482931)) (node (lf 5839167571) (lf 103359462211635) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 1153024867290447932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914654638235) (lf 1035935127282958366) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845889723) (lf 1117018062383415396) (lf 16845889723) (lf 16845889723)) (node (lf 6241869851) (lf 999920075568562268) (lf 6241869851) (lf 6241869851)) (lf 2039929)) (node (node (lf 8265006124671490523280) (lf 963877535526600768) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325151) (lf 1080987068354265146) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 8781713103371979554824) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358887647)) (node (node (lf 130304812916909) (lf 98966516662324) (lf 130304812916909) (lf 130304812916909)) (node (lf 3173191301036161646598) (lf 98415418146824) (lf 3173191301036161646598) (lf 3173191301036161646598)) (node (lf 9076870067985174806694) (lf 999887084515360800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p40901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f543938ddd06da0ecc15d41b988a2161421e843b1dde3bc46818cff1d8e381c21380350816103425d84c10be217d47e78fd11e2206e4347866d0106392c00c81e91fa6017c0da8fd50c76090439483810fa93f56220843f0f7a1c1c38182bb0d860ddc3934fd3899a34067d987ff8b8a18e20dcc45119fe340c7788d010f26110421d868716d21de43c086c305761b1438184a9057a2eec27c870101aa0b74170885f010635c45c38b2910ee08b41ad81b90ffe08327e8c21d00d208ac337808305762c5406a813f15053f3e03a866f149d3f16067805a994f06fc11d40a388b6117422f843b1d663a5c01a80a30757089c03c40a388ba3f1428e845b1d2e00d422f8eb31f823ac43c98473086a10f421d81131f9e01d41d5868f1c5a07a40518de9010610ac205840d0bc219b40f485850c761ca400b8ca3028a0e043ea86ff09b218540da805e994702fc0a1805f0a7f06d412040a39946329c09d807b0b36354c42281bf10ca205c11d824100860114164835b0146008414e43ab8876117422d8e97006a3f3c03a8fc508be3acc22086850d0e17c42fa87790f0200d46528ca90b0a3f4420383ab1f6e055c0ae870709e614fc3ed4fd1887a10ec20584bb09821b0c15d87510e06129c3ed82dd09f10eae6f48ca51952161421f843d0856101c6a980831fa23f4c09c83ab0ea214fc3618091091d3f4e05680c314f53f4621f843d0a8215141d580ad016613cc24787030d850eae15d83ab0e0e1f6a7e7c45d08be089c7594fcd8fb619cc3ea4fc59f82115a7e1c22700e93f0622d845d08e6117c22984551f9a3f047e18eb31d523a5c01a868b0b2a293c6f482271e2205445714fc39f9a3f0422984730b0a110421f843b1f863f14345877f149e15fc03486869f9b1154229845b08ba161421f843b1f923f2c7578e950b323efc6f34fcb88b6161421f843b0b26165474e8fbf1bdd3f2675a85931d513f0622a845308b6117422f8585088210ec7e08fc91d663aa474b8ca9194a00d434585951bd2089c78880750d0a1a1c1bf812502ae101c2fa82bb0e0e13ca7e4c45508a6116c2c28441087e10ec7e18fc50d161dfc2bf8683080e3a5409585951bc53f1622d845f097a3a6a7e0cfc509221154229845b08ba117c21e843b1d663aa474b80350b2a37a4264842b09c23f042074fc7823e03da7e0c68b086616147e0852b0e521f443ed867f02ce054c0384fc188aa114c22d845d08be10cc2c2843d08763f047e28d531d663aa474b80350d1616545078de900fe13242708e2d081e06fc2fa852b1546074c39483bf0fb53f162648fc388aa114c22f8585087e10ec2bd85790efe3ab42ca812b1bd93f06229843f0876281c57686910d1610bc0418eb31f7f12f47dec12b0af53eee23b8fb98866149a79ac4551e693ede092812905753ed62ca847c8b03006c1f9457d8b0211142be4671888e11342bd46698ce219a42274f6f8df20de47b7478d8df21e327d9c019085a0fca7d8c2e303a53ebe13f82d705213eb62d1854c9f170dcc1e248759f1621d27d5c3730f720f2a177c27905dd3ea643b88748e131bdc17187089f4f0ac41e54fa582d60f227d1c16707913e8604380dc906320c4419887290172194405481d90ee20727cfc1ad0bf53e7637c85690f1a0ac42624f9b8dee1c227ccc0d100b53da637b8f689f2f12f42bd4f95893e1b0a7c9c6e10c8a1d8a7c8c37107953d2637b82e31ed120ee16d837304c60f12408cf8b10751fce14e8f490fe51f7e3ef88109f1f1be438b87889f1b09fc19e82d30dca0a427b9c6fb1ee53e2e43b885e8ff7214c3fd4f89905a218e43288629f0f1b843b34f85818e1f744334f838e2e1d927c0c27f05a60a427bfc80910c13df612f869c9ef71b943b34f798fbe20c27bbc3971ed73dac06347e990ca1fa27bac6f70db63dcc151870890ab1bdc36f82d90e111f863f088550d493dce2de85fa9ee320ac404c86f10113dbe391878c90271f84409829c9edb06bc33785fc9ed71fa4432882c9ed31b643844f678d7a0aea7b2c7170d853d8e2098bf68fd702f415d47dd8fba1faa7b0c2810df21c8c3614f5f86c23d7638882ed84f20bb27adc87710753d6638b878a9eaf189c0ed476d8a1e03da3b4c76d0d521da2791c6e30ed50f361ad839f053a3c8c41443c9879a0a841e44f5597362f843cc8be29ea71b9c2ef4f5185c2074a1d5c3bd07560aea7a7c4bd08153d3616d81d31e970abc1e244b78dea12da401c8031e93219440b4f4787b21032402c85310093d160d685fc9e8706bc2de85f89e8301cc03a805d00b602e41bd82e11e293cfe20e8f2c9e7b085c3424f3b879e172c1f24f398b9618e279bc6e10d853cd6313844e9e6714443614f3185e6048407a4f2f8e6a18f2796c02300853cae10a80749e530b741e54f278d4a20f4792c86f10ad3c8e43b88129e43073402e4f1f8186051a5a6c5e716993c5e1bf87171e2d3c7606482ba9e37148c367873a908f21244234f1986b209e418582ec896b11fc25a4f178df215bc3d6878c9e2b1bec0d682ba9e270de439183049e2311c403c4f0f83160052786c35d02820e7a785c1af0bfd3c265ee8605167d3c1e3018bba96db0b141658b6c9e0b06b42fc4f03898a02c427c4f0182c204425e4c6f30dea2f225b3c35906b62d9a77fc2bf06120e6277ec1850029) (ReplayFast.packedGroup 6 0x37cc804c509200f16842bf500583c640148018e72a00b078c0f38ed52007089c800c62d03b53ffe37187649ffb109423e4ffb871e3fe60df82409fef00a403d80729feb3fdc0148ff500f13fce7f38ff29fef08b404180771feb080c11e838f072a375a7f9c45f1daa39c41c78e71047a080c18f8ff185d23fbe31681e09fdb145407b4feb886614a27f3c4350c753f9623984310b0a15342a580a31f8312441f14fbf8dfa1be42bc4da5826e0df403c4d0f886610f406e8cff810a0052664c2ab0d8217e2206c0dd0002010a051c0a31b4a332401a843d0876343a051cda508a2103466480a31f821174239845f087a10ec7798eef1de233fc2cc8035084e381c7f3869d0816392c52784bb098207a403d8b4f1ae2329c0df8fe49b4b332422e845f086610ec6d285991f7e3acc6f480350756047c6d08fe982263e827f3c43b1f9701fc10e80749f7f16147df843f087612f42bd811302663e846c34da59992028c22e84330b0a10fc21d8eb5097a15ec08981331f4236927e4c12b0755103666480a31f821174239845f0a3a164c2ca840d1f963f22206c035081a10f421d8e131a1f109c7a7440d806a161421e843b1f7e3bec6878ef9084e102c20684bb09823f3c03f807b1cae1a746be81e9037e2d3c6538fe59652080c7888efd023e024a7dfc43f08763efa664c0a31f82116c22e847308be10d42c2843f087633242c985951dae3b6466c8ed319ae37ec095857f0af60fac3c384bf1cea3f94004801d005200cc6b282bb01a60ec40bc817d01fe01fc6d88e3f010e07a431c85c50c76010c29181b501360a140cc4fe5887601cc03c807f00f6080c71f8fd31ac933260518fc108b61174239845f086a161421f843b19923a6474b8e9b1d3a16646f1812b0afe15ec3c384bf1fca01cc03c807f0406389c0f4863b0f4a08f27f2cc93192a002400e80290066353415d80d31fca389c03f83bb02f93f960f4863b0c72010c39785c5036a3f9472e4cc981463f0422d845d08e6117c21a8585088210fc21d84511d8e3b247658cc519863f9c76685991be604ac2bf857b0f0e12fc2418e6d0c7618e43d285c51992002400e80290066357415d8043036a3f961458198999310ec039807900fe080c11e8e3695b70bdc07c44838e5e18ea051cfc1014633247f2845109062b6c22d845f0866161421f843b1fd2116c22f84350b0a10fc21d85951fbe04ac2bf877f07d63b527efc3eb1bed2b6e22d845f0b0a10fc21d8e6d1ce616543bf8fdf1bad120e22d845d08e6117c21a843308623fac2ca84828b6b04ac0998d8889071614220843f08763fb46678df91daa33546688cd3077204ac2bf857b0ef612bc25c8fef0c7618e439485230e561ccc2e28ff100fe01ec6b18ff315b6133425481790d8603fc2da8daf010e037424180e101321a941b180c110ae046c43787f09fe7135434b87da95b72e8456d87b102c213e27f8c43d087601cc0be800909ae13341f94fef83c607a471e821503b53fb621f843b0b0a1dfc2bf8113025604cc7d08d889fd7114422d845f0866161421f843b1fd33b2c3bf857f022604cc7d08da89fcf078c0f48fd91c6d3f9666480a308b6117c2198585087e10ec74d877f0afe044c0998fa11b393f8e22087f381be0ba411381e0814f037c07080a70fe6046a7f0c77f097a15e27efc12b0afd3f763bf857e9993028c22f84330b0a33227edc01900bd1d4e3a387530d85332621f843d087612f42bd857902261dfc01a81331e9e109c7d08da285ff07d40cb41b983d218ea051cfc108b61174239845f086a10cc05181b905fe00d400e845119923b3c7688ec7198e00a4019803107d6357c1d68e6f008606d40df8e3900fe0874685c1fb04d10bfe228844105fe3b3c7688ec71fb60fac6858e6e87d71cd41f54fdb83c607a471c8fd9843a076a685cd0b1c7207ec347807f144d342e6858113023e3f467d08daa9a1710ec039807900f6080c6538d5e87d707ac31d42ff88a2161421e843b084e102c20686fd0976130417f849107d6132c2548d0b0be217d47eb86c30ef20eb43ec866f1e22047c7e843ad875a0efc15d4fd7887a3f5614180149fa310f435e80930029342e21e843b08161bf42068ef11dee14ac39487351d120ee43ea87db1a161a5c03f85f900ea1ae410d87909a1710ec0d7869700fe01d217fc43d0876109c20586fd081a11442c282ff1de23bdc68581ad035e01d403d807f1af6395434b81bf1651342e685858508763f4427c87071f6e01cc03c807b00fe080c6bd8e551fa707a46534fd19a1610ec0698fb700e601fc0b08e5515b607a4291863a85ff10f421d84270816130425d86fd081a17c42fa82ff18870a0c5dec01b00290bfe220843b177a310c383870305761b0c17f8d01844a1a1a17fc441087e1ef417f8726988713e406982bb075a1f643378fb71e212ef63bc87810d860aec38180d309f106e6228845b08ba11cc22f84350866161421e843b037216546fa8e11188631047078427006a102c20684bb098217c42fa8fcf1fa23f4c27c8d010cda1de45d086c30a462ef45718753022134066208c431a020aec06a82dd01061a3c3ec4d01888210f421d822b0d0e1a3c6e7808303d234027e9c44108761c1c15d878104563c447ea86869fa331046218441087e124426584a90d861de429587290e6a)) (q (ReplayFast.packedGroup 6 0x89c31681e120221a1c0998f1298f7029c735845d1cde142422f8e73200a31ec63e8e711fd61ca422c901d199e397280ec4511b55405e1018ca6a0270ac41e14dab87ae36ac2a3500d86fe1e326d5c4ab094636aa805c3dd0c5e113a7fac6310c5e1b0a7efc22720253eb63bf90169b5f14247d64dab81c6113a239c5090b421dfc2a385790dfa121426584a70faa0f0c14f82a301c6113c1ee85fb044e1a22071c62b0c521b0a053cfeb08b2029c239845f08ba038c8198dab02563fdc80e8459044e01e400e8dad884a40826d5c435208d334e0958fdc88e73b0439a8ebc81c7029c0f2822d08b210cc22f903319a60e3411e820308e640d48088113026614cc2ca80e31b5111ce053845707be028c6698473022614ca669c4351fbe37ca299c38d029111ce053845707be028c23e81e508b23fd4805838d029a08f41208203007a01e4014901c814f07947f58473014e36b48328cd31d821cbc76285af08b210d46d5850f199e369c7498639044e171481584490b5e32ec65f8ff700f2356c004801d006600c41fa83f1075a14cc208902902f136ae39484330a9a151c08084911b5d334e0f2845d1d9e1cbc76985af19a611342878dab0866021c07082e9061a08f410181e099a71ca4219854d0a8e04042488cd31b5536b639484330a12168c2a68547020212446d68daf99a6369a6d6c45f086636bc3978cd31b5936be22c812b086636bc8038cd31b6136be2198daf19a7021c07083110135029e0f2845120d2114423981e5086a029c82c4ccf886a3ce2053c45908be333c0538ed50256406a053c45902563fdc0534ccf88be11440f284590862334c76a8e99025601ec8038d611dae10841c7823d04820f9410181b50b8a333a7f2c4cb0fa9334e03d80a788b2117c2a98feb0e5e04ac80681e5086a18e42e280a7047a090410181b5199f01e400485b588820664142905d0639029e0f284590b4610fc095857f1fd61cbc2a9845108821ca41c5830d070616d403c801d014e401c66b8e9d084211f47f281011e260782053c45f08a23a6c0538421036e010a2dac553040608ec0db8227014f117c228843f027610cc6678cd31d36029c2108daf08fa04047f2447383ca116423985b5206a3b046f8838d047a0904101905f00ea00a4833c1bf1ab540d60f2845908ba37d4767838d047a0904101905f00ea00a481a505f886a18e42e2822d010641ac687c3d7003210b41f845b588e607947f58729045a116428485b51d8237c4397838d1d8a16842a6823d040641bc22c80830052417a2dac22d08b2117c6878df71daa0e3483380830b6a406c2cc81130291419e6fb81e51fd61ca401490669a1f3fac39790710b6b14240f28feb0e5211642da838d047a080c6878076a0e33fac39781e50e5208b404180290b6a419e1c6850908b208f410180791a1f044c0998149020e3f922dac45f201616d46fc447388a2079421a847320ce4162239cd0f03ca116421984731be20e3411e820300ee044c3f9c1331f42369a239c44108b210cc22f84731daa406c08981330fe636b282ec2e903c111ce7f58451087e07943949071141e41741168459071a280c1e487cf0f72152c504857908e61324502507188a2079482e838d08b208f4101906fa0b601da687c45103ca343c834d06720d63b02833c1e508ba419c7674d0f88a2079421a8d0f20b341a47604d0f845a41640418029087e07947f5872908b2343c6fb838d1fca41b611e81491fc7080c08980789a1f117c1168083005211440f28fe31a1d416622881e520b241ac760845d1d9d41ae21a906720d33ce47495067886a117479c8e96a0cb418c76184651d7d418e22f845d1da1416611680830052079422c90591bee0e3411e90618406417e03c905b8266041a82cc22d010611040f290591a1e00a42288fe383ca10d482d811302663f8c79c8d9c9fc710cc7f1505d886a3ce46f1505b88b20eaa82cc22d010600a422c843308be37c41c6823d040601e408981331b4e078417480de9a1f08b4041802908b237e41c6823d040601e400b81130266343c6d750578b8a0a140cd5055850a414e0618087012d4146289862b089d413e009844ea09b0ba40ef504b8a2a03e27eec5a91fb941263c3857ea08f3b3c1f58ec6a03b10d480e8d60a08b1c740f050438efe1a1a465c8cb02ba2352820c44f207f0f74361503d85ba0f0a81dc5890a5140e616d83c4a06f0eb40be5035837e357a7f5cfeb1cd63fac0f28fe71d8140ce21a8ed507d63b2a818c1bf1ac140be248852aa05b145407e502b82264092814c0bf0081409e2528548a03f089c7f74feb9fd6117422f9005203d3fae7f581331fd6044c22f9005086a409431d8daca04b10cc7d05023844e3fc2809c62d0d0d16d608984330b6a3fce11380e39fe2021c0714feb88be40147f58fe71ce13fae22f90051fe6117422c843520263fdc7f58d61201a40761f58d5ca037089c03b4feb88be11748028ff3203a117c22c901b1fce3b247f58473044e01e400e9021837e010a80ec45920364074803901f9fce3b3a80ecfe71dad406e7f38ed4a027117c8028ff320254066316844ea02f16942bf50158a1215fa809c22d08b2402c1c6823d0406404603b8079201f00a4041500d9abe358c6b290078a121dfc803500b88ba117c22c84351bf637d46fc8fdf0efe) (q (ReplayFast.packedGroup 6 0xf44201440187a2100242dc6011e0d0a2613b828887ff0f441ff485986b23bfa424c84920c9214e2388fde90a311bc823484988b6418a419c46d200d209e41988268fdb20cc3f6481990ca20623fcc8650ff11f8e43287e2906f219441b483f909220fa41cc8491071187e429861e8303214c0c0402790a6009a3fec8530ff910c64378430909f21bc436481f90de207a3f7c8770fdd1a9642e86a490332164352481790b61a9230fc8510c3d2056427861e853b206414e47f9902e0a723f2c815053906063fc8180804f1f9401347e38fc6009a860c01907e13ece1eb8fb29f3f1bec7cf4f598df23d627b6c6fb1ed920ee3dc883a9e871bec7a14f458df63d12857c4231e75103e1ec840e88130f6420447898df21e223c8c6f90f211e2e37c878a891f0f6c24743ef87ae0fba3c7c6f90f1d024e1418092852309fc14845fb8df617ea785c6fb1e1517fe37d85fe8bef1bec2fb4f058df63c122fcc6fb0bf117f637d85fc88170f6420545c387ba170a1f6c3d707d90fd61eb83f487e70f5c1f943f187ae0fc2262c6fd098941e61eb90ae999311c483c46b78d6e332285fc7bd1e9142f60fb8f5697931bbc5e450bb80fe085408f8077088e076a85cc07f1e5700d42358f2aa16f3fbc17e82bb0bea06ca85ac1ef03b542ce215805aa16307bc0cb50af8036114425585dd07e942b62d69026a15711a422750758a1a41d2854c0170029429e2118e5ea04f114481350a5802e016a851c4671f2d427e70e909ba136428c6428c81213d428e03f9096a14310ec2228548a13f16b403f811f0eda05ec007808d07520eec038909d84320aea84ac1e32129426e03f8101212d426622883d7094a0fd284bc1ef212b08540ec81db088e18c418280769f7b11bc28485a31f79424e00c845107ae129421683eea1231c740ef508f822605da016c02b0059423600b81cd032d00b601682baa117186433250898b8a18fa843c41308f14216080876ca107106423c5081883611e2031c58d08f50186030800900c541fe3708764a0fb0f5c22884a500360fba7ecc62d1fb141ee39a85289e4b0a743528f25102941e6019822900e941de09782baa0eb142c3615065a0ca11842318ee490370a74419881aa0e718bc0f05071857600cc10f8078999f0e5466750478a2a04cc823506f837e0112835c3db089d41a61eb801b07e1417e730872d1cd141760f08f1385023c4a82dc981131e1e6c4c550598ce63fba823c0f7168b003c0394b438e421e32598cb4316621e6c5a2503584460aea680c7811a01404e16e901301ad0c161408377060940ce1138f108c571ae431585fb0d1140262cb8528a00b0a04182428d871a08f2053c6310d85022e053828d0116116c22c84611cf204ac7fb88571a8d3fae1018fee99eb0e3c18f428d8116029c230845b051a33d4089812b023e36d42198ff299eb11640458ff7014e116c1468c7d08c210d467a8d691ad63fac1f58d669fd711647fb8435200e120c6b74cf590ae029a2dac4331b550a3621a845b08c63ba40f3845908c23b9409586390b8a3f9c3978eed07d63b7c804877b0f0614242d1857b0e5233cc6788cf5047a090410181b500f200240198031033216d415d828d0a8e402c79fc4850d8533d6230846308b63b942d1843307020c3418b8cf51b57021c0704cf59b7204043b68179010a02fc04b4857837e3cfa401c7070fa911ce1138e7c8117029c22d808b08c639f42308e79086633d408981331fe6366a218c8570d49083e10181b50471022e21880a708c2116c21a808b1db60fac771408b814e116c2188473071a118c1168459041e029c22d843108e6118c21a81e71006044c099808b19f31cd431d408b99be336c0458db29007029c22d84630862200c67ac22d08b2089c80847f790921fda401c43507d63b7a239c4351c020fac6fe4431814e10c42c28cf50b42116c116845910060e340f2847299eb118422d822d08b23b8c6ff81e9071a11ce11e81490406044c8084431814e10c42394ccf91aa113a63ec1e3200511ce63e846108b610d477384731dc531f6231845b045a11642848803071a31f4107cce919da079411e8203041e404263ec46308b610d40f38c7d022604cc2418cf919ea022c6dd4c7d83ce08b4231845b08b210d4808857f09063bb467b867318f9200e21a8e011c0a11ce0f384828863029c231846108b611642188ce91dc633b47748e01200e083e08981331b6e022e1c6843303ca08f412080dd01be05140d0836101160b3414e8803041d10c621a81e70c76029c218872903ce118c230845b045a116421984731dca33946738dff071a08f410190110226333c7508dab0a1e3e846da4473845a1164284854d08e608b422c8e03071a08f4101905b202110c622881e708c2116c2188ccf1d4110c6228843f08c6116c22c8feb0efe401c2bc8113026612bc0f3845b086a10cc21890051bca367c1c686390482037430286110002100a802c1e7199d3fae0f3822d08b210cc701838d047a080c808811302663e846dc4c7b8022113a053c0a71cd6117c22e8e6f18f639cc80284591fd604ac7fb8d45037e329c21290298086080c00e8f10a043080c11e4feb9cda39c421a84331bae165431c847d0a4e1714208849107c239742c0c3d70b0111ce803813708e531ee0538e6b08ba39bc2cf8c7a98fb) (ReplayFast.packedGroup 6 0x77c899c50d0a1e4012880c62703e6076a87dd0fb082244d472f83cf226e05fe6a38c851902199c2d6817f079e067c8808fc11c3a067c22a8667190232142a48551089a1434285875b0eaa1b0c2e185f10d3644cc0f1865482ff00d4235807f036e01d410c8fb70776034c0bf5137a1da39da880c4550bb2174c8805135884e43ea899d0eb194d44c608f8078a25f145c36150fba1f610ba896c227217944ae22a865120d71d6c3a4907520d61b0a880d0750a9a15243a48f94a1f7067c2ed84531cd610446a390fb1cfa445c31081fd220143ee6a390f78046427a876c49707c543860fb86549623006c2ed90988ccf43ec0cf8b110ccd3e5e24b809896230f6431381f7217a06940ef808501d60ba41ba8d9b200a0384392850309fe39e48708e768ccf43ec014912b1cd639f423190fb00f600a48968e5f21ee03440cf8c81190a07dc85e80170406087c876805b039e10447db85fd1fee179c23783fd16223e5c333481590322052896d0e7033d44ae23882272235439e0fb90e6a253114c21485db2181449e24b8700a24b0b543758290a1f7067c0fb90faa2471ca4328510f8036176c1fa50fba21e43ec7358469044e00d488d50fb833e351c87d911790ae3872887d0f71a8e443c72f91171c3a215c735846b006a448680b911aa23f1f6c3ec911d8e2e1e4288dc07502a201e288bce7d222e42e4735511986f21c8c3c851179a8e44560118417213f118c84f51138b7a17e2888c43b088e195287dc07f21f5443e873819ea21b080c11d510b80e600c415d51018d1a195287bc1e3033e320464290f71cbe4404014807b002e189c85e8223043e077c78e805b00b210440e78fb71fee10ec221801501d60f9480285c50e3a1962884c1cd220f034402c51019a8e43dc72f81e3033e189c85e822303be440473b9105892e440e2118700a2030ba40808d9b200a3c4c04380db0e4a038408985031cf2168c87fc46f0afd43f687c819ea1f7411c346821d02a609ba87cc215217943de0cf81e321cf006c2ed862721ce066c0cb82d5052143d625084a90d8543ce27f80e0a1e313f42934f1d819e3c72877c4111f3143b600b8197032617142ec8faf00c210441f250eb840642f2874c3752009439e22985d70cb21b8c1fa50e58ba21b0a871c6e30ecd43862338f34a1bf122404950dd8efe15e286dc725060902de15d80b3016e005286cc6e709594356396863aa12b0fbc02d9065899a102a803c4170e013fce06880609f2f158473c45bb878205ea239c5a70af5067e2dd8433033e04ac73c84651cfa047c6cd81131fe506ee416839a833f16ec22c90071c3a022c01a807908e6067c73b8e7b0b76401c70e84591fee351c680872d1cfe119473c85a9011600d403c820320ca08ec11e81bb0e5604ec84a8f971b35425681290bb06c60bb463fc39b103e20aa2ddc19f1cee31fc089812b023e39e46cd84fd0b7541960f490951c3916ee0cf8e771cf6430c06f86190b7531fe73d819f1cee435470e906521aa38740f4861921a63fdc6a38ca7040601e48698ff718fe351a869c46f08d6434a86ad04700fe435473e50d7842a01da86ac619042a01c403b803508de434e7358e7907a213f421c50d188d600d4867c20300f1425603f8cd3212943361e0868f04e1432e413887ea19317542ee86c290df145443750c7892e0f9a861c4ff21860372862c4ff01c2430e0028438a17713fc6d5509f8bce10027efc0171fbd426e3b786609fbf073402c4fdd8d4a209c1764f978a2a3e5a1d5c0350755067e7ee819f08b2401c70e808b006a01e47ef85a321353f7e0cf8459006a01e47ef909b9cf2119423950838a063e82840c4690815411e03f821d08e201da0cfc19f1fbb047c8238d9a8edb11ac01a8fc2833f16b484f8fdd033e39ec3b690659cfa11c47fb8d47044e3c4463fc03510ae39aa3b6c51d0276186431d86390e521b34832820318fe1db4287800f0a9a10ec03c5065847a08ec332835f058e1e64386839b20c720c439d4c7f9b36080c63f8e790a0610e41e88e6b190711ac01a807898ff1424237857f1b5e3c4c22081e083a3168c284846d0afd07260e481d1057506de235803500e5067e0808d9b033e116481281131fee39ec7ee819f086a18ec31c86cd0202366c043843301c21c4481283630226426c70e808b08b231fc6418d47006a01e4101823d04760b1c0db82ed1042202c3fc82890182025a0cfce7b0202366c0cf90471fee11bc238846b1cf239f473585030c320f4421c504988ce3f7a0d2c02f07b242a20cfd09b1c3a39ec7ee81011b36351c0cf81a5208f044c0958fa10a0639e20d2ce6b006a11ac80b8078833f351c0808d9b010e31fc641870f0046021c1e88007033e0692387c4370c3203842ddd0231cf9069631d863908721b342dd870f0a0a06060c08816833f06940cf823aa00f116403f807700e6087401a8e7d08c639aa7efc5091f2d3f7673d81e9213d3f3e10a80789e9f11c47e74f4180523d02315c6b10c553c0e37e8f029e0f116c8414eff88b64202680c1e91fcd334e0f790ba90ef11c4680486f88da3f72436c47119a52196236904890bb119c7a74701879e0f8a1f3c3cf07cd0f961e783e485d709e417544b58dea12d2377c6ef0e011dde37887768ee71bc43b947758de21dd2202c3d108090ff61e883fc8807)))) (q (q (ReplayFast.packedGroup 6 0x46662d090dca32f127c2539146a32b034c06582baa1bb11b486e519389fe149a8c8c11f02ed463e237812b00e546362ca8476a3131dfc2be51778eaa151a8b6c5db03fa0fd40cf8654a2cf11bc2bd51658256411a87fc12b21fd455e0898144a16f1c748025095826a01ca820c5bd0d8533fe2898cfe9fbf144c2888dd89e8313042054f21885639f6235802f1e8e3d042054e7b805e0f64215885c9cf312f42fc840e9cef15342a486e30e321b0a33bc509097a167c20786770af10de639183790f15397e014842908d6425270ec5190a2e37662e885d70d85366e011916499ff18c42274c85894a109c1f74c818b3e151a56ec4550ca929de06a80cd05751c3e28484550b3e15242a684a7093e1d248a3904082ff366c387846b07b229dc014817f1bb233fc56e8e7710ba39e42c584fd0a4e124424b916d1cbd2b76387846b1b360f64287917714ee33fc7908e1d03d200a4387846b0816005c73d805f0162320456e8e5f1b36321479c861901aa39f481a90b69cf729dc014870f08d633fc2058f4715ba397c6cd850f1e4238740e791571cf611547ef5157836a32040f48f390476185c10184c11e2a0bf40f050a78a123cd27efc3d92276113c3118f049cd7119421c4cff99fe1c3a6cdc70f02fe37646cd808719fe0f6453b80292306455a67fc42b14ed333e03990a700e91c3e735870f1cbe3f7c66783d119fe459c73b4cff882a33fa8c3c3e1130533fe2878cfea13b02140cc8285012d33fe1e883e307ca17142488a771e4200a46408c851e7639ec22a918d213a3cd41ee844b125244ac3248cff112e151c02884eb228b2444307899c99ff005c02f88b7012a060c4aa4ccf9fbe1c3c72f8e6b02fe37646cd8087199e39dc27f84971f42149c09f8098999f05fc6ec8d9b010e460c73c810719fe29dc7908e1d19023214284859f228a11542a4854d094e127c3aa91471cfe0f246675145a2ba39ea7efc70f1cbe39ac1e8841121da3f7a89ac22904560aea7efce7708221c3c72f8e6b07a20f8c8c391890a1e10441f285c5092229dc6408c85231a3f7c84e91350c4e07dc8a251359c3a11542e2817f1bb232046428621089e0f74895868b1cfe0f241ca892704821924307854709ce262a84ec1e322693f7e014807d1fbe01cc03a80cd01aa04c484e518d94ee07dc238844708aa19648a2875b039a3f7c0ca80d50521462673b918708aa1c3c72f84111cd60f448c483e2a26b44d4225918ba25a45127efc02900fa3f7a67fca77002e00a40bf8dd9088611bc73c8cff230546266cd849102fe37640838087230639e4284859f0a91461e3878e5f08223cec73d517d82260ba406d5035843e40d28b7c135026e0aea869c4af07f9429e1bd909c8e1f2b74853870f1cee29dc00b90691cf6434c8b684911e4238740f483d7005232046428015010a023404c80bf1fb606d40e781c704760aec101813100f145b68348e7b14ee3c8470e81e907ae005c014858107de171422086390c3239f4113801500f203bc0f04f21802e00a403e8f208e1f2b7473b90a720d239ec8698d9b09fe39ec73583d114ee00a40438fa1022601cc03e8e1d01161c3c21c516b8b1643c2853c42d14ed351e101807495bb424c53bca771cbe351c21190a722fa29de6a3817f1bb245bc8538d4702fe37648b590691cf6434c1eb8a77083a39ac42e8f471cf2162c27e85270922160456e81131e3d2b760db8079010608747a14a7782fe37648348e7b21a60f5c28e916d004639ac42e840b1cf2162c061811114ee134c56e516f803a00d48b28e6aa1a7116486950a7a2de351c8b58e7720fa429a8c2c115210545d641386a4a2df351c8b58e7720fa397c8b791751cd5460e08a91818a0603728b7c41d22dd45fe30c8638a2f316ac2a3516b9a8e10448b5917922fb449c72f517b845640428adc03100660aea869c47122b6434a8bcc17f1bb2104421391691cd541de0989076a2d710446a3916b1cd6109c8ba8e5ea2ef3cd473d51759cee05fc6ec8f3b1cf645b4000917509f614242878e791b36045406e51759cee45ce23583d91e6945c68a3844ea2d745ac6a3516f804645b60bf90a51bb145ae0bf8dd9082245a601190a4a2cf10548765165883a429289dc3d92275458e01c82baa2c3021c04c515f8972123a8aec4151e75456e30c8e7ca2b3030c4f650a581860102292c5890a49199e0f1819682ff05fc068817f00f600a433390a4a2af217473c50fb8e3a0c12333d0fb1cbe199c73b91558822449a8a9c12b08de3fda8a8c07b08e233247db8ff6a29b01ec87ec0291f8711c47e1466782fe034487e817f0cce3204642914ca29f16b40bb514d80f600a400b805900f600a40e381cf1f6e01c40ba817706de16bc1e2514b8bc2103a7e5c4711f95452623185e707f9451e31286230d85451622a9144a283064c0cb85d9052143ee216817e833f189431190f482ff43ec6a3817f1cee067c8828e5ea22f183455250e587ae114c227417fa1f6351c87291171cd645040bf8e5ea22f351c87e9116a28b195432c91438eaa1a6a8a0d0fb033d44fe24884bb091d067e834819ea27b07cc32a506988a641a2872c19f08aa199c6408c850846397c2d690ad094a1544286850b07da1d6c872513b8c4242aa834c5db20d144e625783fea26f07dc0cb513583c6189c85e8f350446) (q (ReplayFast.packedGroup 6 0x11e2973c59508f54b9622586889d7311bc01a8079097a3ae420752db9d463ed477f92b308224b6a962c38f25894b8e0d481d2a5c311ac01a81b70816044c2578562a58f32b434b5273a4e63a8c03d842b258d4b663168688a58f37ac963847b08ba4b6296fc45d2593163c23d5273806a11ac65691d308563d1c75cc66f0d2d32b675c8ea325be3ae420892c9195632b4235803508161304939807d00c203546675273a4e63ae27f9c0811fe54b7e20c8e98a5bb112c00a4eb99d464b7403f8deb08f2117c75b847d0d1e166475c52dd9d4611e490d845f1d323adc10e91d2a5b73a6496cd1ff1d614b5e36f8faea5ab117423c52d385ca3da2968c009032d4b3e2319294a59b00bc7a352cb8b7a17da964c24d04ca3a8c0e68d551dfe474c74c52c78b1e39ec75852c58e620c7a961c1e303b53eb62368faca583080495fc62723d94af62ec85d30d854aee03a82030cc94ae62378072a56f05a40aa81b6a56b01e40af8074a567161c958c45d08f54abe23c80a308f94ab61dc83b50d354aae22f845d1d65467e21f919ea55300641f952a78e6a4a9630c863aa54711c401a85f11e8d4a8622f847aa09f0bdc0ee42fb8a320bec827529f8bb2174c83a529d871a090294dc58b09fa41ea94cc4210e014a5e2529244a52b008c20052938e5218da948c07302fa00c401983aca51f1aac256528d9e860fb2945c12b036d4a261ec842710b909ce1d781cb04e54a1e284917788aa45da942c0a909694a0e3868772a2c70b143774037806e458a940d2751c1e1634700527f80a20b8493d927d856a074a93dc05105c2035a93cc13301f949de05f84f2a4eb16642c88ee2a4e735542128ea2a073098481c527184520aea937cf0309dd49b60108812a4d7093c0ed50ab87b242aa934c5b71e49499e01a846b0815499616e83c6a4c7167c70752619422282c30789f8a09f413c07d525f884e0fb292ec42108ed496e22883f4a4b3044c788525584b60f22928c41f08f1491622883eca46b1b2437751c38ade46be1bf878ea35b4324854c01b07e92aae5568aab06122aba2f9c1fd238508860828350819349143ac875124b6494478e91af235a113422280c90f5e1f1490c86830d0e41d42f985bd0be208847a8842f241503268d692450eb21d4485485350a62494478e91af0a16143c284844502f60324113923524aa01e483a85f1015e4962854c50f21b6407a064c0c9008e024c854525b8a1e113422282170d1e3fbc7898686a4b3131421784eea48b46bc226924507723f3492bc1f503b549168d7850f0a1a491480f5251894a494292ac50f089a1114929cfef1e261a22055c0af01560052928cf1d0a16143421f801b07ea43241139234a49f109c83e524d88420102925c41f084a2fc28d7c6f70e0646b4172850f089a111406584e51e3a41d4924913520e63c4c34387bd2492143c286844d088a10fc22491af0a95492608292478eb2152a78ec281203d08960fb85de844308841128f1ca153112485452459e26475c3ea4a55946a27dc04a8a54a487172c91d52418d16470a91fc1f703bd48f62e2923b883e0f9291cc6fd0dee13ca91bc0b5002948ce00b8198a35b1114224843f089a143c28691ad020a46be113911b235e002401a802900663fbc78990050d120a847b985fb03a606643558290a35b46b40fa9232a46b113422286fb0df21a22919c227089a076a918c84f10f148be2539074a45b156c25a522b9f52210a914c37b06ee3fba913c1ef1fb1489690792231a9e10546ad522388461074749520f883e10642128d4ca417483c9055221802e01540cc521f8fbe21ca90ec6091601486e22d8478a433113422292178df61be4341521583c6077a909c0371e8d48465838ac906222b32907d20f167e18445ed520f8c26183459b520d805a017a905cb29175e183c5dd52099d3238bc42b8d54a40f131420384f8a35b14342878227235a05e48eb901ea3ff0f648ff520589224802901c61908be10e2900c47d0c7210442e283f2a3ff00d442e43ab82560eaa2a8c4cb0815152e2a5843f0aa147f622680f103c147ee17e83030f1547e602d805d035229da8fbc515024615ea8fac019085239f272fc0191cbd47ce27f8fa0a3e3189c0ef51ef882646328f6c2f703bd47ae01183fe8cb721540c946538ca6110432d51e98cde212e0d785f88fdb031c2ce87ed1095479e050813f018d479638c871b089d478e1b48774a3c300240cd51df845604a403b51dd882611da8edc3d708a2113a3d6c7170f5a1d8a8ecc71305dd475e1b69004a3ab05ac19d83c6a3a700d42358074a3a31c343ba51cf8f560df43398f58a39b1c7480283752179472e3cc8bb786be0e6a5d8c66d0f1d2eb61ae839a96570d247d74b2781ce0c12592cbad16562c9c3008b24975b2ec4307860917592ec65db86051761472622e8474a38f0d748e2c7a305961bbc7c4839aa387188432b51c18e2e1e328dfc4fd207546f628491bb88da113a8dcc46d203139ce208817f2366386c0f78e72a36f11c43424e739fb239cc8dac45f08f146ce783817ea363161c23a51af842a18b42389047089e047c8d6d0db1fdd425e6699096a3570dfc3c851778b5645da8d4c7290a8d469e22391a58ce215e41bf878aa34701fc095817ca34314248b3519f889a19528cec1010a1e15228cdc44d0a91) (ReplayFast.packedGroup 6 0x217465c402799fa3014013829887f3079413c82770e520c8214cc4550c4e19643a4829783be43a40ed42958336473432c4027a1f230140138add0202143c08f80f7002611543138f350cb211c48a14027980a33f487c802704fb315c0bf8e7f186d009e28e90f9053209f435182970d4209e413d82770c660f3c1fc8027052a07940038e7f182a038418e832108660e3c39b8479210e21c421087e2852b09f413c83cf1856306c9c6934d022a007464480e1086611e4843841110ba31e2013d0f907f209e413b80d90a1e009c0f28e7f26be0c74248838f22ee3122013c299052e0a541e78c2b26be4d342488f31004e45dc6a543f984fa09e41e78c27269a007496f8c6307f2305c070843308f2421c208885d18a10fe661392df18c60f3c9a6801d08aa143c9af849122ee4d046368c510b32486c1fc91dc980b30fc67e90f918be4d2409d829904fa1a8c14a86a104f209dc3198c8703ca301461180db01c20c8418e8503071e046c39b884f0fe130161e7827b04fa321c0f28007003a09e413b811f06421ca49c48ff700f2405c6024c3fa1f230fc67ed3591982336c9a792bf1839330695f934904fa09e461180db01c2044c21984fb0a0611ec8438cfd0b0a428c6604c5fa692317a9acc45526b11fd621f844d0cb10476208885c804f16641ca847d08f60524209845d023a009c3fa4adda1f2194c394937d15ba4d249b04c3fa69230fa9b0c27904ee321c9b08c5e987f321c62f8e7f187d4df6329827726fa48fa9c8c46f025601da9c7c00d03254e3613e827901b54e2e2378078a71310ec2238658a70f166423e510b9f6e442a9c2c2db1e29351e00e8d46a70702cc2475381893e153a9bfc6fd01720aea981c2d326054df619b833115914dee22a8761020a36ba9bcc77114d94dde2e287290ca520c63cc8830a6271e5c989537583d64a9a7b5c13d1ed547be22d91eea38f1b1c8e350f7884a43da73cc4671cf119de2338676a6471b34991412d8b5204b2911c425244503262d780c8a12f01fc84b51d585a647526f0c1f91bc149961b892648d970b14365531786be4c5a983c365260d4dce0fa91eca49316bc92451cd866247328ecc36523b1477e23891dea2bf14448af486f824621ba6d2c46f1b494dc619d92fea47f189c91f536f8c5e170a595c6e516554db62238656a6d7115466d5369879e4d329b3c41507c94bf622a92fca6cb105484f53638a1e04042a6536183ca0c829afc27d04ee026a9aec39504794d6e3b08e68a6b3189c3b08658a6af189c32b5355883e46d29a9c4fd0ac539fe0f28e7ea6a31ba42ef485d87b22172827c217209d4d3e13e827921e54d3613e827b000d4d2e28485a30a914d2613e8277092e026a94cc59308f54a56208907c9f33108423c4f3184fa09dc748c0c3012d3a2e21490c09cff09e413b8e7e9d0b14346ec4e7f871a0c7273ac45b08364a52640c509190139a628781030a9d389607f8f30842707c4178821303b1378631382f103b9352e73f8de11c4a352c20c841f1cea39a48498e7b1d0a4acc7454e8f805201ec7cc4de1a36a3a447478de11c4a45346a551b18bce299a747c47d1d1e486c73a4e8f9c4a352c2c78e7b1d1538967128e6908463a3c73f452f8a5e113a876c45d23612b763138adc9d1f38947348e8f1bc20f3c8768e8508f2117422d8e8b1cea12f47de4e8f9c4a39a40bf842107ca3894734817f084242940118e75003a3894734817f08424a6423e84910b1e16547458e85268211542e58e8ea68f13f429453458fc221ac39d503f87b640fa9a1c60525294d061ec846b0a12167c25e844f0ce215e42a38677026e3d627ddc5950842125c7dd533f884a293a99ec5c522fd4cee31883049c4b05fc2128e251cea11e422e8e8b267300d49444e2590ae38940bf841b244e43dc748533787a213f42308438a66b15bc3c650ad8a1e040485653338b1e11f2998c4fd0a554cbe2488526a21f114c887532d803210a41f74c8588a2321286dc0f121b539ae27e8e6aa00b107484f462b8c564012932c15924c9432e233846d0bed1dd61b2871305da432c3ba532b87b200e400a4681897e15ea33dc67b0d02113a418c70d1062472a994c7110e754c863669320a64f157494253258dd63eba991c31b05114c8631a871106261ce298fc2d124693dae05082c91ed62eb298ec6d1051120c641887388d971b2c144531b820a4c228b1c6cb22c54c661be878ea62f1e6498ac70d0eed06ee3fc87a503754c4e386835f100e20243ef8fa9105621cc3bb839b0b161cea988c6ef0e764c3e4278860a38b1b1c8e2530d8ea61f52985c4ff01b94c263ac854ca60f1c4c3bb45f38d1a17ca982c5c507c94c0e1b883c6a6030b6414852ff8dd63e0297ec7610cad4bee44e80149f170b7c3da8f8aa3f30dec8fc412d8f0604b42bf52f98db61c2297bc2e1057549ce19f83c8995b32b46aa92731d323c1c75152f58b3211ea963c0170516073c0c94fe184760b1c11e4eb983ca3992656cea3195a3bfc74c4cad9d723a8c9638425195a11e422e8eb10a1211a434e85ab1fc14bce20784c91e8d4bc63af86c295b7143c0818adaa5b707d40ca5209857640d417881d89d733aac656803b24123a8c96d92b31bd63ac40958eb8a4db007c93652ef806a0052976c4c10bea0aea975c6c301c60f748de52e9884a))) (q (ReplayFast.packedGroup 6 0x1cc09b93dca873044c09990251b6d10c66778ceb1c0200a42f08605048208ec1c0838d072a080c0bf8eeb202201d409a813700aa06cc15d828b0e0e014c17343fd9dc611c46768ce907fa100423f8025096a20f4218870b044e400c8088fef03ea506e09983048757107c1d545578c32480c330855708f548ae3bb922b0b354f8614582e693e7117ca1c43aba7c227cca0d92431a7a51242388eff1c7611e422e83ab1ca5506e9f089f30106490ca0d9449a36a3962a0dc76d1e7634f477f8e3a93e73cec4f95029806a506a6dfc1050a9527ce4f993e1205236fc8da94510256169c25e91a1224e3bd2a15c63103b536fea158c7d08f210cc22e8035194e080ca1f8c830226047c7d08dbea85711ac01a847908fa11742c28d79283704ac25e941b287d40a6814944aa063047ca1e502993e64f8463e942b1dfe11e422e8ecf025640c48148ca6a857486c6b04dc385a60aea4f9d3e113e650ac04181b7022646d4a288479026610cc7d08dc2a857020c1ef8697085e293a4f9d3e101061db40418cc907be10bca1589f31ea228741fc9030a85731f490d847d1ac237dc0a18ff8a7c33cec9f0807b289210ac8e98227285551269f0914d28954f8679d94491cf651349f05451a36a11e4a27c45d1ded4f869f091b51c295136a2480ef9cf603baa24d44924860fe471d54499e765124a25cf07236a3b52a24d251288f4f44045544588d63fdaa21c0171d1d51062328c3ea87f11bc0958078a87b4dcc17b943b81fe113407c40c18182206aa1cc6190cc550de14886a9052d50d608981b6a86712bc0899352a86313fca17c4970a4d40de2d890368c573c4c315542d8dfa1be42be540d83ce5032a15c697149d50a62f389d895b7047c56d54278b2611f2929c22724a6400aa12c12b2847089c6415421a32a0eb40bc541f823e04048508078a83b3c4c7f74fc988de3f22a0dc40f0cfe15f2a0cc7af1eb1505e08f908486ab0d540ea834ea82b4c9414886e50a95033e00b80cf04f9504e8a68696a8230dbc1e2540f86520cfc0ef540d8e6a18faa05c6191e7150261c78e04a80f0ba407054058c32118c21c540386e61e3a929c1f524a54bae3a2875125d550062a384cb0fa14ffe238822710a60a6403c53d788ba4f5a9fec38d051a4f2c0a2467787b219da9bed03526f94fee2c38d2aa7f300d49fbc4bd081d4a9e0f392a68cef19dc8de53f5803a01d29f9c47f1e494fc60fa828b03354fbe23886f90df64b6611392d8a72f0ad41579396a7bb4f649ee53ed868a06629f5c371067e0f0a9f4c08d00294f9e22d845d1c714f962ca8e4aa7c7172c31f53e1a36a4ccc77b53df8c12299a9eec05914ee09fc35786c10bbe06629edc02920654f660e781c705754f5e30c8c3ea7ab02b415d428d83ce0a329e9c5e717694db603a8443088e11bc00a81e100e202ce059936ca7a307d4801517b88d600a42158f470bea102c26083d926c2005c8bd805f039e3c5483b93c8a79f15d43ea53cda06a320a9e5c11321a14f261158c8281df11ac0d28227190602cc07753c7a78e320c1b8837f0fa94f1e1be836f0fa9473623591cca78b107c20a8cbe9f2f030c0438f9699f3079c67c4b4588de04cc5a280fca787108c6b553c1884634da9dfc20323a54ef620a8cbaa777160c269857ea773186421c53b7812a051a9dac28501354ece11581371e214ec60fa817ea75f07d49d18144a75b0e542c88148a48f040c2d59246a75741dc03481b2a753023407e53a785ee07d40ec517b81aa29dc83b917aa74b207c3f253a3871a05fa9d0c49722d54e7e28780f8a73b16ac917539b820603e29ccc1030a954e5e09c80e500294e562ef86e903254e4e17b813881df089c7f7901101de48a409c538d8226320a9becc8303b24db61bb80ef02714dae20a84231ab51d7e91785490ebe41d2917c54d245e152a9b4c39102914d8601480171fa94d7e222843b0a9e136c2a65359832200529a7c00b032d42560189094a69b1be437e812b0b054d26217899aa6870f642178896a57f10fc2268656a3c3086c03b4ccf80fe00d40db8125199d473637d86fd006a103a8a1c11f01f144f603f821b025201c2897c45f08ba3bc2874c45f08b6358a843c5870b2635f2796c45b08ba357a73fc1ff0ec2194a709c627227936be22f845b1bf134262b7857509e533f62c385931c25338e37d840e998307fc97e4c879ae247fc6ae4c7988aa1944226854698bf10ec9b64c5788c647aa628cd1d230a35a2624c45d187f140c21c4c2b8822105421191ff1ab5309e0ca91e104ca093403a4c23884635a260ec0c3214a000404b4c1b88c24d0c7964c1788be116c7654c1589fe13f46da4c058a06045406f4beb8c4e08540ee4add8a5214b421983e108ed1f8e141828101f515962c785991de50fe6209921a804f07dc013429982261dbc2b2427d839e0162013d0f904ea009c2e2827d05321f8c62b8beb02fe17642e9934926d6336c1f383e520ea124420a83f90a9e151c95b8cb88fc748f401346a18dd23eba14cc27d004e43e413a86a117d617642e9934926d6336c3b0810520ea15342d782988d47146489746a184fa330422a8761020a36bc928845f08ba400c68442998c4e44b434d865684fb009c87c8299247a09f214cc0270b8a48f461b9369003a4b0460e938d07ca0454208841519c6) (q (ReplayFast.packedGroup 6 0x3ce605c93829e4f0f648558687237a14348064f258a8e39f62538f9499d300d42054115822a4eb2602c72d20112da62a38afd89221c02432c50f02061532053c1e120e6029a40ac20324b112062c5934687571d649cc439383523ec21c3c02900f6033c8a8422b836a0a140ca4025870e08ac1d580251c8a11ac01a8f3b08224f0442e8ff71c86044c08f90831b2d0e1e11583ab004a39141c381e303d605fc235803518ba316479d84112782102c42e81a5258e13049be4387804a0eac1158e451b9631748578d371cf6390c8c28d9722f6502c723422b87560094722915d1c6900961c983ab004a08ac1c390af0901199e1dc80ff02f112060f4846b006a1204113940b1ad90e4e1d58387072607940bf90311b6e078c012822b0cce35ac04387f30406108c0df86970e02449c022823f09223b7404a92490b5a04145648eeb10aa2bdc3d38b048fe7320c8be81d887270eac012822b070e35ac80b8035190650fc089811f07263b8a333d3c30e02124423591271dba16b48148ee3044e199a3f2c3591e49199e01a8c83283e044c1c9d0831b6d0e1e11580250756020c1c381e928160eac012822b01060e1c85783928c3b020c3b64393806a3f0c6b643879ad638046768ce9036e044c061814507260e341c3856b046a00fc000926d0132025c403849b051115ae80b91d284f707d408281db088215320c0c27b030110c6080850f228508ae1158025075610c2280c5031b5512d66d990831db51206a1f80791ad2044c08f90831a3910c69b58f3a87fb118461f422b804a0eac6b580ef90ae3b02012c02501de052e215944281df03bc012944308223cea077c3ab1d8200948a98ee319de33ac068807b0052453434b8ee90bce005c06780591e8a071c4ec8fb700e22c6c81a8223002a02d45e385610aba2f7c5e785b10f1d00961d580251c0207a42e580ef22fe380a097d07719050096012842b08d600a47a3840b0976130473d83ab01de1adc09780bf01aa13340a580bf08d600a47a386b7239a0f6400b801501264ff481a93a702fd052e8e68ee3230a4e846db8edd206a320c089814b028a10c4775412f825e07a423580291e8e1adc1ec80171cfa017c00a81b51e0a08ec8688069016641ca097c46b00523d1c35b8ee3005247341ec801700be00540e793d9010a460c6db8131279903be077802587560094097915d1be1081e1ee8014829716441ca814a825f009401483ab025e044c115412f804a04bc1fe83ab040e02fc2404431871a10c2240d3af20050ff61d5820700520eac8198029002e172c1f2841100b6017c03481c7039e0ff47f88c0487fb4ef420a93ef20ee369a097c02500520eac097822a85cf16948c4422ba066081a097c12f0049081e0f485cb1e7645fc0dec4151d8504be1d5811303d2457479c8ebf086e1fca075c61d0a0210e2012c3ab025e3ba476084150bce1a5c0128f4514ce01545da4025875604bc00b86971d823ba42f384151c020094101822b2596299c1738bb4804b0eac09780170d2e3b0477485e7082a00a40128b29176a017c5b4822f046617f406a8b4f170e0abc0fa83c2804b0eac09780170d2e3ba401285531d8238040148207202201c4221844700a606f408a8db703c200540759119011a02442628b090ac22bca103c0171d823ba42f38553022606f402984ed143e299c4528a690bfa4b2c9cb860f15f906f600b841500b20f9400b84150aa638046768ce90b8a17341158207040a48840cb828503c607d40bf838d048205140a4831d064645240de80a52502162c3888737109e1f92012c3ab1dc611bc0978ee91c023b0401484150bce1a5c012901100e6080c1738bb507c706bc2fe42e7802e3b0420a8055260a08ae333823d032e0e349d84025882a3b8c6768ce9079e044c0998db707c60f942e685c722924d9423f8001004a037425a85071e4d04be1d58ec1045604bc23084710cba0eac7008029079e105400b870109220f942e685c7044e404408982e700be02fc8939185028a3b741fe8db685cf33bc6758ced19d2071c0e7907705cd04be2388029044e404403a805318fa005c014812f040601a402c81b5047504be208801708e200a403a8055025d10c6923817e825f0eac70083e50b8e173438084610cba33b467483cf025e0b9e2188db6825f04bc09882e68863460c61f8c0509021c5440a42e7875638041f28c7d0e0212442a98139224e3b7417383fd871a0e540bf92471dd50b9e2e287010922118412082e70c0a434a173c1130aa6380489381491dba161494084f31dd61c1c381924705220662115c3ab1d8208ac20a83ab07ca171c2e68c7d0e02124400b8ee308e233bc67582e707fa10cc21880d5019a449c76e859f0a1215ac808886524e115ae08981331f4236da218c02900be06d430a823b0dfe080c27c84f50ad64042173c5c5002e11c46778ceb1c0200a42f08605048208ec1ca82031dd640442d2877f026a04dc34493d9089a2c9402f84d921b908ae1d58ee319de33ac1ef84110e020f942e685c727ba31f42e28e01002e104477184711d8200a421883fd0866022c1158135212a12fc05e901100aa021404682031b6e037484e813d047908ae2388cef19d638040149439202201cc101822b0452015411e82bb07020e5414582e70e0e3baa9eec01708e200a402980cd1992) (ReplayFast.packedGroup 6 0x521c62791ef18a60f649b047e38a1e1f8a65ecc2919d2319465e8fe308aa4bc48c28c1899d332f428480831fc6424c73d84550ec2313c6298547079e104c7e04cbd985232f42c78c650b2a31842cc8c6f19d23f8e0418fcf804a424c6274ce98a120a0414184550eaa153493c8106997b312c154829f078633a44c08cbc99d30a046748971197933a613f830912b632f69b08082997300a400a47f388423cea0e2c03508d647340e281cb0fe5321e2e2849107e52a1ea208a7d800a460a3f9d16f293112661228c828927044c240c493036d000e30c83f700fa1fcc001845f093212049738d5d25be46d46af841105171144252828b1901126624080030fe60fdc213845f00fa4b9c96f924f190d124e1298c82890330ac001428ba5264912001c7f307ee01f40018d5b006a4a2403e83f71ab631449278d6726ea3f8a001c7f30c320fdc53e8cbd1972006c5438ebd26ea05fc0fd80031d7e11bc2408fcf197632fc061801d006600c401f81b503260a2c9044481a9424daa001c0c30c3245ac2c58e6b0902124c24c814d07aa000c002872b0fc200fc04b8807058e0a22543ccbb197e1864228949d0b8a18e491081e303d61ca40bf8215216a18c4a2590c91b4e128c8c28c811d7d29f63f9803508d6473406186190cba109c6748f47098212ec35b946b036e320ca4c8253049e3d0c90584d909a229f4543546b81860f5c00d8015010a024c04c809702621244142946b0b02064c2e281e30c7152a62e085f8a94f1ba436154a58226501aa50c113026640946d3536b822604cc8618da694fb2a040a08a7c9fcb3b842c58ee68fe70fdc03e87f31fca490c6a6803525be46d408e8d529fcb1fcc615c45f25d11fce1fb807d0fe63a4c9b594a08fe7186403e87f31a9e3cec2e58c2b0c7231440f58fe3a92605fa3f9c03508d618647f290af1d3e52943f9841119d23d1c25784bd0bc23a84232858b26a63f8c3314fe58c3242bca5287f308223f923f9c1fb214a000410a94930fe6367a7f2c03508d633a47a3885d0bc23a8423291850cc2367c3b787711d4e1d6492383b70b563f92a52c0350c3205fc0f586390c761714a528c1d83de3072a52c0c30822184442e803f1d4200040018465012e10e418b81450ab20532a2dc215216a07bca2d826aa82b12eca0a54a382260c240a254a19e763a4aa36cf452596065a1dec3bd0fb55056048946ca13f0b5ca0a43f79e0e0fdc03e90051a4e427c6a7936b1e7643e46b5509f80fa2ffc601865d213e359c2289079162252746b585c50baa186431c907503c607ac10a81d902fe42d4a4982f918a2432425191a90eb2320284fc01b00fa2ffc60190f91ad64dd40bf81fb213e1044a5085d5042a076485a82f9088243d41f754a180360fc42209396a13f01f430c83d1213e39ac2378d68a13f18642f3846307a250147358663213e13fc6b48203003a3474a4fc13300f1527600d9098a353111c2cf84b92349459e28a813322cd18de22890790036496c2e285d50c6e41d48d44c798b561d5422a8c79232e1942949c5c52525526e8f286c29d0b12942d586910eaa45dc63c850b1d09526603c824b00e5525e31390e4a14f11bc85354959902457c3a65493842a07c4a255491883645a2a47c41722d1523627f8c04a00b008c802546f8e5e51baa45c2f7022101f60e68d0b00f952268a3945880fb005c014807d042a4db2747c019085a3a3aa43c3d700323f525f5c1f317d552160899082a907420c6d35481a5be3a5aa3fc6bb0ec951f620f84151d8142562379094a8f7005ca294d139a22344c15d4175823e05d2a3cc10913f551de2d587550fad4bc63b088648e9b1d3497845658b2a1592a3ac5971db551ce0f881da9ecf1ac47b3547197762ed43048b289aff4d546bf546f87220c7aa26c5e1289951b624f848ea8d7072c0e282baa3bb116c8ee5469805e10ac02f870909f142468488296a10f421c6b8858d1aed519e6a585990b1a3772a32c1f30cad518e39891bea8c311342a7545f84b209340ed545d8e6214b2a2dc1d90c62475aa2cc76108aa1962a2bc2e906a1100600e8400a8ab0dcc34340fb820603ec19a8e68a8a709fc0c9545188de04cc039544d8c5a3cf2a25c2f703b1370e13f8dc2a893085c7f74c1d81863072115c22b008950f63ac8106a873169486e541f81860f942e28c1d808a08ac60e5407842a320a06dc08701b54ff67d487769fe7489c6fc46b5815a035a0e4c3df00fe3cec208821523a64ff4014913d00e204949de80d11fe6072437e86a70d6a1bdc27a84f70b5a12b29fec07f042a474c9eecf3b279b107c9b553bd883e4ef29e1c423082a35920bac0ff02e9342e03f82151a154f0665d841717fd4ebe03f93910436169c095942d231e00cc237919522160eec8d153998c2e4e5e10a90b49a17425c1da8d0aa70701fc9bec215272111d62c68474a6cb048c85152ed8e5a4a92940c855033149c60f88fd8a4db2b543d18b04a4b3021ca034269838a084413452218c3218da003c087000d462627f8438a2fb16b46df517ba24e3b828a4c1ef03bd434e30c8482a13b1bdc37c87d8a0ef11a43ed87d70e0e1e0401b840b25da3d1a13dc20304f540a601b885ca02f1ca43ed501188d2129c24f80e30d0e1a143bc85f10d8540363b787d68d471a8c07e5009824650f27cad1ab02f1))))) (q (q (q (ReplayFast.packedGroup 6 0x11448de4c3380ea0dec03947138e260bb2617c5db0036065a614c017032e0b549ec802d27d130962358cce9833123405a8092982316ac9844c0b81d23262603c4910b012fc61408a3697d300d42358f4694cf11c463d8f10946711b48214a3185060f6497747e382021f8a335c62108aa46f213acb450cd632ac13a8c0b055b01f401242758cd632ac074802504ea117c22e8d1122ca341a13ac66b195603a492e8a3104ea044c09590831a0d09d63358cab004a03a403f82ab05520a7c1569047036e09d46894a3181d20a0c612811f282e28c42c38d0490670aac14f8833146607f40e9466b968a19aa519c27f0bb60662335c01b07ae0a0c00a80351e0e332a07ac2810506047c07f80f48ae3161c8784275a1ee332a074c275045a2d1401280e919560f5c6218b4501d209d411680251956141c6058c45006a524466540e984ea08b45a2802501d2141c9b083d91e0e324a074c275045a020c0f48b45004a301c8da847d243611e4957858508ba03a45198c33198e3ed47f38cc30e521424252854681d3116421a81e905520ab41ec803523a606dc7ea82031a0218e47f0823d04761b345f88c0917d2103c533866b089e15c4620813909ae050c07489ec94cf18145334be9850209fc337867f147a28d4536830917d1302601a8f4f1e8d301e13a822d01062d14012841117da0f6401a91d308d63d1c7ea82030bc227cc78e8bf1803632c25f6cf07084a2fda519c275045a2d140128a332436324a5f4d31305112ef62388f11201e01da5a2c281247d29d600d8201106529c60fc8a5d850247c2524c38d124d291e1168024948729d409f8ad2947f10dc2954a3b8b2a4a8251bc1ef03b128c61408283184a40b468342eb83fa0baa419c27f0bb6066a2f6c28117d50bae0e6947a84eb09d4175807d17da20cc61784211e7617b2419c07d17da20cc01a8eff186520ce1eb8c428bdb43e462242eb84ea4b7c17585ec8a0b529478f42eb87ae0a0c175803517790bae41984250a0a0baa419c3d7050620cc852801d177920ce03e8c0905d62fdc22d84770b0a16642ca8c11180e20cc22884a50a12409c099943d190117b696f827500fa17b45188a3317e245a46494a3393fe2fc420d8c9293ff10847b145ed80fa492c2f68a3300fa27fc51d81fd283e449c6034a339f6a32822f6c07d006a28dc2f68509147e2fc451980c308ee117c6588147043a4e3251fd0f91e7628ee03e8c0b147307bca0f45ed981232942f6941f03fa341a51bc07d249528ce36082ab0b0a166465a84bd21ba39e2518c07d146643e45184a338fe63d8c79d4a319996302c209916893ff01f49258f3a8bdb1fcc604450585025122175c07d181e0fdc5fb427598521414632827517de0bac9994275985209d42c2850518ca4ccc20d8c53018600ec04185c9a86a051a282cc290a0a31842e48bef0bda314c4fac45b083646322f6c035185217245f7850518c23eec9448c4e8b933f8c22d84190a0a31848c68c288a8b14545a245078052521a282c59f04e90bae0149487083e313a13acc2905520a7c13f8cbd05d60f0c1e585450b2a163c6308c650a1209d44ff81031832021c04d8e9109222fbc8bb8fce84eb30a4154829f05d60f0c65e85450796165463087590b1e31942848793060e2fa436082ab04ea0a042e48a01147e040c3688c1901b636ac08985050a0e20cc851934518d2314c2ff85ed147517266148cbd05d615142ca8c6105520a7c1e583c30eb21e4c18385c910be21ac8b186d714de1f2c53545c998520aa414f82eb078632f42a283cb0b2a31843ac858f0f260c1c40e8fa9260e172443886d714e23eac53546d78da24ca22e4c7931016218c8b187590dae0c1c2e446d794e21ed453745c98e221b44176829305111516154829f07961e4c1e18307070230a4140827f147228cc2a28a5f0e221b44504833f0b9218cc39c887110d6218c40e8fa90dae042406c82ef06c6052236bca0904fe28cc1408a390f26040c60c808723064c1c53087b522c629722e4c28114b6077c31686968a8b0d0c50442eb985232f4140827f0a8a312c51885c918c2165451c8a3314120d6436b8a5f069627d451b88591052207431e82ea946f1af435782810f261d8c32181de93eb30a42e48c610b2a32f45048545189628c436b8a5f069609fc0cd801713e91b5e13f8a33050228e41ac8a090d5e0a7c51b86d710b128de3888829103a0bbc31ec0d9021117266148cbd0a8a28c4625828104fe14742e48a39146618f438886d1146e418c42c4a378d5e0a7c36bc7930f463e6c52e463d94be1d643b0869d14b5172628e8c4b17d209d4140827f0b32163c0a0814318de31943ac8509069e0d3408181e318323e8404384370a0a141c06d8099012e216424886d7105a20ac8bb88371032213c633849d0b923c6c31e4a3198960a0413f8a371462290c2cc85950b1e31bc630875914921c44368873b10e221ac4318fa922c64c1c5238a4b0f6229122a2cc29197a0a0413f8ce91f8228dc5188a43112a0c3c18885990b2a163c5248c6f18c231943aa85450a6a319c95291b918d13f066148307197a0a047e085950b1e31846328509168a041a7f1ce7b18a53f06140827f14720c245194ce9850209fc50089ff0612280a4faccbd18520a7c1568bef01ae030c4fa4cbd997a318461480830052) (q (ReplayFast.packedGroup 6 0xffc719871520f9293628a90a293eb169c28a9364902f392438a8d41102e38fc8ff8e831cad205e7248eff1a811c566a083ff1c6639242138eff1c7d187e30f88171c91187e1ff8e330e2a39246e98d410186187c1ff8e3316aa395c4fa8595189239424facdd30c3e030c5aa8e5713ea10945028a4d0b3e04425aad3330b1e106c62049f59ba60ffc71989f51ca21144724881716aa395c2c791851b32143c0819093094a35041f780c300163a040a34b559c92374c4fa8e5107fe38cc5aa8d41189331a4a488e3e96ab0ffc719871593ea1c5240bcdd307fe38cc2088b551a82205c214847708b638fa5aac4111ba60ffc7199169084e38fa4facb551a8239246e980c30c3e16544fa8c41828e50d471f4b559c922d549598e5696ab39ec7838e3e94bf1da452f48178b2a1c568498e508c3f0ffc719861f1ca2424c041461f9c92374c04192e708b6117471f8e7b1cad16e60718c4087ff39247aa8d4108420ffc23891b51cb50ffe7248f551a822d547288d111ba60ffc72b80250c6610841e78c7118da31bc639911d1b32140c1f28701092a126c6248dab0b721c5440b93550c3d447622a85ad0a1e505c8ce80130122129c8b843ff804a115472484210b5a14242378fbd223a12bc71f802308b60ffa688c13b1a2144761ec913b097a113c31291a48e1f11bc3874f559a222d547288f551b32040403d811f202303448a74f55a2a6395c5aa8e51010e3d5408991809eab01ec01485ad01a201c40be817706de041406783c49a2334447288b5596aa449a688cdd31a223504a478b551c7e1c042488f551cae404422a80249a23374c6888e5716aa3d569998e489a232d5473d8e3f243639225adc58b0a4d2d5620f8e4896a7129c6404b138c4e0a5a3a0c3d708a2476c2a385bf29351cf60d48d108d3f1cf434f8740961f09fc16a82ba87430df488e436386c63d721cec7a91f1d0a4e1d082930739029e18180a6961b2c345a98b0f0ac22d6a586cb55161a156c5894b558aba157c5aa4d139e9e3d546898b9ea36700d48e9916fa87e020a8b6c019085200bc02f4f4f8ede3d3a419c01b10651b5e18886d695970b245654f2194623c828a8c13b07ed09a60f7826887fb0f441fe50f782a64faa67ec59519f909ce0fd8272984b47346124c6185be3182389c3650e2543c628b9414a1bb141c8fa41f18c5a07c2842c46f269930e60748c3899d709d4675506588ca4aea808c03526813f16229916c9cef113473b4e659cca05fa7d6c71f089d3c8e22e92e69d13047c03f81b69d0710948764e659e463a0c7328e71a56606ea732ce711d124ce47324f239d1239949278e709d1b14540998fac9ce33c1c7384e89804a4d549138e8c9d0f39ec0dd4e81822603da737c55d0375398e20d84610a063e842ae91ea9cbf33248ef910a9c43162c9704ddd8c3211943314c8f87a25012645d2050a4d3226113813318c906ee7918e63037632248498e809913322c64781bb19123a247918e630032397c2088fc51bba01f4710817f25ce1654219843508b6149c7378491265a114c74381e924013f16014915100f63f1272fc1bb1e46398c0bf90111d024abc7da921b1cbd40460dd8f232126398a72fce6f1bba01ec72f4f2399123a240dd912d055932260dd8c8900fa38826a4c41f02fd32268d98c88991b10b48344c89837639bc6448e63225206ec7378c891cc610a40178e8703d235247ed917f0b8a32326a4c1bb1cde322473184290cba071c6a4911317d135260dd81c71cde32247318e8703d218642148019005e0f6432e8c8f19163a2c94b92a908763a042a88f47081617e400a86b9016a3c8c26393d921aa4f1c6a54c8d9d164aa421d906499134d540bf41bb9a9205fc21281ba9813109c83441bb82fe06ec74391b521e106ee0bf8d49037607a4710922718563a220ddcd4902fe06ec3f98e6318123bfc7378c8f191610948da8479255e11f474484350036087403f86391bba519c2e28fb50d1e0fd48088e80837730240bf8d49191232340418e21027610946538ff9037e11f423c835b008601146808021003e0b240dd4c099a92302484290dd21e344b474450dd82fe3a1c3f9817f219b10949575085985605fa821c421224d3cae2389042981305fc6048e211a92421474490f71e5639ba842cc09244e3882604cd491812398c0bf84211dfe4d0c73781b702fe3bfc737846b045a009491f862721b6113a604c17f1a9208b42128eff1cde11ac2138c09149e41a434b506f898e499a831c3951a9506e630c81b8a09f111c328504b85d248fa821cfc30c5a089c008844f00ee436c7f7502d884641ba807c66f1e8507c60f8904e9fc707d40ef4fcfa7da065a7e0c67306fa1e2a7b1c415224d3d3e7aa8f4f1a271e746894f4f8f2a2e72689c7a317c934461bd937e9a0f092416d94109a0b12b435591e88cf319e40d794a899d313142794ccf83d618e263cc4a518f2175c2e88ccba0ea45da663c07f043a4332661c46d0d121a143bf869c997b04448254cab879e4622652c123210931ee2d0850921ba1dfc25c92eb280131a694480091909319e099857e980b07a486a843718093196014938a98c31f2c7cd4acb827a2eb2562cb09160a1e6c57b4aab95562b2c562830b158d2b2e18a830f159502be05680af00e5310e31185c28aa313842a84c4187ae) (ReplayFast.packedGroup 6 0xabc1e1816302da4982024c2d715c21a9c5628aff031a28647a8804d0092015c0c48a59167e18344738014967f237c00a4a5991ae005250cc6a715fe06343508a1914b249840298b3e975f110c9724b3f82da020a59eca070d92284259dc02900e12ce611789f8966f1b243678b0a95ff058c0834a9f859e48d254ec18303b1299654e8a6494332864308911694332bfc3098a9e8d4f1a9c1b8818d10024c9450c8441089a03e40b18b2b079245e40884b358b16161c6e54aef8a1e151a56fcde70b1e3a7a43ac875260d29665778ade94332cd440081e090b7216c59b4a17887610fc2bf4a15942e296450c855b142929662ae855f14b11a9e16b86a6966b0b5c1b786a79b861a9c1484b3382b22cc61b88138958b0b5c562421184224b740f04b25960e1e545844b038f422c1a572c44128c129862b0928494af2ba43ca8ae4942f298452b8561142d2bee57d905f1cc92bee398872f1d55063616b818d15c31b7c1484aa187ae177a0c6c801031a093c12d81d894df29bca3886070c262cea528cb05243a2a8a0c6c80114a2063412e81d8953b2a74303861315412a7654e860915c1298e1eb8a218c8a177a136c6f906e6370a0c6ca51144209b40c6818f14c52bd61ec85fa94a32944510825115e24f7c50f4af186de1bec0d78dc294df51c45ee860b167d29965728aa50c162c0a528c18d1f5e1ba45324a21831209841318a63031b20040c6824904aa076242dc85b15f62ed250ec05301ad0c4e57a89e0831b063416b807d01ad0636400818d088245220c6c16302da0f040ac83a902e21714400932505ae42a40c6825d04a24b441488f8d0d4e1aa46e181b3211a288450e84d7085e17d43c5857d14a2183c1898d4b02fe06ec598858d0f2a2cca189ca9b154e0c4c54b4a5194de15f45478ab7159e0c4c0dd4a218c2218345104a1d94a2183c50e4aef953a183c5724407966a2c920c6c16302b205b41d485c510020b5c57886fb1b8606bc0d8826d031a101c2218445002a03e4562c2910d5a024a203c16d0b8a2bc41d486fb1b8606bc13681fd031a06c40ac920b264a42a40b183c102e20b5c59c82911f1a427c35686a90d561e2c2fb932b080e024c8fb8b3d151e2b1475a8ef915de3bca59ecd4b1cca05fc0dd85cb0b1a417c5e94b398bea441c2174b35966a180c308860d16792cd659a86070c162ce259acb350c262f6259bcbaf17ae181c5ed4afb8c1a2f7257ac60f12352bc659b8f0917b52a56019936c90030b5c1b68d31078607bc4004a8f951e2a54578856115f52a562af855d15e92a3e5488a8f0ab62a5210cc033043201c2698c15902da0b5c1b682910d4e370c69881d51b89386e5098a090a46281a6e2c03300e134c61b682d705221a9c6e186e91a62003c9a781a902da05640384d9583d23ae2698c15902c60b5c14886a70d52475c13f80f7089a40d40ed4aef8e6a125c5774c4d83ca07ac7294c4b89ae3d1c262480185ae0a4406b86e921191d060d5801488ef207c400406180c2312c0dd845b1b8a1d047288e1b036e044c08f8476989701843a0845b1b8a4a2c739406188b637143a08c4b01a201842158e5b02fd312e0bf81c7039e116c6e28741189a312c7db81b71cb51c3e01780d1216511de8418d9488b711dc70d8d311c3205fc20984771c3639446988e1908b6387c09d8741189a312c9218e65266600a40dd870f28a2041a698c45b1c3e424c69884771c3652440bf447788b6387c3a0817f08ee38648498c691a6206ec2c785c98186172223bce2308ee34c2711c17f0842395a23bc45b1c3e05fc73d81bb0b1e3a1c20f847688b705fc22d8e19083e388c6988e812319388e22d8fbb1c31116e2ca851d02761d046268c4b022228ec7118e631a62437400c8e331c36104422d84769cc71d0477f84251c36109c50247418e82387c0bf8e711cc605fc73d8e5a9cc71d0470f8d3102fe398c70c8e7326723a0c0dd4e7382fe34c477f8e1a9cc705fc69880830e82387c72884211c3643b40dd9425236a388a63cc72d237d1d063a0909318f11d06698817f0e8238647438f9898f305fc63c8e5b9e0e386a63cce1902fe01ec6e2841f1cb51d06849845102fe31346258d31010631e4284846f0b463ef48ed8e6318321d046348e729cc7168c284846f02023294048900b1ced1d062528741248931e66268c4b03763fdc2c68d4b215a12946ca85031cc63e8470d8113084e2fa464192450bc2080c8078c791cca27cc7aa4ff7884a47240dd4f55844e388a743c45f08b611747118e1b03760f6433580249d03116c22e8e871c35396e72d817e9caf05fc72b8fb51c3d395e0bf8e571c36396e1ec924326664d5473281bb0cd6388a72bc03b1ca305fc77f8d309c93189c0fb923f0caa195c2ec85d321221c7481f86c30a2e113a71fc43701b938ce23880291992016c02e8c33015e4bda6e9c05705c209340e94d998e3e1e226a0cafd250d344600d90b503de50ac220862f219246b43618c738dd6066a638c7550a9531be220919a98db189c0ee47258e4a0a5a624c6bf0d72146a620c0ad0ade04e259bcc41166e180459d4c418c1e18245eb4b5587ae3f7c8b848179fbe467a310c62108da439238ac5951ff91c4e08f8ff68c3f207438943ff87fe38cc38a8e8f0c3d1d0625284510a1211bc640915f0dc21d0238ac8171ca2))) (q (ReplayFast.packedGroup 6 0x361c62c8e7b2126303c6c74c1f9e0e362462c91291b0e107c23c845d183d31665f78d851a2a314e041856a989f14840dc4c1f9cf6363a607d2b31b192fbe5f7807d1a292fbe6c58425244e46d46c94beda3f201ca5eed2271c291a9e291813f0f2e1a9a297c53b0a5d2d56363931090231b2453088110ddd2d3616f8f9a808f011c04140b786f602da59ec37b27a92ce6368831705112cde2898578964b14e42d94b03814a031a576c33b26052b961a28acf82d20442562c56106d6298498a883f10f9061636f93008157058493d8185015502ee05d9236958709549394abd866e42da55dcd991f1e195a55cc45f25312ade32e87930ee23e3c5df8bdf0c0e182c5f1870916812a967f38478953f17141f34a1989223eca509c11f208d28462f089f2940b13f42c38528874f0e9c27e8ce4876f0edc359c21517e10ede62c83b71e0e314a1dbcc5904ea0edc5f790af189e006c51843b798b209d431983b68bdb1acc0f18a5d0bda3c7434b45ed8bda1acc0f186c10d5e0a0413f8a050bbe28440ca4a058d66078c1408a128d67281435990f919d5283623785a302564052359ca05141a097c12391d30d66286465d46b3940a283412f824723a601f43598bed236928363198a0500fa1acc78e8693153e283492591b4941b283464c4a9f9e3a2a9454f8f1d0d6e281403e86b3156e2ae46158bf6957310645a64ab78d662aa620891b4953f1adc54f4aa59e3a1adc50c8cbb153f109c5f44a19940a01f45ff90050d65284e00d9453142309340ec4a0d8d662814348940b19d51ace78e8a0d0d66303a506cf1d19e203a45028eff21723342359cf1d19e209d43198a05045a1aca505d23f0049281e1c7823c940b3c745a28696940322ac469c79d114d1ace03e83b68b7f181c4e94519855a141c64c43b7855a141c62743a785020a0c27d84ff24f2307a16bc57506fe02e43c686bb098908be2eb8b548097164c2cb8de480930b5c1d3804902da035a024c04b0312012411783b706760c9419e83070b7e146450c8a128b7f012c0c48049076e0cec2718a051422184c4fc43a781a208bc1db804b00920cec192833d141600a41d381890f261ba4183801308922a9c55288d911ce23a446988cd166e2a7c2918a1c874f01240258189045e0edc374833906760c941d386fb0b7e138c53245bf8d661bf4277842d23e2177a1d3c04b032200a41d380148a33386c50389f914262cf45088a0126524c3c54f43a780920cec02583b714160e9c28c842b00a6370c66492cb031227e4508860914191466024832506760ce402583b7045e00a40c881890dd209fc28c85bf03bd1466570809100ba1b0c28c80f900d2076254bcdcf166a3732505ca0b05ae2a5a4fec9fd167227ea505c2d714160122553c3db07ae10f42a684ac954b23749ac4a0b864a0ce45054a9b95ee2c0c5824a9983221ba413f935925ba2f7452b4a9780fa340c1e54a578e4e40fa117c04b031208ba505cba303b11dd657292fc845f0edc024833b05ae05c4505822f15e22b12117c049067608bc54c877509d22af23bac04906760edc3098ac2845f2a5c50583b700920cec192833d05ae08bc4fc8a110c2613a4502422f82e20c1c2748ab907960d5c1b98abb154e08bc5528a9b1552295c3ba865d0d352a9e1ff8a5716162b3c5528f5f0342208c402820894af295c55387951551295e55b861314ad2aee5828aa3164a08bc1ff4ab989d2099c5564ab78c262b9a556cb051546184c5714a979416137c1db804906720cec192833d060e0b5c4fd8a9704ce2ad254bc171152e2ab455c8ab707960dcc55d87950c3e217c5764ba386de093c1e54af186de09441e54aed859e13a437786c90d8e184c5d14a0b8f761f3c02483a70f260edc19d8325067a0c1c16b827f159a2c145838b090d8e187c42f8aed15821dd432f8b011e2a282c5514aed80920cec3e783b7160a012c578921d03122a8a562caf114a10d861b082ec94170b3c37743b785ae2b14024804b09ca13ac26c83b71ca21ba4630833b067a0c9418388550f262bb457b8b09160e2b34579870d1e36156c5054e5186e61ed41e543b7876e2152562cac5009102763908f328097012c24880bf050a02725ebc01717ad38ce21083e49b8b1f3c34e4aff892e2aca50ed30f2651282e1b28afe809f0ab4041404b809e012416b816d24f6035c02582fe809f012419d8a1d009e2814505860d1421340e1b8836f16752f6681a81d8943b012416b8a1d01ae2b161dc8854943b013c0248017143a014417f4a1d8dee012419c827f158a21541d393d8809f13b416b804f04db05b450e404f89ae13a45ec804906760cf470d804f04da37140ac83a50afa28546818dc29b8b012419d82d701ae015c930404f809e012419d815924c206a46e24e2388ce10ba70fc03b01ad013e027804905ae035c02b82fe809f0b5c02780d69a6300947174bdd889200525ecc04917b20cf419d84df15ca0ce45edc32503bd2f66024833b067a0c945ec854d08823f8a5ecc44d1fc52f5e0e38196976b0c9491f4affa4621dda023c04700f12b8660c8093091213ba562c01725a2017254ec2512201286650487a11421200621e844b0cb1013622983f480932004024804d03522a723a0c44b0e811a9e386855f06d648aa0c6c55f06d64c52026c2d715c21a8416b818d0092) (q (ReplayFast.packedGroup 6 0xdbc127816d207921ce0fa92c68ed71c743b548418db6177a41fc94d0f46252a41ec6c7238a1bbc14d8f84805700ac9f447058a2a11bc633467586e20dbc03b43778d8e1e84377436786de09241e542c186763e0214ec7c1169905660ac8c61177d0a1e90f828882b31b7c5bb8159150a1b7404a8ba482b31c0c36f8b770dba2e9436c8bc109d613645d58ba702b22c5c99388411ef20a1c5c482bf06ba0c5c86e814107350a1e36e8ba50dbe2ddc0ac8b170db22f0438184eb175613645d3911d15d24c9c41e881f101220fc2ae857d0dea09dc36d8bb3222e058c5b58367050e4c8c14e8b5103422b0c5964287850e43340dd41598e061c1436d8bb30dbe2ddc36e8ba50db22f041bb887317120dc40ac83cb0cea0b045294675a6462d4433a8ae890e71b745d283770db22f0436f8b770daf0afc59c4377815a13645d3847f0db22f042758bab0a461c1436d8bb30d8a1abc37b8807101e1f7c40e883910e612745748377227e2dac7ab8b3d1772181459643778e061b7c5bb86d917820dc41bb8b8916fa437436b513f8e061b6c5d986df16ee1b645e0913f17120c5c86e85cb0d3d44fe9328307219b0ca4866511d814202a454284d9174d445e42a8b770dee0dbc16f8b4d0d5e1aac36e86db174a445c596824903520f2c8ca80951509445e5d98605177e47a45dc50dd85ca13ac7b48bab0f4a2f0255ec0e706ee2af2866cf5f16f942de0b1903ca1670b6c12a83c28c7b04ec31e509f86b60e62846c2d306720f0a529cb2d04c2294a82fd2f90ca5416636d8c60a01710b47ed46698dba2d3225bc6f5053a20fc25b464ba2b601e22bbc8ad11a215d604a88d88ae7099c3dc85730cd21a643398bbc8ae719a4193905902ba0dcc13387b907960b7c794866906820cfca01878b238615dc2b985750d522a9c27945778e3e1c8413387b9280615dc325469983f21a62800c2670f723ffc3344f2982da3ca27ffc2010d393fde43191628cd3099c1b987b91f4649540ae866920b21a6a325c44f0c961a627ddc2670f721a72334c7231ede3c4c3c58fed0a2a004c334864b0d393d5e37d81af05753d5634181af0d0d3d1e22985db0ca93cce22983ee9e13081c2fd4d018e5a164c6804f058b2e5172599c0ad16653bce1138bbc9d73061c0ed4e8ba44e3a1e89680248c5718b47f794730c552cf60d48b3c9d0308043294e7784025222739c50d23ca153a680cd0108f539c661492bc9cc72f445e987a31721396e252917c9caf16bc98445f1885617c49664e1b8f221f5270ac66d0fa9018e22e80629bcf124454f475fa45e1d7c24f874c9b8707d48004d938c4e07e497e44098dfa1bec20444a3a0ea128c07191da9b231e8429186d68eeb1d843ba46219fbe18826c7c2d305b606626c6c44b06da0dbc0f04d8b9a2a195a6c4c32f03bd361e68a8201100136160ea87269a431d0c3a7903e9a2b1d2c3ae903e8a4b13f439685249973087c7ab4c4b8c4e4dcc14a4b85a3ca3ffa5b9c2af0542074a412c0b118951fde3fb882496972d2c5b983151709311e1ad91c4988b01fca0b811f001e01c2618c509263530be11391b2985b424432b4a7b80f643723a0c7b50f1519d619f83c686632b2404a8a7a85ab3d0c5f441ab83c607a40f282d5188e39946228c290cea06ac00b8bd7258e066c147903f06622fbc9b982f7274e18bc05b86c301221a8a198c0d9002e066c1988deb1c023c1c6fb8e8b005e0694214843b1832102a198c087050a026c24884971c121d047f182e9065e0cc46d5854b0a06498a3a0c62d1c2a4d5470041ab85aa07a40f28e650cea078c696822d10ae37dc3a0862d03551d060ed80251bd6006c9f892e305fd06ae6968c29188a311c223844d0c5e06ac0058009003637ac21191271c121d04361874d051e06547828f47081e129c26a86ec8e8344fc38041ab8c5e111c61493f105fe066c0e98f05051e1d040d586c3091a103a33ac1e905aa380433a8deb05aa30b435f86ad07be177a616c1e905aa07947328c29188a311c11690c9004a37aa614c63105f23f8a33ac01b07ae30a46168015006a19d2616ce09001e3c1c6fb92b32512383a614c01b1e0e32146fb46759e0e37da16ac1e503c60b542ed8674981f161c23d46758cea48f40bf8a5d187a48fc17c92bd0c4e076c2e2912d1e86303c9b38df0981f11ac01a84bb081d19d652e86271bca3754618923f0bb2174c9b982f905d22fbc95e903f0cea303c04280e12176140c6f390a71bd1303e313937317de48fc17485011bd211bc22790cd1a46005c65c46759862144483a8de92566379a2dac48b25790b560f181e50cea0b54960829517de48fc17485b5217637f22dac5b52176379a2dac5b524a10b5652e8627045a376c61681db247e0dd460786591002114c0bf8dd5185e065c0cd82d525c630a4a1b4c0f8c4e376c616822d2122303c6ea817f185e065c0cd82d519a31b941484c2f802e410c6904c0f8c4e076c91f837514ba0f5c00d8c2f03360b540d48c2903a519d622a862714ba1964a2c86550e921d6c616903f03b642442878f350cea1d54116869a97df303c5f78d8519a207a46c84cd1981e078c14a8d87225a364c9aa8d8a852b189c229923f0bb6006c14a4c59986604e2607cc0f1b15307e5a78187165100e601c85f51e8d303e6078f071b11303e60f8d912486) (ReplayFast.packedGroup 6 0xc24491474b827e04f44c0471b8896077a20dc74b0836297403f8e8b0e3529763a5841b07b201ec74593c3236a0fe476c474b88360f5c1ec8ea71d3a01ec77f8d5888370f5c52e8ea708364d0c3a583ff001a00448844a5d8e960ffc00680112212297259bc44b087a07fc6c5441b87ae0f6459b93c31d3a106c6ac4b37801a00448774aad87ae0f643c3d22526851d2e1eb83d90e961e1c7538cb51d3a32dc20c838726851e1e52e8787114929761eb83d927864d0a3c3c22d0d3a17b43a5878710ba07dc446485d99f608b41ed8a510f8f39c46c3478787b2107c90d8cd9070d1d2e116869b11491c6e34d83d907ba17dc76294291dd91ab679d8ed68d47304c6c38d808c9b1b842ef46438bce2382315c46f20a108be229822e8b6b0a947d3456d88a2129492f45678d5a51fa297c2170c5511b600980f7066603f21ced2f90cb50a0e3bd85a70a2604b459b84bf09aa4f64906409d8506024495e404b8c9a176c00b804b073a02743ab864f0c8a10bc52e91cd1c9106460888a0e813b14bc2ed8729013a11b40c88ea716963aba0c8c09d0bb614bc39485671d423a7c2c481908acf02742ed804b082214bc23a94271d5111d622e847488db012c0c5c4112609027602580170012176c3278a5d0b6a10bc23393f6809714bc0c5800d0012174c321864d0c8a012c04e846d0ada0a7c1558f6914de432c7b9844f0ace102a2b6c56d0e9619140c5804b013a2dac00592bd0b6a29bc26e915e8adb19140c5852f009602742368b6b002e003400585d30bb6193437087670d7a479438e84670ada1a8c912810f15c511b63ab85a90f7e0444556409d8e36027402585850a5e005c2ed87290f0e0644211846d1acd1c6e04e804b0b0a14bc2ed8729260a064674f93471d4105be7aa8f730d050276025852f013a064400b85db0c8a1ca42e2885d167a1094527871b1c6605ba38dc6450c9e062c02585c50bb6005c42e8b3d084a293c31982750f8e1efc537871b04d616c4041471b8ba6212c0d7871b1ee505be2d9817302de2d2c5ba8bbf170e2a0c5bb879d17752dde26e809517412d2e5028eb4967b1ca45a5485d8a5e005c2ed85c5174e012c2c2852f0bb6109442e91c91d5121762e28e3288db125c998404b8096005c2ed863304ea21742368b770e52171459e8b4ba18e2e9259ec633009609d442e871b08da2ddc00b85db0c8a2d2c2128b3d0b0e2ea25b5c6fb16d51c6e321864d0c8a42ac90c871a88db027432186450b6a11b242ec04b16ee00242ed87290b8a2e2461590c71dfe3a6c502885d1d652e265bb804b002e00242ed87291712489420f885d174b28146a94b8980962ddc00b85db0b8a46d48638d5696ef012c29780170012176c32285c516ee2e2442e8ba5174f48ec6a84ba5884a44bc23c4b89a41e305c96592e91aba4f4c6ba4b778c66012c13a809d0ba6190c3228b770df61c6c2fd81af21792dde23886828097012c29780170bb6171474f8d67156f108c1f2471b8c8619345bb90ab0e364af2236c46d0d05012e297800d0bb6190c32686e1009612b4243844f156e2d2c2378ea0969717148634ab7809613f424887290a552aae93392248f0f308c750404b8b8a431c2978017031600242ed86e10c8a326464e87870096489442e8ea1156e4af43a18aaa956f002400584bb091e11142054aab89fa1ca481d8ea68f0f1e1c14e84f9155a058c08847878eae0d0c5a68aac8097176c00b8d4f193a326400686430c9a012c0bf87570e964af43c384f125a613ba025c5db002e353c64e8c990a5e0644006800b0ba6190c326864f0dc219141838b4b156e4af43a1871d1d4e2aac0258589021e3a8409186a2956f0c1c64e8c990f0e123c2228e488f0f12bc24584bb089e3a4c22c91ea8b6b1bec00685d30c861934865844f23ca144495e45318a264af2297c787001a190c326864f156e113c2978a5d0a62174c37085b520ea2df637b84ee956f19143c387490316174c327847108d64b2c52e8ab71cfa2dae37b8a6e956f11c423592cb0bb619143c38017244a11bc22287490eaa062c0058a6f0dee4af424784d11752005c3709305167a2adc6ac8e9d1dfe3a9a59ecea11aa63bfc74b4ab7956e16347524a519a9607941ff4787802e00342e985db0c86193432786e114ba0e742279075239a10ba33ed3791d35145e5b08b630f362d5a1cec46b085d02763278a5d073a005c0c5800d0ba6176c321864d0c9e1b84322809d0a2e19f422287871ede47c23c3c6f90eae392233ed0ab085d145e38b86f9001619f47c791ab0f2244643ab87550d462cf40878a50813b1be404e8e23089d0e763278a5d0c9a145c38b86f90316174c32186e10c8a0e7495e45178e2e174c321864d0c9e1b8428b87870efe29745b545178c8619340c585d30dc2191428b8a6f0cfb1ea47b482a11eb1145e37c800d0d6e432c04e844e873b1c5c28b839d1f1e1e4459e8a6e8a2f00345bb8b7d0eae1d543d48a6f0cfa113c28b810f15592df638b8b6b055e0a842fd8f6914dd2dde00484690816122c89d4b6ba382003437c878b013a46ea2dac6fd0e3616d2310c62108a60fc25a8d11303312cf615787810bf12ce610a8c44965b0b8459e4b178e2e1b643d487648537156c7d48f5b262a0a6c9164ae985b6098c7d54ac3867a1f14169825128212a167b8909e94a7)))) (q (q (ReplayFast.packedGroup 6 0x196c85e4bb38a46237232dccd90c8e4e3c32d86450be603ec3398bb305a62ed4a084bb3975618244f38bb313d1336666c92f90c8a178407d844b088637bc3448e71115622a43ca88a69ce303ec1eb83d91b62362c9128607039e279c4f487990f2e262c4e4817306cd37be33990bc9b630f5c1ec8055085d362e4ce899f0f2a268266cc5f30d3532ce1eb83d9192a179c6594a9d907e24f2446c3d707b238c42f38e268be733646d88def19b2362c322864707b20f742f985f7111a03ec32d8a9d1ce22eaa719ce33126939c66228e230c1238ca5d5cbab123d38ce4f3831913152e9e5d388889c470f5c1ec8e5d0bce399a6f7ccd91b16191432383d907ba17cc2fb8def2201385e21784e900b1196e006865a9bdf03ec006824d04a2196c5d44d8b99b20f641ee85f30bee223407d844b1b16273c6f788012122076c0ef91fb049a09444ef8919130a1e7c3ce86111386276c27389989bdf097412c8649130a24645d489dd0c221e944cc84e7138536c612691009b17112c21e8d8b03e619626c5ccd901f6112c32481db04a6093412891cf1b16245c4c189d70c12182c3cf89d3132e139c4e04d8b87ae003400883d90c0618043028911123a360e2178d7789da01626a5c6011339336611683b7087a17cc66b888d0886392266bc3d907ba17dc1eb8c95285232ca1cec00d073932de97c8192996b27844ec868d8c12246a2f9c5f30d1a215463382e303fa4e3a633c44b087a3da47cd86db0ca1318614f86af1f3517ce221868d289a223411683b70886112c3469217087a0f741ec89d91f3e17ec1898f5513a217cc225843d07ba110c83587171f0d223607d844b07ae110c4468c6119661a3490b4c6187ae0f6464a86f90dee1bec2f389db13be1e744c283b507ed2ea65d489dc988b24d449786091211308e53b805897db24445e0c99d177318244cc488d83fe112c21e888d0bda345432c83db1ce12ece3cc898a9757243c3d1891c9753276c3d1898496ef2774305891e95bb10bc9128a4992f626743d1899e911b08b41db8b3690bb27944f0879d13111f1e4f189e10f462622351c6a3138d1ab6454816913951a8e4f187a113c1106e4f2879913c50fe601e8d5681f70f5c5d483d90f8e4f0c524888d07f203ec34e43f988361ab41fc921b1c0903ee3e385ed10ba1ab407d930510021a8c68a8eff19f52926524888d911a0f643e393c31335292644683d90f8e4f0c42e86ad07ba292434685f71332179c7768eff1b0529267758eff1b0122361eb83d90f8e10ba42ecbab0f8e0f649e18f3a8d5b1f1c1eb83d91d3a4f0c35683d90f8e0f5c74e93c3083637ec66c8cd7089610f41ee8443149241ac7668fb51d891f1e20d83d910ba37ec03e83f919b2335c1ed888d0f8e3b5a446c41b07b2217403e80fb07fe0f5c74e863303d2013c4464a4987b20f5c74e80fb089610f432c85c524763b121fcca5107f1217642e84192436217607d841b07ae38147538cfb19ee01f41ff885d111a013c1fc8d15100217149b343f987fe03ec20d83f91a95217667b81e910ba3baa1fcc3c9149103ee5bb8449087a004c56e8bb3092203ec5d98bb917560fe420984971dc10fe65d58bb907f245ea56ecadd17722eac1fc8dba97672eac3808b7707b22f049e14add95ba2eac5bb8bc11756124438083d927852b765d98bab16ee106c5f68c23188a319c0418add18c1319e224843d0022110c03988851132044c1a583450a8e22442c293b6988b2ee45d58b77089210f4622834b0a8e16148ee8c6197662ddc21e83dd002633ec67b9185292a3b9a622c449087a153c3b082ac98472ee45d583f91dc12fb620d851d0212125c46c4bb997560f645dc8ecd092e2ecc1ec8bb91d9a2ddc8b58ed317da36c427f85270b2a3b12609d43122c204fc8f94bed826611b25dccbb916ee0f741ed83d919ae33643a68bb30896112421e844317da15342cf8ed3230a36c417d8e7c97db2ecc5dc849116ee0f645d581031b6245840618d65178301f40fc802497732ddc1ee83db07b2335c66c874d176610f40098e691b624614a4a8ed288db11242364bb388360f646fd8bab1766457470b4bb383f22dda5d5c3d717530f6474e8f071d4d2e9e30488a6974b0034008844300d22fb2479c44908864eea3a5c74b11f6050c4794ba19f3e1a125c4cf9f121d2dde20d8b7707ae0f645c48dfb07f237ba5c4cb770836352c0f18add07fe0f241c688d51712352c1c6841b0022110c1ec83f925be08f48308ed29713106c5bb8d4b15ba0f241ff838d112a020c0f183d7001a004422183d91d3a486c94e823d082206d4101805f00f202fc8ab4add88960f5c22183d900fa2e2456e8e9d1ab2454473a8ebb0bc23cf256ec3d927860f9479d8adc97130044221824704be01d256ec5c5089610f41ec8b890b2a47bc56e91231dad2e2620d80e91742523c6098b889743112c1ee844307b2336476b912b1d992e2622583dd088636048958d7696ef0f5c75383d91d8a105420d81e31a9638145bb83c907fe0e34810841b1c0a0f5c7538b7707fe0e343808491004a112421e8011088601e40898149131216143248547131a148c7704b7787ae3a9c1ec8ec50836381403e8d6f278645a25bac33703bd2dae6c481929697254c1888968967b461c4be4a5d8c0a2662187ca5d124e0c3c4a94a5d8616) (q (ReplayFast.packedGroup 6 0x445a58bc00d073a21540cd4aa18aea16dc22587690db21d8c38e834b03bd1eb61ee8aa08aeb17cc2db80fb11aa2c5c3d688e70aea1e943cf88e911d61b6438b87628aeb15d446887ad11ce061437b827f0dbe30a481f457591ba1eb44738b1707ae0f6c59f88ad1e2e23a436c84ad0ae93c5e14287ad11ce2c5c2f988d50b6e03ec1ee83d707b61ca43cc8afb11d60d3c7b086dd0ae92cfe3d684eb11cd1eb658b85f311aa16dc07d800d0022004c3d187a70f3a23a446e88eb11ca1eb438b8f930dc61b9459f88d911a2025445684e90c1a235a58bc5f311aa03ec008844322b62c5c47387a70f3a237447588e5239e3c5c03c4b178be623548ad85b701f60f741ed86f722be23743cf88e511d617b43a68b16a2bf17cc46a915b0dee0f741eb83db0a6e13ac46c88ad0b5a302c3a68185012a23428adc0fb089210f42a688e90a9e1e8c26e88e6a2af27844f2879513c545463cd89e0a29f112436e8aa686df112c221836f28a94526006801100ba05b402f513f8896076a884c8e911ce1e8446e4e198ade3dba2f9c5f31c3240e612e844b04a2076a7c3c3dd07b23e1a70cc5b70d3a17ca683cba7114117ce45283dd07b2442470c825b1e9617ec2db913f13b2112c8a48d070be640e28a4cebb0d1a274436d8b4ca27f096c34e4e198b6e386489dc2670d393866225926b221216dc1eb89331b2a38bc0f58e18a213112ca079108a257247c4cf861113a9448e49989d10c6a278a189c31313a144761ee83d7001a177c1478192a22f16dc34e4ba381f6112c0ed81df174619cc19582df21dd4426884826711c944262db869d11c91e1e8838786a1df43bc88489cd0f2a272a884c79b0f4227aa877c9e713d21e5c4e44f0b87ba0f643378f0aa1bb43744f5879f139543763d28799139943363d287a713cd3dee7bd89e70f4e272a865c44b087a080432b50ab89b626aa84fcf6103bd41ae4f4879913cd3d661bf8f58a0c303ec7bd87a30f32470c4f44dd5a0c238641ca8dd4a0c30e3c1c88dc6a0a30f1481dc32b0682077a7d3c91b05b626227bdc7a30f4a272266bc8c50f4622d23efc07502ba01e232dc727257a361a2f9c36d03c116de2db865b0fbe335c32486450be62b0a769c9991f3e2442561c3dd001a0f644ed8f9f032d17ce32d8cd70c8a19242f685b70be6112c21e83dd001a110c769860f15861be438b906b1a2a3dec0cd4f878cda17da561c6450c9217b407d8f3d0f3a2e247c38ac3175e1a6a561c00d1586066a7c3c3dd07b21bec2fd8d151e970a8c7a54f3d87ba0f644ef8f9f12412e261ee83d917122612769c6450bda03ec1ee83d9139e1bec2fb85fb0cda345415182af13ae0f143ce898299af1f7c32d85b70be603ec1ee83d707b2335c0da8ed30bee17ec3368f3d1f0a362c2178f870c1e27543ca89d69f0f0abc15180fb001a00444f389e90f321e5c4c589c9079605cc8834f858c22184c4e94f3d88960f641ee85f30b6e196c3ef8cd71da617dc337864703b53b4e0da80fb07ae003400883d913b62ea44ee86130f2a1e844cc89df13860dcc274842f09b6230402c89a902e60f2c04a82d312bd335e3ef865b0b6e17cc07d8cd713b62ea44ee89190f2a1e8416d89df13863eac0b988a099af0f741ec8cd70bed33661ee83d9139e3e7c48b4cd787ba0f647cf866d123a247c3ca89208fbf0f7400683d910aa1f7c7cf8f750331319e4d784ed1003025446347df8cb600343ef86490c8a3d240cb47df90aa16dc4af80fb13ba20044ef87970fbd20062db89dd0cb6112c21e8801130a416432c90011141200642a895f01f61e943efc9c309d6137446080951351196e07d8cd70b6e17cc1ee83d913b23e7c2fd82ab05460abc63383130cb626241e583c51a2a1a8c0b988a48b6f16dc3ef8cd9100216dc66b87df19b21a3431983d713a23cf42e78ed29e7b112c21e81870cad335e2258443242e335a769c43d08863454724468d8d1a278266ccc6705be26223efc5b701f6336442a87df271e3aec4e8891b0c9e182c4f1899b0f4a139c4e34ebb8c0a246a66cc5b70cb6200630089e08cb7196c4f047df85c6319a32dc3810c6603ec1eb83db0dfe1e743e389d113ca1be438b92bd0b9f09d464c45b781f600342f6865b19b216dc400819b1e921b943ef884d0b9e18043ce89d71d5f1be438b903e8b9f196c66c85b710023d242e7484d931618044c147df8cb616dc66c8801001a066c2f085f3067a20ec34d45b799b2196c2f085f301f6192410085b70c0227543d1869b1076260a2dbccd90cb616dc2e7c5bf1b62229a2dbcebb19b2060c10086490cb603ec1eb83d90b6e27544ae87a5062e270472e817f09ce10644cb45b799b21c243628ebb0306192432d863301f6003400880130c0616dc2e7884d0fbe3abc6d884e711521e9497d4eaf9d5e1b5c4aa4ebb8bc2336410085f30d3620ec0c1865b1316260c3018eba9077341c41d8bae9d7717cc22584430e121b7475d8f8b1a0e1a2275dc95312f625f404a84ed11693abe4ea8603133d352e30088a68b7f352c2df89969a97180c6a54e759322180c4d34e719ce2269a66cc65b19b21814304860b13a6265c42a84e112ba269c2768e71812a22fa66cc9170c061804488891d09c22154486891309da336232dc5f30cb61a6a6f7c0951189336604a88ae976b1824305899c8cb7) (ReplayFast.packedGroup 6 0x275c1f089b088b703ec3d281c308b603ec2ba90dd08ef11dc4e0839d848e0e7223bc9151f0e18144e1445ba5f2215438489c112b61b744d283e1132a13b404a88bc86c3139c4cd42d78022110c03c42478c8e1b52106c3d707b24892105c92d07c224aa104c94507c225020d3c8fd07c223da0adc3dd07b23b4a023c0fb0f460e04008844311ce1f1c12c815b008e25dc3918fc100f102a622592c2808f056c07d83810f46112c1748711061a083466b8047058e0afc5d589630306077a023c0fb04163dec13c82e90702096416b890306ba1f1c02393190ad226ec05481a7126a091c17688210ff215bc1ca869908b5069e2259214808f082c7bd816512060d741c087c707ba110c1ec8a9d114e011c49a823106c2208c4028209033a069c2ff8ba884173dec0b2890306ba09641c087c708861974336867317522a740d388a7008e24d4118836108ee082a023c25f008d0836186871104f20e0407d87a31ef6096416b815b12060d743e382c9027a028410687f90ade19b43398ba9034e2a722b7c19d01f60f741ec85ff1752069c54e93190aa6046c3fb82ec85af03ec3e383dd07b21bcc37a8ba9137619b42ff8569055e1e3a106c0fb0f46056c481830d06ba20847ae415b81f609647bd83810f8e1e8c1ec837f02aa418470c856f05ae2ec432e867312ee26ec5d48bc9153a2d9c13c8711061a069c56e80fb07021f1c7bd82590ade0dfc5d88ba9034e056c05680d905de3e4c411927b100a2eac119820c95bb231416480a50ff220847af415b86fe056c6204aa186fe4cd241fc3e1138120e64e883e11355203e1eb83db0dd612b2406d0dd131e26343cb89808ff745c44c445f398c23aba2dbc449087a153426e854e8aeb278c3d289c68a7345f482d4259a0d61e8c3ce89ea839b1be438b85ed207d070e4078539154217cc2db80fb08960f741eb81cd0bbe1aa437087c704b2258c4f3906b057e1b5c7c38fc1101a2ea441f87fb03863ae45d541c3834e0f5c1ec823303862ed401d842e84b316dc1eb80fb0a7217cc0e683dd0bbe1b843e38aa10f462b747be88a8839b203c29c8aa1039a15d42f980fb07ba00341ec81991f3e09643d1915f0f4e0f741ec8f9f0a7a461c5b54259901e00340cd81990a722a840e6857501f6112c21e83d7107214f42a1834b22fa272438b918d1f8209646ea919d20b920e6006880f033214e40cd85f30b6e03ec6c487c6901f14e455081cd0aea17cc2db80fb1f061f1c41c8bab101e1e8c8358f871752210430289d290830f741eb9350901f03ec29c85f30b6e15d40e68aa11f0620e47bd87c707ae456c1a2880f115120e62db83d701f614e42f98575039a2a847c187c7195a06240c18add0f46274c31a8934901f05a412f8dd48a7316dc006853925021b561ee83d7108114e655080fb08960f741ed81b50daa45ec20d853903061b7c84f453981f61b5455081b522f64be40e6851d0aea32dc59f87a50a711b5636a8aa1039a03ec224843d07ae42fc42a8709196e1b7412c85470b5a375236ac6d50aea16dc1ee83d7001a21047e746d5962e32dc0fd85b70d3a4be455080fb0aea445c58b8cb7167e1e940e6851d0a7325844e389d10daa1b5c29c84d1101e26ac4dc883908fe127265bc00d196e066a58bc57508962c5a7c1c0fb0a7a0d243728f8322f946363d389e0a30f18044e1517da2fa27343ce89c8a2fb1e9c3cf89e8a2f73d2448d517193ca1e7c4e351178dee07341ee83db18c21d32866c09509d6230a5b5c9c10f4e274a550cb6b0aea2a8400690cd0be6260c2db83d7195a445c0cd81fb0d39445e1a48345131a18d449350cd8be62a844c185b707ae445c4c68b6b195a18d44939171131643340c1860f121d43364c183dd001a0f640cc8f9f219945c688b8aa1039a112421e800d22e2151c36e93010e1206628b8c5f3039a15d429c897d10aa13ac4a980951169445e55081cd0aea17cc29e8981131217cc4c1800d222e262c7a49280a22f17cc07d879b131e3e1c866c60113092a860e685b707ba0f5c550864d0be616dc07d83dd07ae433442087c6a19b17cc2db80fb131a0f5c656872f089210f41ee85df1ea61b6c2a3898b0b0a1e544c78f870b3e26140dd817f0c0e4722550c5b7154207ec34e8b6a954315d42f9844b0d5a2a8458bc32f1fc52a864c680fb089600340c992f913161f1c3ca898f219a3ae2356c44b154107362ba86ad089617cc0e68b171319073688b80fb0b6e1ca42f987c713161e544c78f87130a18245d581cd0d39445e1eb85b707ba210407d85b707ae2dac57d8855001a3f3c0cd8d8984b21a725b5c5f313111ab62ba83d701f616dc3568afb03ea2daa5bac3fb13b12dae1eb80fb0b6e2bec225800d16d60f5c07d85b715f6112c0068b7525f236240cd4b7581f61e8c39485f308961f1c88b906a8d5b112c3568575162f16dc3b48aa186962dd2356caa10aea17cc2db80fb07ae1f1c6568add22e21ab458b81e307ae00346ea90891f9d45c64f383dd07b2061c7cf915f93aa18045d44add81f6279c3ce89eb0be61f1c2259116839b0f5c1ec81cd15b9456e2db83dd07ae00349ca8196a22f076c866c44b1f821c8c0ef4f938022110c03980750ce6470a356d0cd0d592c5e12f88a895432a8459f8b169e2f1b742564b3f8b6e0f741eb8841001a21540cc89e304b2))) (q (ReplayFast.packedGroup 6 0x9644f28373008e266c22d833b078e112c1b3947288b7048c12c89e506e603dc02383cb0677184c7d34243824e048c07b825901f60f741ec824315d23e7c4f48d8b0c0e277a121c12704863e1c19d891d12220ea6303891886773e1c5e08f870c26182c4ed425588963f0439181df0ae63e4a121c12704b203ec4f48d8b0c2624820acc89f112e0f8444c4127824619a40938159133603dc09182df04b227947288373078e090c0fd8cb70db60b0447242439072070a0b8c83f1349056627684e1024e116c09385751355049e09180f704b2049c0b8824302b213b427088c9012a26c2121c2df1f562ba4133889704ce0f5c006801107b2360a10bc059085d05c609182df02e2096442a8966824f048c16f8411024e05c41ce85ed0dee048c07b82590386112c224856f12ce1b7432d8a5682e3048c07b8af108960dcc7d59473078d049e09180f704b22d341428411073a070c00686dd0ade2ba40cc412384b2011c4c7812313120e747c38983130a180c0238123131205c445a821712a625ec27081268247011c4c580fb04b2263c10b89530f8e1e844c0824302462922121c4e909b6049c45a421790aa011c07d8259131e1f1c4c58f87175221340c486091755048e7c384b681ef0cec42a8047067603dc4c4812302e30e744c181c309ca25f41f084ed12f5048e4a98989116a048c093c09512f9048e1ce89830dba1384384897b0c22243a07bc33b01ee05ac26e817110aa15da07bc33b04b211241ed844307b203dc15882a906e60dc41b68699074a27344bc89070afe1b7c2628967137e0c4473740f781ee0cec16f83c50246049c07b8ffe824f0cec07b812684230f5c1ed8f16824f112c0ef86f3196d048e07b833b05be0f14091844b17b632dc19d412381ee0cec16f83c5067e239207bc0f704b240e44f283a906760b7c00680110026048c3a0878f024e08447b341278892110c09386808247112c7ec824303c203de07d8259207227941da81c308920f5c006801100260f647898f6f06f2085c65281231fb2440407b825b04aa058c02c934910021cc43978d73082e3b22400ce6502fe1cb420984211ab90cee023880101f60cec3d08981100a05a444a4805808e2352400c0fb06761e843fbc7f702d605cc44247f7801a004400988dd02ce4bea379c36d05a60c941e2433b808e0cec4c544778dce196219dc8a702ce239a12cc04701f61dbc12c90ef22ae0cec3ca898b08ee03ec3ca86f30fee0f2419488e68fef03ec3ca86f307921c6c19f88e68de7099c453465b85a60db419283c688ef05ac473433b81f609643b790ef008e263432d80fb04b21dbc8ab90ef008e263423b86f306761fdc7d246f381f609643b79157008e263423b82d315e243bc40086f3089210f400884430a9e16cc267858306e20f2c133807490031bcc4d78047131a11dc07d82590ede455c2f690ef0386362c1f089d50dd21a648ea88e88ff30c9454c46f384b2011c4c680fb0ede455c37987f784ce22a2379c76f01f609648ab85ed008e263423b86eb0d3243bc169865b07951a66225844905660db452b465b82e622a223bc25913ce03ec3b783dd07b2196c7cf89dd21de11dc4d784db0c0e362a32dc477135e096407d876f21de070c006801107b2136c6c584df00be4f3223bc9650cb611dc4ee825913ce182448f465b808e263407d82590ede455c2f690ef089611241ed82db04c61a6434e83cb07920acc1b6865a8d3305c4400447784b2011c4c680fb0ede455c87783dd07b217ec45482af0546099c16bc173079509663b7825905ae106e13f847685af03ec16b841b09ba26ac86689608aeb0254461441b93c61e5c4e342d788360b5c27684e1118e21544d7809512c90b5e1ce841b05ae267a20dc39d0bda09643b780fb0f2e106c4e0847709d60e744ae84dd1ce1106e07d8797083613b427384e1117a21544d2809512b5106e07d879704b2106c2ba86990cd2269234cc4dd07ba0f6430889131f3e180c4d44575932a13744c8441b81f61e5c0e183e10836265223bc6f70896112436f903f0e4e0c940c2441b83860f842758855116e02544aa42598ede011c0e180fb101a13744c4897d073a139c4c183e112f5011e0e180fb0702011c3b78799101a096420d84e709ba0e744cf8361935e0f844ea4047808e0d844f380fb070211dc52485750c262eaa2bac9e701f629241ee83d91f3e12de3038ba888ef011c1b089e701f60e043e389eb1f0e2ea43048bab1b6222a21b0c04706c20e744f14361808e21544b282d7133e138463342d793aa070c20883e1135e1b74384912a808f03ec3d2804705ae0d8486e85751f821aa4384847686c30b5c02381c309ba1a641b084e71e1615bc268837d0ce63f048e1878f0d521c2c391855309d61c2437981a706ba1fdc48989a91172268c25b896c8fef0f8448b89cf117e26d44b984b7858e068c05283fb04f212da379c9111322265c45b899312d6266416381a30d9e029437a847f04f20d6493443618d32070c41c83608d3313ac1ce89ab1186025422dc85512c10b5e02380fb03860b5c22d84dd0d321bcc20d84e7073a15ba379c1c30896110c1ec91c309ce1bcc7ba839d0d091bce379899b1222265c3368a5c8de720e433686f307c2245c30589ce8de739d44d4469983864be4273856f15421aa4384456f9342) (q (ReplayFast.packedGroup 6 0x1b8c757424980ae092444c89618dc625661eb83db0a8612b2444c3dd07b632d418986fb06de1b847b2436f87ba0f6452485f68493092402b836f0e82222445248a98db2229a444c0570e2e1be40da83dd07b617b433686c311421b645d3436f9156229402b83dd07ae0dbc26bc6e114410dbe248836f09ae22740e18249036a0f5c006801107b2385c0ac483b83860e74273815889af03ec02b879b053a229a1b7c0570f8a2292131cba3167d09264448249114a015c13187c50d350926444805708960f741ec82491f3e1f1481d883a84932224524836f04920b6c02b844b0f5e4142124c44b07ba110c1ec826304922e8215bc9e50cbe276210bc2b70556348202ecdef12c5015e02b8889114a015c556800d0022016402e84e909da085c26b87d51f0e341a26bc057001a0044556805900ba135c06680d501a213b427488a9042e1e4c4528a570f72012402d8bb112c211242218579059e1bbc42f8861103a213c599897912b20a6c4b34b338892110c2bc89b3139a2b1447d837116660f0c06c830723b225c407388dc92f336444bc896f11b60db419490b692f33d6c993829b120e25e447580e716652ec602b800d00222ab402c805d09c622624e0c9d30c12273a48ac9150c0a270248bc90f123e247440082cb0c021bbc48b886110822024486892b05112eae4a68f0b13b92ea671a85e71c8d104e20b8412974b247430089169747154c2ad80b911352d9e225843d0ca2063c32b4413882634da5a5c33f169525864b088a69697112c21e8657223924ae495891e92bb27544ae831713052cfe2af88869493112c00680110886004c1ec8f551e121a0a4b0c05714911b2e4b089e113560b143658f7f24692cb61ac8c7f05d92bd61ee83db04fe529a493c927062e248a574c9bb1695230e37b86f90fa512de46184b712c12a864f089d90c022742479c3dd15e9225e0128ea280af229402b88a8911f0a9493e40b987b60f6405c84c490030f741eb86c50d8e1b342ef89d285a30b44377447785a20b244c5405b8da21b1c4b1405781ee1e4c0068011002611dc3b78aa100b6015c09d85b10faa138426a92fb1132226c2ad8800910303dc3c9898112fa2006291829b1086166a02bc05b00ae2a8423b876f01ee112421e800d0022110c00988010faa4bec57484e109aa151c44c889b0af2148c2ad8e06900311dc550889506be016c02b888101ee1e4c52b844b087a1f2426d88a711324c7c42f80951f5222448e881830312197432c869680b711dc1ee83d91f3e17b43b7844b07ae0034008844307b2228444b8aad00b620044798b2d0d12223c32f81bd15e33a6c20c8ea491e722843b783d707b6004422183d9110e23cc412889b07f6158474b841f1d7d200637b8800954303dc1ee83d91f3e1f2c5788aa0962f16fc66c89990c1a276a46bc8e711c2181c46b4af181ee1f3c3e582db08ee1c343c983dd07b23e7c2f68a5707ae00340088013085e015c01d88a1114e4bec44082d106ee217c4338fa90fba06345768887111e0dc439e889b0ab62c0c983813b11260f0c194888495db197c8f1405787ae0f6402b4ae9801a00440098ae880af015c2174aa19142225c400c607114d11de23b88ab0886004403980750bda1be45d28aac88ef295c5508443002201d403980f7100222ac3d887b70ce62a74279869708ee48fa574c89525f6050c4404add93160bb44bb4477889610f41ee83db1ec2075423b4aa181ee1ee445542ed8e220d6418682ec953b011c1ed83d9017213142d293ce808f011c07b898c84b303dc12c89ea952b112c21e83dd07ae1b6c0c386570bbd2976354878a94af295c452844b28bd295e52b88a714932ab400680111491295e45480f7114a1bfc1ee83d90d1e17dc6834a499aee01724dfc55d137d26ee18b830d12a126d61868974928b0d6418683989257243418b890e8ae7142c2b94483889a469a175c1eb09050976175825c8d330dcc34c429b8f2e0a6a47eca711b0d23de0828e56907f16846184833843e2a520c6c797031917c623485f090470804625480d82a62bb214ac1f70529201616f8e50900306a46e947c78b3e4122175c2eb10650a7636c829c807311a401c474186e6506207bc72901ed1c6e2348f268de7427483b468180ca4eaa2bac50b270115ce35d91a888b7107460d425d80363f1212ac45f25e9000e09d800284a307ac86940eb88ca03aa0dec41f0379048e07b8047131a09644f5822d076e048c4f1424387ba0f647cf421781ee22a2091c3730df20f5c00883d904ce0944131866d0366048c912842f133d048e0068011184503de09180fb024e085c35180f704ce095207bc24301f6049c10b86a321de048c07b844b079209745d1837903bd097607d8127042e095600680110026229c3d092fa8487048c07d8127042e1a8c07b825d24e6442210bc24309d2116c09180f704b2085c2ba83c904aa0ca4475425584b203dc091821708b615d438d927311d5085e121845b024603dc10b825524e615cc442425581ee048c22d8255227d085e57483d7001a00441ec82168aeb099c455421784ce085a22dc12304b227941b9845b12c24754472445b8486116c27488c288b7116c12144b7812a26aa22dc09521550cee22583668487049c121833b13c10d9e12d81da8677090c4cd833b0c26246a19dc12301ee) (ReplayFast.packedGroup 6 0x2cac55e8955104a25ac7c4885886cf26841af8995133a1e9c165839f105a218c91a877713210d964bd856f13421e7c1af839901f60c1c3de899f06ce0c6418b887f125225547bc818306ca2444163839e8adf17b42b740ad933617b402481a1039a02b42b7c7b114ae011a056c1a10092266c0e6897b132a26743d382cb01f61eac4cf830b0ade0ddc42f8869103a3de439e80ad11ea2eb41838317264a2552056c1a1132a01244bd899b039a26743d380fb0f56267c18582cb06ee217c40e80ad00ae055c30f473d80ae04ec0a088f5015a187e93d8911046a08cc494893f03aa0bb44b5456f933a267c4bd82cb132a1e9c4c88523246a219c423856f028223d454e84ee8adf26541ed83d90b36154c937430b89f225ec4ca899d0f4e03ec3d5899f07ba0f6c1858317061a25544b586eb1ec10c2e4ca899d12f61e9c07d87ab133e22dc0a18057238e311c18541cd92f626544d0879f01f615bc4ce87d50e7a26544d0800d0022004c30f81cd1321187e165879f001a0044009923510be21a452c8f79176e050447a8abd0c3e25aa39ec995134215bc4ce82cb0f3e11241ed844307b21cf43bb8991246a217c7ad883b16562554184896b157a15fc47a8f0314c2264a41dc00d0022004c52c4777801a004400981cc8e7b0034008801309f2073637181cc8adf1e7c07d87bd133e0e6418c8317061a24a44aa896b0306244411981d5127d0e663cf80fb0f7a267c1b3887f1ef221e4427870d1e3626442b791cb02860e622b7c2c90733139445b4367a62e06342a9855b11ea02e44c9436582864b5c45b40498342015c024815b06ca0dcc3d78f29133617b475786e30db213e21b2c049034226544d0899b0f8a03ec3cd829d1339056e0ad80568677093c1b3415b849e056a024c99f01ee01243dc899a82b70cec02b4049933e03dc0d080491222094c0ad899884a7094c4cf80f706ca26844ca89930ab6267c38680f70f2626743e882cf1e160ddc49f885f06d24ff2129c99f13421c3407b8793132a094c4cc8365133a1f441678f0b06ee24fc42f83691f521ddc0c68553017223d21b2c7cb06dd094e4cf80f702b72ed43e5899a8093267c4d0870d01ee1e4c0d08995036a0b6c4cd85ed0f96056c4ce86c704a6012442f8fa915da063449f873d11e901268b182d112aa22dc058804884a7267407b87931326094c43d886322c616fc0c4895484a71c3407b879300ae2bb4129830b927e01a447a41a18342266a13cc3b7045a0f2a129c36b0ac24c520e6c95914b1068641d89110342267416781cd0f261f3c3e187b712f6267c4d0835f0d8e1bbc4348f79228a265c2b78398839b20ec0d0899d01ee267c0e6899d1222183c4cb41a19222015c2f683dd001a0f6c00886f70f9213ac26880f7116e017c4c9899f059a029437a86d91d5e1b0c4d0870b0e3a25ac13c8365110e25ec185825304be24fc49481a1274a3c62185c0f7133e1bdc2f683dd07b61b64361871d12d61a743248d15125208d41858060910f015c1338173010520ee41d899d0f9242fc07b899e907706d40ad86ff0f0e03dc4cf81cd0b7d1e1e0da815b00ae1e4c3e787c30f6e25ec4cf89a105961b1c38686ef10be21a47d48f79262e2bb449f806911ea15844c984d3098e22dc4c88acb012a0c644aa8183125115be0e6899f01ee1f3c4bd8233127e3c2c5dc439987320c6418b8929031e2552124c6331ea5073602b85ed0f861b8432280fb1d5e26843ce897b04ce05cc027405982b226b202bc8a50f0e09240e68059113222942f680570dc63abc5e48787140203ea0e6c4dd107505664ce83e113a50166248878703860164124856f09d607340ac456f80b2092444384d1112207342488bc90f0e070c07d889f0ade0f843ce899c91231e1c124805707b60f6438b8f9c839b2f243c380fb11a6229402b86e10399221e02c8491114a1e1c124883b09e9221645b83e1117d016612484e709d2015c02c88850dc2227a442cbc9114a1e1c07d805707ba0f5c442879d1442274a442c8a50bda015c757888513ad01661ee83d7001a00441ec842f00b23e7c6a588a0909b262c42689830c1e2e22442c8a500ae20461ee8a628f0f092402b87c31149098e13f86e50d8509261248895001a004400992fb04c6015c5d887a71151098e1318057110a150c44c83dd07b603ec3a887450f0e224415f889d0612224c1408abd1ec21b0c44388ab0dfa1bdc44d8811114d227602b82630e8a1d443ac8bc1174521d618a89248f0f015c13187450ea21d641ee83db04fe1b0c1538cd08c0326b44d48601134d1ab63b581de84c7229444e80fb0d5a221402b83dd07b21ef43d58bc90f0e3e7c5ed8262904b25848b186ef0d92255a131c24900ae11241ed80110886098c55e817d0afe258441288a71156221c44c8ba71135098e006801100264bec45388ab1126098c448887522c52f6e0c488a7113e18044504ba7859620423c3c6ad001a0f5c00883d90f0d22761248bdb112a2e9c44e4bdb80ae1b645d8889c8d5b221402b86ad02212f261248894978317b44524bb18492225402b879f114a07360e688aa974f1e9c4534ba38026003400892fb00ae11241ee83db08863abc36188ab1f7e098c0dd4ba192fe156c4c74b3f87ae0f6c256424984922212599c2a705660f0a556d151138d295e36c8eae92f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe21bbc0590dee09fc1ee83db0dbe1b0c2258449030a345419c832d008e1c9c3d890ca80b30f741eb8377073e196c08584d700b1042e02b825f04ca1a4439d40598216196c1bb800d00b200943238192815b015c2d887d502da059c056405986ee21041bb810b0cb60e7c02c8049087a0f74006801100260f643239241279a4f142fb805f15321a8419788d68217012432d837707b20e7c01293c500ae4f34028843d07ba3e7c2f68059089611241ed880722f213e42d892bd0e4e0be446b83030215201e02b844b089210f41ee83d707b61b9c25686c3273a16ac0e787270faa059c194869907851fe620a8ebd2176369a3bbc2b30552348239ec2a90d311cee420938e8d93244c4be82331281196e024863d82b22782305c01100261fe49c7439f86ee016402b83dd07ae03ec12c86e10c1621741cf817304f218f413082db05ae0f241598d150bbd18f602c80fb0c1621741cf805702e60ddc12c86e107ba0f5c2ef864f271e196c91f4279853e0aa413c460b86ee016412c85bf8dc22042277c8eb11ce1e7446a439f955a27921ccc16707850dde024836587ba0f647c285bf162e33647cf860d12390bb617689cd137e241a176c2ed11f6156c47c42ed8abe15844d942bf910a22e2131c9ff27810836106804883430f741ed826280b30164024815900b227820acc3dd07b2184c3038159123505c6142831b124d05667cf89d8815b13e402dc4490341016602485ed00b21ee407b805b1f0e187c4ee860713cd016e02c87b901ee012402d89e70c1a275202dc05700b2400422591cf03b501662f6804900b61edc02389790c3e0ddc02c405b89de02b402d8317061a05644b1839f12ed056602480ad09de016c18b830d06320d942f6882501f61eac1ee83d902b226ec49181d5127208cc4958f9f0eed056602483770df22bd4391818f1249016e05680490bda13bc41282ed00b6239c0b8815912b506863738aa682b305648b1417185da016c46880490bda13bc41280ad00b6239c16581a102b3218440486d680b702b4176805b009217b4277882507ba0f6c0ac81711392258c15f863d12ee1c8c7b086e70d920e64305882c8d9313bc006835b12960e6e0ea819a8733015c225839b02820e64481463d857e0d6438886c92652147436b88071012207441582ef0c7a0e6a364c8710c17202c36b4171815a0bb402d80490bda13bc41282cb0dde056405682ed00b601242f684ef104a1be41ee83d707b62184427883b0dce1b0c385873b0a3a12b20acc0ad05da016c02485ed09de209407d87ab07ba0f6c30583e10d921bb40b8815916da3d8429181a1143a2242364c4ef015a0bb402485ed104a1b24438880b10c61b5c4ad896305960682364c0490bda13bc41280ad05da182c7c386c901f61eac02d869f265218cc39e89630eef181c4af473d887a11242a386d710122184024805707b210542118e6d1aba458c27c897700a20ccc88e46c98a461cf44e4460b809226b47c3860713510bb605680490bda13bc412860b110e1ddc0b886c9135a0b2c36386ef10be21a440e8f7905da224439188928d9301240ac86c905961bbc42f886110d220744278f7905da3c6c448870b11270cbc59381a702822eb2448c96d07c225ca3bbc6f907ba0f6c3758f610d86203c385851d0eee0b2c5aa4777901e14744e986cd0e761ddc43548878c1601242f684ef104a03ec3d58449087a15344438159101e26b2443c0490c160dda43cc8d907c2237a305c0ad009217b4277882501f61eac37c8449087a3e1c57a870b0c16153447382cb0e7a0684430884f1e36203c46c460b809217b427788250df22bd439186e9015a0d9430588791f5e06241a2891d046a24d243cc97706b22724462847702860e6c4148777903a2b72305c6f915ea1c2c02485ed104a0b2c36386ef10c2213c39c8633108102b602485ed09de209407d87ab015a279a277c4ef00910d96024836509df262c7c3860713090d96024877706ca050c27788c51f0e276c024805707b24f34028860b123913be02485ed104a03ec43c84ee90ff017c0d98a7690f301241ee83d707b220ec7a98691082a107c71a483b80920dde309837689df01242f6882506ca050407d87ab1f0e13bc54e860711fd20967bd8eaf12f21b845b583e1134a1e9c4d6436580920d943bbc9c91f0e1cf630389c28c3f1b8475743658bda0d947bd87a71d5e1b8c370805886cb03ec3d58365058e0b2c15f891d13ce258c1cf8977061a0a4c415884f0306062449a932113a50e7e37c83dd07b61c8c7b08af50dd601621b2c36505263c341cf830706b60d6430f88ed12761c8c59388ce8c3f012407d87ab06ca0a4c1cf835b06b2187c0d08867108e3c3402b8fcd0e7a446403488f08e7b154c20f859c8c3f38cc4a581d512ed0d961b2804886ef3e1c58b4365905a218c0d08f8713b6015c1ec860b082a107c48e82651c69068607d87ab06ee02b63038f8713b901260d08995009225ec4cd80ad06ca26743d382cb01f60d9c3d5899f0c3e1cf4416886306ed1cf60068011002625141498f0d12d60c1c47a8723164e296230fc99f12f6267416587a700ae112c00680110026050452c88f506ee21a47bc894512d61c8c1cccb27066601a40ed436792f626541b2899d0f4e03ec165800d0022004c3ea83670282050c52c88f5116e) (ReplayFast.packedGroup 6 0x8b41e48b33068e1ddc1068d20868f015c187816702b608b4027415b861e0d0c02b8167076e056c1e48b331a420092187c30f062b069c15682be861f069c47282f585f619240068645032d083614f83b7045a0f0a0d1c1a3034e139c17a820d03061f0c0c78312841b068c17a834719a203ec0d181a709ce0bd40de805705a6083217ac1a7037a068c17a88e51f1a1f0c27384ef01f50bee6d8805685eb0bd43df87c303461b9429e834908961ab413f844b087a19540c4888885eb068c29e805702d20d240d381bd0892003422180fb0b661da427384cf0b06203442e86451b62065a143c60f13ad09de4c582351239082e29e834b159d068e1eb81a707b210bc0d3805700aa0bd429e816909d206f427384db099e082c0d183430221068e0d1895312ce0a1c4b141a384ee0bec42f81a3012a232446288b5050f1e7407d87c31111068e4d888b912fa244c4d182870de20d7c23b80a501f6204c3e181a306de26a217dc30f012a232446282fb11690c3e4d6828722c50bee3ce916285eb069c27484db0aed0afe1eb83d9085d0a1e4d889ad0f3a25f2141c6e107ba0f5c00685df0eae193c8a0420d841a2172131c6f70db240fa122c30f12d221d44a841db92a624341198938837b015c22581bd0f56473c0ed820d8c923df20dec1a700ae36c40de820b0c3e0c4a105c00d0022004c1ec82ab0bda08267848cb4837b1b643d485f2834f0f6402480590db2069c9de8eae834f01241ec93cd034e0164225800d0022110c104805f217e090c171868300b21b6437b903f00921ca41ec8f9b037a1d1c6908d4928fa07ac952420981a208220d3c2090092015c1ec807b04c505e602c8245008e083400680110412015c0bc816100be090c0b480810dee01242258449087a0f741ed844307b24ef438186c3034e082c9ec818903061df432c87d70e4e1a5c1ba86888417069c1048057048a011c10683d90092016437b870307ba0f6c9de86c3001a00440bc816100be0b8c121816902a200ec09d844b0892110c9ec828306ae1df4262872705da0bd41ba81bb175e06f4105893d130a197c4c7420b850e082c482831711dd0a1e46383171165082e16480a1018e1f9c3f7811a834f016437b8245008e01241ec870307ba0f6c9de86c30e16083400680110412015c0bc816100be054401d8793002602f4265820b05f6069c14386d4834f01240d38b3d1ed60afa17dc171030e0d8459e895d062e0f844ab420b80920f6402c820900ae05e40a881610022004c05e84cb048a011c106800d00be00ec3c9844b087a06240c181a7167a0afc32c8f6b28fa07ac10542d98892110c3bd857882f3082410680d1048a011c106820900b21bdc02483dd001a0f6c008844307b216dc108805f05c64ef438185b109e21b0c0bc828301710916104805900920f5c1ec82450f96489402b816700b205cc8a7804922922a5443c42458412015c0b380f711d1082602c8057041203dc1228259008e201413389e2848b016436c824504120034008870900be0832122c20900b2012427282d9048a0bec327864910710bee02b8259008e096c402424585b20164225843d048a1b6436d865885b3082402c82d905f6011c36c824485f7016427280f70dee01241ee83db04f21b0c36a86d906c10b66354824580b20b947cd820987b2012402c93bd05b21bdc02b8449087a0f7400683db00224f3438187070d861c2c1048d21048a0a1c02f84e522f20bec1008f0085f71bdc225843d001a004400986572282064c3d8832f15310a1e02c863307b201249e6803b0f26015c21e8243030e06240288a9524821ec482c81bd02e2095c4f589dd131a231c32f8f6b129a01a4482425780ae095c143896712be22cc32f8f6b127201a447742878da21b5c90f873884af254c45a86d105860a1c39c417184ae26340b8895284af095c4b28315126d095e18c8926848b0f640248059277a1bdc1048d2107ba0f6c38186c305b2112c224843d0cb219443d8872706660c0c083420980b21bdc1ec8049277a0f741ed87030d864f3402b83d7001a0044a3e85df05f608243d887790efa448c2fb804f04ae091443f420987ba016438183d70bbe015c104839f009d0f1e0068196873f015c006825f06a709940cb420985f60f7402c804907b21c0c1eb85df28fa4f3402b800d002229241b79123037a0adc027825b04ae09143eb805f09be082217dc3d900920f7402c87030dee4ef41ed86c305b21d4c3a2811085b3016437b804907ba0f5c1ed83d905f61b6416c87bd277a1b0c6908745167e177c41c42d985f60d4c02c86d905b21c2436a8377801a06621a9c05905f61b6416c800d11ca1c24322819885f7016437b805705f60d4c12c804706e60b7c402827904ce2cdc1e3435380b21bdc024843d07ba0f6438193bd273a2cfc43c85c5082a107c8638ebc85f70b6402c86f7009210f41ee83d707b20bec9de8703273a177c59f887885f70164024805707ba0f6c07b8259008e0dcc16f8805078e096c36a835306c21b747b042d980b21bdc13f83dd07b60b641bb82fb0ea63da217dc2fb00b21b7c13f86f7009210f41ee83d711d203dc9ce85df101e21e21bbc18500b10bee02c8377030a016437b827f07ba0f6c36f86c30092112c224843d08860f6468a82fb0cb2195c82c839d0f920d442a682e9083e)) (q (ReplayFast.packedGroup 6 0x2060ad844b0892013c02c856f0bda1bdc023817907ae0f64381903f0e4e1f2426a842f087a151c3c980fb010209644e689cb13662b1447d408182b6013c02383dd07b201642b787c9013e112421e854707ae05e4217844309aa15e422585ed0dee1c0c81f872701f602040d985f70d1e17ec0ce91e905da082407b87931362244c4be89a30d92250437882c7014a318c1e6425982b6013c02383dd07b201642b787c9013e112421e854707ae05e4217844309aa15e422585ed0dee1c0c81f872701f602040d985f70d1e19748f482ed04121c2c07b879304b21dcc4c789eb1242253c29182331c95096643e8847092e166a0d9c8ff13ba277c4d486a7138502060ad817907ae0f6402c84d5009e011c3e4856f089210f42a3842f089617b437b8703207e1c9c07d80130022027c05f80bd0e0e03dc0c585e10102196419981d503660aec180810e8103015c1eb83d902b605e421782090026004402c84d5013e02fc02780470f92112421e85470ade110c22585ed0dee1c0c81f872701f602f4176830f0102178438382590d2d0c3e2f0815b009e011c02c87c9089215bc221817907b213542bc87070dee17b42258df50bce384412cd1350d1103ee0c5815b00ae112c21e815101f508260ad844b0892013c02c856f0bda1bdc023817907ae0f64381903f0e4e1f24217843d0a8e027c0c5813b0e9603ee073807d004a0434199865881ef0bec19340c793ae180c4ef409f82b6013c02380590f9215bc0c5879302f213b426a84e1118e22f446488bf117622e4367852305361c3443585cb0e6d01660c5805707ae0f6402c82fb085e014c187804f0316213402c82fb01ee013c0ad80470faa3e1c0c5809f028624544e1409f813e01640c580c709921802063c04f08ee01641eb83d9085e00ec02b805301f6056c02387d5018e082412c886713661f7458140c78316031a12cc15b009e011c3c98209107a219c183830d0fba2c0c8f3896f11b623e43918b2681f7062c0ad8258813f016402b83d707b210bc029804f02b6011c3ea849101f613cc01d818b0f260ce423b874b013e219c98f80c785ea247204fc8470fba056c02780470f260f6c1ec80c7013e028424b84c511f6154c2cd433980b2015c1eb83d9085e014c0c5830e81ef016402b83d707b210bc02982fb031603dc187c8c5117e183c45740f780b2056c17d818b01ee096648f833913cd03de02c84db05f6062c07b89a7135a183c48940f7809e015c02c82fb02b6011c2d5818b001a03dc473809512c62b940cb40f780b20f5c1ec8057085e014c26d825910c2213c17d818b092e0c3c07b88de861f015c02c82fb02b6013c02385ab0b62062c3c9800d032e0c3c5678633060e1a7a12cc15b009e011c3c9931f041226ba02ec05d1359062e0c583268413056c02780470f261b1c16886ef059622d207bc60f1199013e12c80f704121f2c027805908222bf2104c327067606f40278209064e015c1ab816702b6096407b833b0fa20dcc1ec836104b60cfc85983c305463dcc65a4361889610f41ee83d70cae3d4a1abc04f0412056c02d8327067606f21a4c05702ce003419f90b303310cee270804e84b3013c0ad825913ce1384193c15b02f109660ad804f0dfe016417d891f04b20c9c19cc60f13a90c9e1eb83db21b1096602784490412056c21e854d26e21bfc02c825905f6247c1ee83d7094e183c4ea85df0c8e4e3a12cc15b13c5082602784dd09b601620b6cf6103c1049e19f811081f713cc68480b8809f013c02b816d1f76015c225833b01f6049c0278373001a004400983d91f160f0c15182db041103ee0b6804f02b603ec3dd80f704b2278a133c1a90d09048e13388e881f7013c0b6812701f61ed43dc8793060e048c0de426797662362091c8410d9503ee1b9815b01f609643518805169a048c52e4259a276015a093c05702ce056c0b9804f024e442407d87b911c9049e02b81670f6a049c474416d887a112c0ad804f00ae099c12c8327200219440b3816d031e15da193c05702ce10f40b9844b0cae19643dc9059221203ea133c057089610f4133825b0cad0966027880500b20bec027880502b609643dc8f8701ee247c4f3860913b90966027880506e6056c225843d0ca20f741ec8cb50bf60a8c1e18b4b11c9013e0ad805704b2013c3e687cf00b236c41b78cb4809f056c0bc805707ae0f64027832580a610ba027c15b041a056c2248349247209643e882fb0bda112c0278339207e1c9c192800d064e064a19cc15b089210f42a3804f1f020d82027c05702b6096421e83490fa2099c22583570dd20b4c1b883390cb2013a1b8c05704b21f44133844907b6110c1ec83c305620dc42bf8ce886c304442bb435782b60d2412c87d10dda015c13385d9009d0d260ad8259041a1c0c0ad8259057e1f2c02b805508360d2400682df0e7a0f0c86587ad03310d260ad8057089610f4006825b062b195c36a819a841b0e0402b816711b21fdc46588ad11d61a9c47441bd87ba0f645508f9f0625069e1ee83d70c99068e02a826103a5056e00681bd0346056c0d380fb0a721fec85f839d2501069e0ad81a3034e1044106909d062a18cc3aa8d2104ea449c66e434785021c74131420d834e083415f430f84be013a17ac9c10c1e18144ed420d834e0bd4156415b861e0d0c02b816702b6) (q (ReplayFast.packedGroup 6 0x3d4c02c410d809e011c0e1879307b224444ce8bb50c1e26644cb8f0b1f0e4b2c49f89a10cba1a2c1b481a71082267c4aa91d11fee21ea07bc04f008e070c3e5856f0f9203dc07dc1cd06cd03de02381c3009e1f243e5856f0f7a1bdc06385ed0896112421e83d7001a004422183d9244a106402f870301a2139426c903f22f215e43938e951d2e048c17680e70211031e02785ed008e070c02b844b089210f41eb800d00220f6464e80f71c5203ec08681591f0e031c3de87cb0f920734912805f0e06139481f91790e4e3a7c09183331e01031e02781591f0e3c2c08680f7018e18cc34b865d01f60f5c0238e2907b2070c3c98449087a0f74006801102b648941b2805f034e21047a980d100b345e402c891d121a248448f890b22c61c3442f8fa923c5016630988e71296049c02c415b809e05647c38f0b021a031c31983d7008e03dc7148911133a24fc3078233132e25ec0d38dc504a50566086815917da031c31983d707ba04340ac84071ea6069c07d8047193a013c2f681c300ae112421e800d00220f64912805f22f2034406a8a6502123c04340846c82b3043407b804f018e18cc34b83d7008e38a464e83d90bda070c225800d0022110c3e5856f0f920734344922500be1c1c0669134821b03dc02780c70c661a5c07d83d7008e32742f681c3089611241ee844307b206d47cf8187162e1ef43e5856f0d121c0c6c2903e818f03ec02383d7193a0f64749804f0bda070c02b83dd195a1a2c3238d211d4a17dc2f38999139e277491283650c221b343e5856f0f9224644c280c71386014446082c9028620c41838317030a257a07dc3d7008e03dc71483d91d26013c0e183dd01f632b43458ea50bee179c4cc892f021a2464309823513b61f2c4c2410d87b2011c1eb8e9307ba070c02780fb195a1a2c2fb8ea50bce26649119225193a17b469089dd125e10f422586590f26015c028810d13b61f2c2b7898513be062418c870d04ad04361ec804707ae3a4c0e1804f01f632b43458ea50bce0f742fb80571332489402888c1193a17b469089dd125e10f422586590f261b1c1688861109e011c0e18d2113ba1e4c1ed92bd03121c2c4af831b0e7103ee07b804f0c66400c34b40f7808e013c0e18057001a097c085835281731c0c81f4081923a252c02cc2331315013e4cd863d02b2013c4cd80470386015c225844907ae0034008801307b21bdc381870709d613443d987bf207e48941b78a490e4e017c04080f7035201a41ba87ea809f013c02381c3021a056407d815b0e0640fc02c877d0d321f5a02cc3dd07b2013c0868159008e070c0ad8703207e016c2fb899b0102112c1ed805902da03da02cc3dd07b2013c086815901f6011c0e1815b0e0640fc02d85f70e0e0f5c4cd805701721f5c0bc805914a505e602b824f08961124393820d05f20f0a05cc04f021a10f40ac80fb008e070c0ad8703207e0f641eb899b244a11248bc805708960f7400683db0022004c3da8f610ef6062c53b84f100be02e407e81df00f630a4087818302f223a20c5c43d02b2013c08680470386056c381903f07ba0f6c7b087b507b203ec02d85f707ae266c912844922f2015c0068011002606a402f8b7701a201a407e8179030a016686585df00b105e602383d715d204241a781231cc1056e31e899a82b3266c02383d707b2324c20c8c98821b1bf45be40fb933603ec81f82630dc20d9207dc3db008e070c1ee87531a42266c0278057089611241eb800d0022004c1ec86a90e3a1c5c3a292250bbe29241b7805900be020407b806901fa424403d8183021a15da07bc2b71291020602383d707b22bc202cc3d907ae489402b8051013d013e4cd804707b20f5c0278c9300b20f74006801102b203ec07b92251bc6278406886dd00be40fc7cf808113b23d4c30189d081f70f6402383d7009e324c02c83dd001a004426e84df06ca489402f86e71ea6020481f40f787b2011c1eb804f02b2324c02c81c31d26278436e84cb207e0b6474b858f138d013e02b83dd07ae0f6402784e5244a014407b805b0bee29ba07bc059008e0f5c02783d9244a034460584e501ee40fa027c3d707b2489420c804e8103011c0e1844b087a1d0c32b81870ca1016e02380810385013e07d800d0022017c02c805700f60f5c0238c9902b6070c02b844b07ba0f6c0278a950dce016c3ed84ad0d320b6c13083c3067e4bf47a9404f87ae011c64c815b089610f4328804f1d45056e02381c307ae0f6c37184ad0e8a40fa027c04707ae32640e1843d07ba448c0ad8e9f094e4e740c181790fb6132c121804e82f31a641a4415ba246011c0e1851d04221f6c09388e481f7011c0e183d707b613742d584ad01ef1b9c1b240818ef2292202cc04707ae0f6464a899b08323272027cb751371011e02b815b008e013c02a8178809f0afc193404984960e4a023c18b00b20204024804709ce0c4a023c15b009e011c02c88c303160f741ec87db0fae1c0c04f85fb0bee0aac3bc903e813f274475d89d88103056c208817880b3056c02c808109c205e2040c08111b2013c04f808101ee06740ad805902f2135447480fb11b506760a188d481f703dc040805902b6013c023817907ae0f64217803b09aa027c3e4856f01f6263c5d0888081f70b2458187e7053623aa07bc15b009e011c02c87c911ba) (ReplayFast.packedGroup 6 0xdba02ec0510c66016402381c30f26015c4ed89dd13be2304363870d05a22184470884f02ce1ce439b83070a3a0442028c04f008e070c02b83dd07ae0f6402e8171085e3e1c0298051015216fc0c78f5301021f3c106815b0aed02061eb805d009e05c405483dd1ea601440c785bf00ae0bec02383d9085e070c2fb868f02f2014c32e8f871e161e4c04081db0d92458c42f80951f52231c07d88b08153013c17d837700ba05c437d80a91e16112c82281a08153016402e804f05f6011c1ec817103860f742fb868f02f202a40c5810d1755062e040805d009e0bec02383d902e2070c1ee85f70d1e05e432e8f871e161e4c400818b10f6218c37782cb1099062e02381c30f2603ec4a7893d06be474207dc04703861e4c07d870d23c5020602e804f05f6011c1ec817103860f742fb868f02f23c2c04040a980a2013c02b83d707b201740b8842f00a600ec006801300223c24151804703860f742fb868f0cba3e1c78582fb0f261f3c054891d13ce23144e489e912960b3438691e310f61fa48f3890321ee239a054c04f05f602a44ea860f123d02a6027805707ae0f642178053008e070c17d87930d8e02a437782d1059e22ba054c05d008e070c3e7805102e23c2c006801300220f64784805907ba17dc34782a3056a19747c380a9050e3cf2054c85f1f52011c0e1879307b60f6438691d12506478c1b58553128623b4262855b21ee2afa028c05d02e23c2c027805905f602a40288ac31212183c4964179809e104402383d707b2062a0b8c04707ae0174027805700b210441ec8171125e097c0bc818b9c4e486c714417980b2276c0bc805d0316238402381c30f72277c3e789c313ba1b1c02b8171125e097c02782fb12320b3c3c983dd07ae00340b386ef10be3ea40c688ff21ee056c7a98d8e831701640bc805700ba05c4497825f009e0bec48c89850466251c0c586730d2d062e02c8985008e070c3ea804f09d2230402b8411008e0f5c1ec88e102d201a447f813d1bca486c6f1417980ba016402782fb123216fc17a4171809e0bec00681e300a2065a02ec05d02e21cec189417185f6013a063c3b90fb501761eb83d9009e10bc02e80c682db01f471340c7809e015c029805507ba0f5c1898f53096d01760c781bc80b3016402e40ad82ce049a02ec04707ae0174656817080b3031c02c85e1009e02b417d8647188902b6063816d0159042e225843d0dc61b9c328405d8bc201640b880c7009e16fc02381c3021618cc02883d707ba3d4c420805707b210bc029817905f61e4c48b860900b905e602381c3089210f402783d707b2015c8bc842f00a618cc34b844b08860e043e787b90d1208341018127024608f47154171818e0164499816d830e1a320adc449087a151c093410d923e08cc4c640fb924208cc4c740f7809e104402383d707b23a6c90d8ea480b30164063c5e1009e0bd417d8ba480b3078c02381c3089610f406381b500b203dc07d86572482042c4468277089610f40f18657008e070c3dc924102162234659860b03ca388a07dc0c7036a16fc34640f78c12031a06ac04703861d5c1eb8c7518ee3482063c1e3009e011c0e1879300ae0f5c1ec8059015a17b417d85bf02161a2c217891f123a32cc02986c7115e0b44430884f0c66078c02381c30f26015c1ed938f257a1c2c39c83070632243c4668d8d05a60e62056c0470386112c21e83dd07ae0f6c221868d0cae1b843ab8189015a485c5248d210f5e3d841228c74815b011c0e18757042e013c02b8cb31c463484140829f0346091202cc1e300a3013c02b8db10e75013e02780470386031c02880590f961f2407d4059809e0f741ec80591f3e06d458b85bf00b2013c063899d008e070c3c380c7133a01640da804f07ba0f647cf8b1707ae061c0c48955058a24a44cf831b0d8e01444d0870d00ae099402381c30f2602b43778861109e49fc39c824909f10146063804f07ba0f6402c8f9f00ae09940da804703861e4c3dc87b10f6e1eac4bd8b17133a0c2c4cf82cb030e01447a886c7125206240d4831912aa24fc14482311509031e02783dd07b201647cf81b5018e011c0e1805707ae0f6c912841900a203543dc87b10f6e1eac58b84f9030e1b9c0c48f6102e20d3472e40d5808e013c02b805904ca0f641eb80c7083232541ee8f9f0bda070c2258449001a110c06a87bd0f921c0c81f872701ee043434b86890736011c0e18703089210f41eb83d9030a0cbc5538c1102463a52086c0f7008e070c02780d50f7a112c22485ed07ae0f640638419192a1c0c81f87270f96016421e8659021a05661968184821b011c1ec83d7192a0f747cf81b5021a23f472e410d92ba180c4ee895f062e2e2207bc0470386013c06a87bd0bda0f5c1ec80c708323254381903f0f9601640c3818902e230a472e40d587ae0f6402380c70832325402783dd00b23e7c0da85ed03862c5c06a8d21034d03561eb8059009e06d41ee83d91f3e2c5c02380c70832325402b922500a209942f681c3089210f440380ad22f213e46f18e950b4a3c8c74b4059818e013c02381c307ae003400883d901ee043491283650832017c06880d5050605647c3805882b304340ac8613176a276a0acc3a9123901661eb804707b2070c027810d06ca042c7138793089210f41ee8f0b25961974345873b1082)))) (q (q (ReplayFast.packedGroup 6 0x95e0d98573228d094e2e28a18817b12fc04680bc848b0e043e9424380fa38ba0d3c1331aa505e61c69062821b3c1c0868d2500fa3c1c0868d25034e0ab46f181791e0e043469281a7055a378c6fb8dc904a6091421a845d1bea04347838d25085a06ac6808dfb0b4a1dfc31c85c504864302122cf0704a60434692802908f6161c1228df484a73c1c0d38df71b9236bc6fc86971e0e18641f58dd7035611ec31d8521087207d449841a79e0e043469281a71be6095c0c68df508ba094a12bcf07021a34946d78253a4a2424c6f141a79e0e069c6f1824b883e449a0d3c453021a3c1c6928019186a03a421690c107de12442508571034e37d2124c08702264c2a123c1db0a3500ae2ea802a848b048c81942438246285a015d07504110036006802a846b00343154231801a39ca117c00d170902ae00680aa816f003405b40bb801a02ea10bc00d214d08460069360841b003433d4209801a40620efc00d1fa9076e00691e4839b003467f41c3801a3cd20dec00d1e1d06ce006844e8363003477e4015801a00520d3c46f045d068e178822303b9068667e8e0c833b1784302910d0d090636006866a83171c940ef4179a12637ca0b8d2711e55056e3138c2c82b310dc332413d8a124662093c5db0ca5043677f810c8247044c09991f317dd0436086803b02463722052c4f9014a13da091c083035606fc2128ca725d2010c101845927e904366158ff2821703fc17b914281f719fc1d040f78c4e078206ac07b167502e60d68f728153290c0a0813d14f102963738f3e813f3ee423d4081883e509a02ec0251c59016e2098e35084234d202cc00d0362005202bca6f1e86482a029c00d16863eb43c640518db612a4954404f989e480a024ce150fb5011e214926680270bdc0f04011868a0612006c3d9001a0f5c21e84490896011c0e1804f00a21bdc00986c5002217b417d84e70f7a1ec481f872709c2151c02986d5048e1a2ca36805d0325004600986c5009218cc3d6801080a7004c02989d50da626ba029c0130d9e1b344d3404980261b1402886f7009e011c0e183d70b9e40fc02489d10f5a1d0c27089e30d9e26aa024c01300a2013c36984e11355004e02880470386004c02487c10f7a2622024c01300a2013c02381c300ae112c224843d001a012402980590f9a1ed42708547083615dc0b3812706290166009898d00a6014437b804f008e070c224843d07ba0f5c1ed83d909c2139c38184d50a8e25f44c087d712fe11fc2918f610dea127474a8ca1193e25a441a903f0e221f8402d85e50bee2612029c051009e011c0e18449087a0f5c22184e70f961ec44c0898d09c213542a3897d174215e42918ea880930144276804e8027013c00982c705920bec028804f09da22ba009c01300a20d1c02780570896014c02a804880a7014402381c30f521ef41b78381013e014436c83470dee011c0e187ad0e86035432781a10489004e02886f7009e011c0e1844b089210f41ee83d707b2004c13f86df207e014c27387b10e4e13842a38059195a1a2c2fb805d80ba0cbc09180f70c863a5202ec18500a10166028804f05f618cc36a8159078d014e009827f00a21bdc36f903f0e160e04027804703860f741ed84e709aa1f5c16c805b1ec2013c02884e109ce135402986f507ba0f642fb8449087a151c02383d700b23ab474d8caf1d6612c4259805d0b0e3a9202ec9c312e217ac2f287e480b3013c02884e109ce135402986f507ba0f642fb8449087a151c276804707ae27642f385e30bd2324474b8e9500b225c445e89a506b202949f94059808e0f5c1ec85871d25014e1ee83d90bee112421e8547008e0f5c4de89a3136626dc2918e950bce3ab2008c04f00ae36c4008809e809301240f040138026013c17d938f009e014417d800d048e0662009c051009e138427684b68023014437b804703860f74006801100260f641b78f090bee0aac3bc80b880a3013c02c808100ba011c0e180a90fa60f64029843d0896014432884db0df64b2c3bc84e915ea12da054c05300a2011c0e183dd07b21a2c2fb405980a6020402e804703861f6c7c387d480a7020402e8059009e011c0e1879300ae0f5c1ec89db13ba261436382cb0152270c21786ef0076014c43388c10fba050c8f38b0311fe2a744db40a980b2276c02e8985059602044ee86c700a218cc027804703861e4c02b84e9118202a43db84db0b56277c37789a90e1a218442788e1012a1ce44af831915ca24ba054c05913b601744c282cb0102277436380510c66011c0e18793089610f432888c30fa61bbc430884f01522bd43858723136a1ce2054c059009e13a4460895f012a136c4d4408180ba014402c80d501022614054827f0502257c18489748153016404080a91386014402381c30e9e11241eb84431a423abc37e8fbf13be26dc2ad8ca881530164040804703861f0c4ec408180a2011c0e1821711e50176028804703860f6402e87c5042e02041218f730625020602381c300ba1f1402c89d880bb014402381c3089610f402e87b90cae194404081871969020602e843d0896014402381c30f722d9c32b87bb0df2013c02b83dd001a004400983d90bee3c243bc82b505560a8c81f810b010209b42bb408180ae059c0ad405d809e015c1eb83d9064a014402381c307ba0f6402e85f70d16) (q (ReplayFast.packedGroup 6 0x11540ad4155872e43e43c9815507ba05fa0aac3970dba43e471a85e31c5209cc3b88793225a0c1c31381f903461e3c5ea8b0902ca2a2c335841702a91bb660a85031b651b761cb82730dda1b742f18e4109fa0e5c13987710f261bbc30b86f10d9605fa378d12d03f2068c3c78bd5256e2c22377c46b006a1194832807b195619946cb820309451b7601a87710f2644b489e878f0db91bb61cb90f91c511ba688c8d9905934c640f04155827605540b58b1f173e0d7405082c88dbf3c1c71346dd80fe29b236dc07b0f1e4c640948b3a872f09cc187c58d08ca11ea139c27300c61b740bf912d19e633c41168793072e1b7c3748d6d0b0a00a400b807b019e1b6c068817d061e441a374c17f225a0e3c11687930dbe35b4014807b019e1b6c2d68b908dbf05fc0f28ffa8dbb018c8968d930d32018c8968ea51dbe13f4896942f1dbd1b6e68183c488eb1044a214273a25a09cc87c8e4684e709cc23a90f9225a11541db8c6b1e0e38f42358e4888eb44b487c8e4f00c21cc4502427384e6107c23a4273876e44b4718807d00fe09cc612842f0aee293a36ac78f26323782368cbd528062e42164c2c91eed1b2e39885288d93446498c8c6c8d173e3c5ea43978d163b7a1afc4ff0a5107b65c88b5717aa0d7c1cb882f0ffa07b2363c05116991b1622981ff26ad1ac68878f470e32438a356cbd5163215845e246a789ca1a9c3d3879f17c51a9e2728b9f0f362e6a2f2c6d90bc91a8e07f80f88d4314a4219929883272e1c5dd879d177d012e02581928d3f2c143cd8b088d333b7c2c48ee48d1b164c2c68ea88d17518c7724689943e29141198a2e8d0b115431381f70cad1a0e51e8a6b062228d2340c78f0f120a843548f9a8be717cc834467b89a2139c20546738876413a335d1271c81197e25c84728cb7296c534879b14d904be8e6812e8c9b11c472f464983ca4b121b2c1e706c9056e0fb815a824704ac09140a78d76029a239c46f08e51236005848c8bd71e4c2f543258a260c9217cd0b905f1062e226818a870f08441c344b788d612da12cc45504b1014621680508c8f174c621455788ba155a321c1e52539029e35880a68c7b44b4661462b8f262bea30fcbf11a21133e0dd84cf02fd184e35586b90ecd11ce09584728ab704346f8402d802e073c01693d889170e3c2ad44878df21c84361848b090e13d2246c48d017517ce270910e8aef10448349224817702ec26241a1834217ac2f994751bfd15c65e8857117a5148e15082a3002e00bc7eb84690a4610ac53b85768a631444298460d8212283a305c32b247d18062048036834306847f28e048be716442c48dfc8bd7166467e858d1c0d17a674f85891d41179642a87090329178e2f185890b26390a2f1ce4b0b1a39022efca970b1e4f922dfd373021116de5348a6d0f2a29aa2cdcbd517a61e645c84037806e3d0415d457788d200bc291801700be420405d93d884fb005c1e1903d04f915ce0b3808284cf2dcc16d82668ae31e545ea456f948a29a43ce8a6c8ad329ac53487a314891596006810e8ab72dec5b783111739153656a8acd06122b2229ccc1900290dee234837b279114be56a8aa304662b02291c6fd19c5146e3068b9689df0e3c5c8437f83ee066a133c88f04ce074a1bdc37f06f61a1a133cf1504cd13965ea8bd10f3a2e4226cc425083e356218ccae715620c6456844d78b1e34a2267c58f0b0e376a0d0c565034112de01a8be9099e103a259c59527f512ae11384a3806a474c898808288ef329c5518203223511b601a8fca889f15a42d9444b844e0a66238868705322ef2224d16f00e9110e8c28d9e887b1174928441b98b201ca20cc5950731104e1c0900c880f12ac25143d7892e0f5c86343e189fa1624a1743dd87fe3904a318e4287b713f4a17402d805a023c00a43d9844e507442943d7a6ee14b21e6c59126d10f1e2ec86c2873f078c0f2839e875311543288de70a8d0e8622a876106ae379c328439fa5fa05fa1ced225224d0e6e1ca859717210e661ca906c87271aec35484ac86ef38740d9437382fe05e4a048dca86e301540ca436fa66635e21acc5db06b10dae0f581e900c10da61da8269842a084c685826928e6072c223910a86cf079450341418282280a1b2c72f19e90d8692b8f1286b31d84740435788aa4d6a1a9c50b25790d2695e8276868f40d49d3433b8052005c9ed833b00290d169e88060867702cc80f4339a0d2136c887432d80fe3324823868f078216c484e8cc703963eda015c47100550c5e3168316864f208c87343258b4e1e1487f425384a6503218bc47124a50c561f1946d0bee03540fa86b920e6047c18243138016066215fc625057d0c3e0e38fb680b30164784430b9bb20fb2180c4531a1d0bfe7d9936f21e90bee2d58c7085f301fc82391df199211c408f852e85eb17147d942f1820a1d7a176c4911e65032e06980cb20e10b6611e8fe1061a2cb2169c735147e0faa168c22302520352167c503204636aa166c655059719643ab869a858f16c42388cc923be465494842c58b2a043215fc51303650ade237949e853f005c43993a7001a40d214dd2a90513017c17f932503310a1e238820885071104519427f8c4e09de0fc945884db1424104417982f20ffc1c8806084cb142423781b284c71e645364261a32e151a12cc75b16a5) (ReplayFast.packedGroup 6 0x3afc10184691fde1a1c2518f1283db1cd45838bd3027600ec535816702c205445ce8a89163a0e2c05087ec831f3b8c76d81bb0e6a044458341799db605963168fe326e60ba485d8db4824f07fc89681ed02ca093c3b8820b0bc616240938179225a1e4c7c7808108a6193c0fc830102fe359c1c781bf031e3d345a041798102189c7a341278bc6049c04084530f2644b40fc817f071e063ca018be50c4e1e84328817917c5093e89681651dbe1a6427e824f0e5244b434c85291dbd093e896820b0ede02042f98570844b1dc410541ed83da07fe588808083db44b40b2808103da1dc40ff41eda25a07b40b28edf0d3213f48968edf0e5214a20ffc20b0b12338412e41ed83fa049e093808082cb07fc896858d04161dc452d879302ca3e3c0f68081044a020c014824f07ba0f242458dd0849f1e4c12786a7067a0d042ed837120d1093e7a48f6905ca402a112d12d0b1a1e4c0b28f8f03da0204112826121261e4c2f9824f17a21a9c2e88f4d179a183c5974261a25a02042c681ed02ca1e4c7c78a5b044a184c03d824f8f2617cc5e886a71e963d342fc8b2f0c122f3a112c5f30d4e0d0c57b416583da1634040912d049e0ce43c98165044a0f22127c08106b207b42c680810f2644b412785b317a6082c0b28a5b0f2a020c3638bd0849f1634040912d06720896229879317a6082c0b28a5b0f2a1dbc0ae8bd10d5a19a45a684d50bae0fb2105c79304e507fe19c808082cb1e4c0b241ed83e607b20b2c1650b3507b60408b11010207b409387930d6107b62c6863304ea020422983df0f2644b418381ff157607b4105877104d616cc28e8761198239fc25292bf17ca175c3ba826117861b3c68982c106522de45c087110e7e21c441b8095093a2a2c23f84d31795082e0f6808108a61e4c89681ff1576163431982751e0e082c3b08cc11cfe089495f8c5f0bae12941ab82611a2616dc1d183af049e15348a3864b1e722cc2130c6f709a2139c8a3848f00163cca105c1ed0102114c3c9912d03fe2aec2d9858d14b607fc3c9820b075e093c1308571065631b2130cb4d1ed2175c329420b8b1a17cc27241ed810244b4229879303fe2aec2c686c506721d741da813b03fe0c1c11687930c6613947cd82bd03d905e62eb8b4c8103082c0bc81550f2602046ff8e43072a09843138d93073e0f241d0c1f7168d09860bc808102aa37fc1058e43072a3a843c981a10b663b6c5c88af724e60f5a040c26104aa0ea40bc820b04c202042cc815501d21e4c8968eb31caa34341ca83a103760f240f28a4508f6020c22c802907310ea6040845502b6364c040420b841605e41d48ea107b601f46b443db88aa384c2e28ab684c305e40aa912d04c10ea60bc8155225a09842cc83a903760e4412a8f071da252940a443a99b26082a112c7610ae21bdc11242619c224d546f4422588aa1d840ff8cc1257e0982105c1550f2606840bc820b01023a8476d82250376125c782422583fe0f5a040c179041644b4040420b82aa05e4896820a8103095475980811de1082e3c981a11c224a846ff418f8f262e7c88c8d99031d05e603181550cd60f6c87c868d04160ea46c9879302f20f243b88455225a2e7c6cc87891f1e194435486b904490ea6105877108aa1e4c8968abb1b260f240bc8b9e841716443c9912d1c8e33c46798395022a36e4287869f0aea0e841e4814d07521ba43c98a4b15b2082c5928d13171a061404a8b7087532e546cc8f8f075115d622a912d157615d40bf83c903ca2d2234fd12d1c8e04546dc839519e633c42c887930d3e0e841e481490ac21b2c5228ad5171e082c2688f4e8d971e4c1ee43a186ae465c1d0469f872a1e4c2ba817f079207945a3457588aa1d841ab810325fa194c2ba86e7228d1a3687c83db0cd6018c0aa912d1c520e5475287930ee204546cf86e9173e2c2408183c8893312640db43db8cd6018c1ed817f072205543c985b30b2244b434f8591225a3b7c27e86ca87b7018c33581550f2616cc346912d0da20f6c3b885910daa2f521edc591225a0f6c76f46d18b221e4c7148ea5072a1a7e3b886d08d1b05543c985b30cd61644031912d03fe09ac3b88edf1d4a13f42c8942e84d71e4c3688bd507023e3c98c8e6320be09aa335c06302aa1e4c8968e030ee21a3487c8d9307920dcc3358b9e8d1b1e4c2d981a1225a380c3b886d117aa1e3c88c8f8f26322dfc5e9830d1bc205fa2a6d1cd19a913be6cc87890e4206ca245c4ef1bbd0f761e48179172109ce5ea94031f1e05963408e6282ab05540b2912d08621e4c1bc810108aa2c242d6919d15ee129c3cf869f169a2b520b2c15504e60592148c2e90a9909ce6c9815582aa09cc1488edb258206ec87c8e4320961922148d12d02aa09cc148811f07ba06ec245912f1e0e3e6476394451ae1122e2c987310d410f76960827382aa09cc6da8edb072f48fc17490ba85234aac94c8ea884e70554896827326aa44b47788dc10b2650c2139d2ab0d1a11ea0c7cf8f0916063c328415584e605541cb87710f2644b41ee817f0dba1e3c88c94030f123e3c15086a90522122a36ec17f03ca07dc5b1466ba23248fa1eec7710f2644b431381f903461e3c91f8b0907ba0ca419b8b9f0f4a2f921eecbd502d229b20aac15504e61dc43c9912d07ba0404218837916110f760aa8d9302cb))) (q (ReplayFast.packedGroup 6 0x359a06fc05d025e05bc0df808d04ba05fc0f38ff9194e0e0410182ff02fe11ac01a8c830946446c08986ed1b662ad455180df03060a4217fc42706290bce3a986f284bb109c00d819d806a499c8188538811b01740b7808d033a05fc12e8735037e079c42b8ca726ea080c761831526623fbc20882e9008a0254190419d80ba04bc0b7808d1ade359c27e808b1ab60f449dc8d6d1ab6022c238817f1ace1cd40f3863b0c2e503418a8301033a1044200408d811a09740f48ca710ae080c92b8dc303ea4e9c0ec86171092369c17490c484bb215c75e408da7a202320ffcec5197632fc2d790750a8e1ca431f40c78b5e1d64063416f9d1e04ba090c12105e61a8a052c46b006a499c5f48551098e13342de81ff014905863bc816e825f01740b0812f0106097400d81e9084e3214235803500ea499c10184c7194e296c693858b1acd0b5633c840e84bb020c00d842707de10ec9338035036e30cc260801502720394507412fa1260b54248816100ba04bc7028c391bfa13f4293858526621ca40e7c429005e11ac0238be90aa2133426093c70fb64e148b6412f85aa12440b0805d22d646146d981e919ba10a40238be9099a45b40da81ad0476080c0e7812e82c301740b0825d094a05840f48083144e017412e84510656287c17f90668657061c85442ff82c207a402e825d10ae35bc69385ab08a231445778729211242a2144d29521490976144849104ba156c8b58ebc8513020c12e81e9144e356c2ad8ebd037e162c50f8a5b030e060c2c084e914a9097623088571a4e359c12e858b09fa185c30c844b1ad9058619d80290a320b542508491212610b400c805d02c20cac144833d0c320fac0bf842d2182110400c8c2905fe4dcc00a82b901250cf675e885b0bce132c26e8bc7179e155464742899e8a0a22195d093092205842e282bc85ab10b400c83ef1f66424c02e833b0b8a110414982d509fa0af470181e90b1614a455a873527610b5676f82bd83d245fa149c5bf022102ce059801484d711942b193cb1bb902366ad8d67011a35b212ed3371ab5094e0d08a5a83db18b47e1822710ee00c45de93931fdd0586701916b1dbd023627e8c8e80bb07b402e808d03da394c1298d3b084a3c1c71c801b04d609747838e39084e293c0b081bb06d61cd4552416182760ffc18383b9170e0a4c4148ae30fde05440b08b15150602841ae811a84bb3c1c71c808304b9094e747825284d7321472542539e0e38e400c8c851b9e0edc7258f071c72038c51d8e5483db0af4135808d1e0e0af416a825303da009401a846b1d6a354c0f48ffd037e10947fc8ca7008611e47f385850702080c00087291906128c88d87db02263684195930b0a963aa215ec08d057a094c6bc8ef903da3c1c767846b006a0c046158ef681e703cc00a4315a81a0b4c2e28c06857b006c04683df04a63c1c0f681e9067a0af42138c85006a11ac5a781f503760c546be8d7106020fac30c8d7a857b0af49e88347811611e219ec01b1e0e1044212907d1afa357c6b8803508d6499c00a8301097613046bd861907d606ec8188092865711ac01a86ff0c2a132c8a54315837e3ff460f847901460fc2180d3d110a6089c819901f0ef244c4182425384a609ac129808d1e0e07b40a582d5a4863a5a129ce8f03db07b4129826b804a3ac2129c08d03da3c1c7678253010609ac6bc425d884e293a129c08d03da3c1c7678e0f21263bbc2ca80e925ce10cc22f932f04a63bda0f6c08d1e0e07b412e808303d2490c74b856b1aa5097604681ed1e0e490c74b842b1bd232a40f480e924ce130419d8eb32556069412e81bb04c3190c8bf861108f109764398347183107b60468f0703da020c12e82bd084e11ac8e98be904c23d0c6958d7b0ada117c9738d70857b357c6158ed084e70b542b6426b884e4cfa12ec471011a07b40418f0704ba09860f481bf084a329c6a3804284bb1db46af41ed811a006484981ed04ba424c07481e904d616140d082610c3209cc99e8fb284e7011c26091cd099a132c8b693d90c761ca49e3426ba12609ac897847a84d707a423d8433086a4cbc3ff8fb284c338442ca8ef084bb023400c909303da03a4071c02f085a420426084bb08d2102412984a9099a038c8b6837b27b1094e2168469081200e499684410a460dec01b424f8912082e86c8c73095907fe0ed84c70fa21c7c24381b283db04347838ec7058a07a49738433086a322a046c1ed011a3b8c0ff8ee50c32390c0f4801b0c72171484c42098eb2396a0ffc08d1dce4f440dd8e4308a2424c6b481bf10ae190c75f8dff08d205960648208811b059404681ed804a3a820bcc42724cd023677186191db602341f581ba811b390c0f4808d02f235a442b8ca71d7e080c23580352236063e0fa8ab482f3006c32e8a7b1d7e179c0fa831516bd023672181e9011a35a40418857194e4efc75f408d83d245fc2e2801b19ce339401481f510e62f5c55a80150212023490441659dc63b6c7218ee502f23a842e58165281a06ea0bcc1791dca390c9e88edb031e37fc00d8ee3037607b46b488571d7e503416985c50922109c1f941ed99ce0e1a0c7c1bb0e523b6c771838d03ce3fe41f58d69086e094c29541799dca05e476d818f03da3b8c0dd8735160e05a453541ed9c863b8c0dd81e70c5a07b46b48857194e) (q (ReplayFast.packedGroup 6 0x11749748d3282c300dc84980d501bf3c1c0a58e2681ab00dc71480d51b96424c06f8d3700460a2206ad0931a6e035406fce3508a2029206ad0ad200a0f64723403781be0354030803725be373206fc0df1e0e117403080371c5638dc9748a7b1a71037e714836b00c2390427e907b0b0a1cd462e83b71d1e34dc0978e35084e11ac01a8be924ce13049ba8e4700720eb406f913119063fa46cb40dfa26a1c1c06f412f88b618fa06ac0611c824a6c6e540378e6a2812016c05d005a009401b8ea3025e3a8c22e80d51e0e052c74c412fa5be37aa06ad2e91aa902362088478806f0174016802501aa04bc01b808c829f11740b0408d8106228c22e847908224b7c086803517d23f0c2f085571bd900de097805d08ba0354046802d006e053c3ac85af07721f5c9e8911903ea088201bc12f00ba117406a802d006e053e26c8478826327149014037811a04c40168025025e017406a8f070b5e365422e83d9031e11e42088037114606940db91d317d2053c10185e113ee08ec4f983f8834b36749eb8e9a806f1044072857302a248942358be9190617840d780df0406088c4f98cb1006d063e1ec85af1b2a117423c8a0f156a10440c78a9300ca05740348ad5158208cc55181b118322aaa0c7caf711c6156490184251aad04c6097805d08ba0234080850f023e450c0c78f6f161211ec2af8a92825f0354012808d005a017475381311bca110c06a805d005a02340128ea70262020c0978103141d04be0418d4f0b5637940bf838d018604bc0a281130ab206dc7498c8f1de63a92098c1e9031e367c28181a527a207d409841a59b3e05fc1ec85031d4a119430c81b90872001445188e301c215cc1868986831f16bc080850f023e450ca0b800f06060bf4819879116122a4c2af8af682633a942328619126210e2072d1cd1929035606a805d08ba0094016813101ca11ec22e858f021a2fbc2158be90bc20cec0d28ded010a1864330855f2301039622e847b0b1e04342158be90bc2117419d81a51bda18642ab866111c6157c0728900826300b401280d51e0e0844014807b0296033c64a864d1d3611d48da40d5805a009402e808d1d4e03546f2813106763a942328619031e367c53e8c3e831f07a4081818e826307a400b8de5005205fc1c6833b1d4a45fc14686430b8a080c0da9233002a065c1428085063a0ba40f08447230601e46cf80e50262423456a40d5993a01ec0ff80e3070e022c752861900f6038c7498c9d070e3a9401480cf002e326488385e7038e3edc06a82030cc507fe03d85af020a0ee40bd8113023e420c6cf412f9412053408193a2811b00b402e808d004a3a8c9598eaa817713e427b848501750236097808d005a0174012845d1e0e06766078e94825f0094097808d005a017474f8e9308c213f4014819d1bca162c64793ff1d49067623084fd0339073e7e18ea4833b0f4464e838727723a92097c025005a02346a788571d25038e00b8f20811b0094071808d00ba00b4959814b08ba04ba071c02500ba023401680e2825f2b7c23d40e388ba4acc9748d50811b0234016805d004a3a7c0a58de50b1613f42158be924ce1784257826b06763a92046c02d00ba00942358d4f03d2329c10184a3190652146cf402d811a424c09780e300ba00b422e8f07181e3b22097d24f025d060e2c3858f1c1104be097802d01c601740c192df1c11060e01692b300b904be53d812e82df00bc84085f109760bca097c12f00ba4ac4016412f805a038c02e845d0b0e4ba46b940e3805a04bc02e845d02c20234016812f00ba4acc0f4845d08f603a42c785852126038c0d08e0b0c3218ec394917f039e0bd2097ce8f011b0174016808d010611740978161a5920432097c427149e109c22e907d084a11ec090c58709ad0236016808d00ba3c1c22e812108f211ec208858720fa3b32090c01b08ba321407d908708f503ee22e92e881df499ca198c82811b0174016808d01de41f420892d481df117478392b325d23572046c01b084e029421f8be924ce011c04640a5884e006c1f880a507dd02362608a3108d647342d8808d094606bc1d680df0e0e3ec40c2913516a1037e3ed80fb0fb1023601a8538808f499c26084bb17d228c423585b10772011c049811f0946199c09080d31ead011e93384bb17d228c401a91cd2656081c17985f8805b0234077808d00ba037c77580471d82215c6b5842d1d82118476e8e010b1613f400d8ceb19de149c248933725520fbc8c286170baa10ec6db802d1dd217dc2f38b0126e60442016c42d0052006c14c887702c208a453b90c9005a017a023c12f1c023b742148be9008e162c27e8ceb19de149c24880e309763ecc8c28f43219217740538db6825f380476e858b09fa020c52d84270a521ca48b58491036e474c25b92670b02044c7a1867f09a209140a440378e0e00da077d24f1d82215c8498d6a81bf02347758e8f1ad603bc6b5801b19d6109c2d880df03ca067473240dfa4ce13045f4803508d606fc653847704062dcc78a82e30946446c57081b1156902962ee91cd14620292046c12f02de023406f81831ade16bc5ff8c03094a42b431b8d1d086e18646d590231ad9060e0c1817f03ce129483c84510036496c2e285d510ae07fa0c1c2091d8a215c6b740dfa49e02360b7812f011a09740bf80df05fe) (ReplayFast.packedGroup 6 0x3bc91382c305221c5499c8e831c210b0e14882998e2a0432148c2f921723c1c03f92b326fa3b42144c45d0b0e4d4a135c5930e5a1a8212ec6d71ee22162122c617216908ce2358035098212f420d42219eba1ccc39591748427169c85141cb800642e469141a78e6a3f9a077c1cb076e03bc22f92e71e0e069c69190b91a99069e61580ef9e0e03bc2ca82131a8635346ab8035225a08747888d5502264a6c0d38244842703bc91385951e0e141474d40ef842608748968f070a3a088422e8587140a43b4315841101de04341968e9c8443088408691651d2d088610e846d1906048c6f442139e0e37b403f82210465072e1db81cb0b2a3c1c913949314763a6ca5282448397084c12e826b1a462ae46ac83b51e0e35345f991b5256610446a990290396034c38393e084d730ac12ecf07244e37b4129d0b91d3509168f98f1f1a3108ce7838e9b1b4609240db42219d12047c8238e9a840f415c04d41d58cb21d5c0d841c7836216cc129409d826632f40ea8c64801b48fc00b8303001a02749ec9136829718fc31d85c5086e40bc1f9405988a220fa026d2cb0bfa016402682b521bd01c6747807081c71dac7f740df87d610dc83d40d18e6a28fc67c40cfa81a321c169407180e2081c06f8e2880e3454c103807b01c608847838e9701ca00a400b8015091a0b447e180cf01a201c42f681b1220e1a5c2d781c727b2052c91f8fb7001a3c4c50a4221840e454c7508c9d00f6038c0148017002a12341688fc3019e034403885ed0362441c34b85af038e4f640a581f7247e3edc006817f1e260794586420781a2009422a912d00e20b4431381f7247e462c0d886450b5e052c899847516d1052e22a87550b5e17b4100937b255a23dc11091190a1a142c3fa87d50dee4af2098cf071d2903460a580d1040e45348a992ab0261081e012912d22a60344103912f24a108260da9136840f092c068c07101a21e4c0d8c69d225a1a6a068c0710bda03440d88ea7193a16c403d8029002e033c88381c71f6e40dc0bb817d077215920d8c02900f606c400b9107038e510c208807b0052033c89680710d3616c406885ed224e33847db83e5252205f42e287c503ee4e220d8d41300e1027e783809f1d9505560f2823c80e306c464681b100e2454c0aa41ff85d219220e7c5930b1a3bba0d8ce8f03623c1c156807102961e4c64a807b22a60e1c74b86db0cf906c60d880711c8a38a40e781ff1c8216b408280d10f26172c00b915d07ce38d42488331051e51a20ffc5cb218d07b63968a3f21a9073e03881b11c8a05fc397836b27c638a20d8c897039e06c408285ad01a2009403d915303da367c7509485202106c60e781e900e206c401291530bd23a7c6cf872d06bd06c6068807101fe009403d8e9f036205d20e7c07102fe0ab403d802904a2073a0f6c07b232106c63968b0706822ad20cec09b0622063e27f808723e642ec295809901360d8c16188210fd2479a0bdc3b1074a0aea0b7c5390815058607f817a80e3454c038415b85d23faa0a7cf071d9501c60238c8d029601c2098cf07033a3a5a038c04700e244b4424847508f1031e424925080e3011c0388cf719f63b9c7538ec5225a3bb420a85e7002e01ec01486db019e441c7a281c707ca2f7c7db85c5163601cc8888561036212345e3407181a244b403880c708aa16c447b83b9020a14347ca9476818f16c403884550eaa4d8c0ad40718b62034403880c707721d5c3ed87d70e0604c47508d9f0dda01ec7f4817c82630344896807b02fa044c09291ab0d76131425684f10822449c25a40c7821e031c7508d9f00f6423c84140c7821e01ec0bb8113096a3d8ca418ebe80e316c48968071077203fc3ab87d722320296100835080e305fc2d880d1225a18cc0528e290b9e3a9474981e50bce01ec08f80290e2605f40388445077e0f8c5af81d52752327481a40a58b62034403d811f00521c4c0be807108ea111438083e50922171433991110f820754279848d01f901762088700806f00b401b8d30808f00dc01680471c8a3c1c71d924f1a61011e02e802d006e39149598e4c806f00dc02e8047005a0ffc0638083029e04c42d5924f014a163c52d4131826205842138f23267e34e20b0c427267e347a098c1611e4604c20b0cdc70fe6347a063c037008e0174016845d018e424c06ac5df08f5031e01281a4814b490c6e34037814a00dc01683ff02c2492406380d5006a15420b0c0a5006e0974016805d008e11740128c0f1c5504c69218e2a814b04c402e8047006e00b41ff80a504123c1c69a8e831c6d04c602e802d07fe00dc0238131212603540639249014a00bc2a841318262006403d870f1e0e11746078e3682630edc05283b90b6210ac84e816f248638c471584fd0b0e04c2052cf072486389a023c037005a0ffc02e80471b96029469b808302c21d640128e2908a2030c8c28d97020639a443284df13d90586023805d005a0ffc01b80a5010634dc6e58e4109fa162c0b085c91c69058664781ed1c8d02966e591851b2e31741db829e808f00b401b83ff031e05840ff8e35084e006c052843f008d07fe69b900527a2391a0c7c02d1d1e05860128e2881ab10ec22288f6806f00b41ff805d004a00dc06a8161031e424c0d2d2df1b8d05860b0803701aa063e0c7924f1e0e11749748d34831f))))) (q (q (q (ReplayFast.packedGroup 6 0x314c3198275239a44b407784210e02124401a846b045a0f7c7cc829705a602fa14bd12105f507be1968035016608b4210912d03de020c0db945102260a0c8218dbd037e1034219847883df0a5c059822d0256169c0f74297816608b489682d50106474c0db820302260a5c1418331099e07946534331a4ba11740dd85331c210a5e059822d05aa020c8e98203006a11ac8969451097a103c33c884b0d720a5a16ac2d5065b0a0c21e84210c66449c06442d5816608b48d9812b040627d425e82d508e6144c14bc29703c6329a125c06101660cb419b90f90662018412580b3083e0d62198d2431a59092e19b80b300c20edc1258345066212f42849439006a0d0408e8f3b270e3602198c331068b44b41a2424b865a02cc030841f21f2092c79d8d72866f0d7c19680b300c20d8c896833686c73c1c0e48d6086bf42e4196435da24e35d21accf3b06dd0d469ee8d60868b47340774331866235fa1a0d12d1a5a0434198c3311e750cf61f393770a550cde78393551ac50cc620891fe865b018401280b300c244b49aa8d3e81f71a5c02340b38166018401280b3225a03ec1348f9900c103ee10b80fa85ab11bc01a84bd05aa320a07dc0b300c2410c74380fa864344b4169c69b01010a0e21091b484d3117c22e8e5483df11bc89691b321464fe421f826881f74d5472740b3a1f202ca05fc45f08ba3bea059c061016602fc0308421147102fe05f87f31e0e03ec76740bf8fe642e49aa8bdc816702cc0308421076e02fc78381ef0fe633349aa93871daa3b5c10e868f050631ea0f7c3b70166473410a81ef216a28dc169942b088218bc2cf8e7d0ebe0cdc64040bf816601841db81ef017e0c840868215280e524c0ec811317de0ba406d4321821a0b4e10a940703b250aca0d40bf8a1201fc09585a3210a0b4c8c790950432086c00e82bb0776468c05f924c85a701fc9c842c38c4e06ca0afc45505850326778912d1ddd02ce91380b300c2108489390f926aa3bd2059c7f300c302cc0648d330036032405980611a7234cc7838c851a6903260598061019238ac36f815f006a1094974845d1c5a4abc33b415f819202cc0af424d849a05ba148c255008d032605982d3052241e40648451076e3c1c62a802b80565272064c451006a18b41138fc3050e40cc04180c903621c6a148c0b30522493c169430183ee462a169c0b300c20b4c07d8e4a85a701840598f071c6e30bc05980611856393a0e5c105269502ce05982d303960bce7838d4c839702cc1699227039643e46aa41cb8396355a169d22700c202cc16982f30642043418083f700062c446b0432180c202cc1698321076e02cc87c8c0d06550c8619082f2865701fc1b49096864b3c1c6b04321876e0c0430c90e91e0e2fec23d8585094a18da179cf071ab90b4e0598061249e489c16981f31ae50b4e6ba8003217234a2129c451050d02ce913806101663c1c169825318563a6a129cc2b1e0e094c6f682f325be3aca179c7c7022604cc6d18fa108664ba2077c45508d603ba169cc2b1d590b0e3aa869105e503be28482bf0366188c2cf84bd1cfa4a1c24140b380c20edc05982c31e0e0b4c08680ef185615347428425270e3b62077cf07094a41f42088c2b1daa153423e8585042a03bc85a42d38b5a129410a9097216a041463742c3982e4ba2139c45f289d069e213827281674ce400d8035042a501c85c80b3146d03be30b863680c3018407781a705863c1c69a82d3185e34ea169cd1709fe44b469e858720f60d12161c4711e0e12ac69a41a781de01840d38d328533034c81b426b8922443a0d3cf071a6a069c99c8d3a834f0b0c69f406181de018416986df1e0e0a648968e3b18aa0edc13583ff0b62069c095877f10da0c941738a17062b1444188c01b235a432426483f0834f4f9c0d342d381de0184148cf07185638f20d3cc0f1c71018603080ef034e10949598e2d284a3ed46e341a780c203bc0afcc2b1c610186077851d0522109c99c8be900c244b404191d30cde0c42030c291084e00e4951926717d24ce416983b7239a3edc08984bb098212bc896806102f6069c0af81510512011c2c98af6851306c433687072619069e89691d30cde19fc02385930ade134452d406180c20a247298c4d034e4ba2169d42305230a44169842724ce020c11942d3a6720a44235851d0106128c18a845305a6109c5f4826983f209a218ac6970623011c3c981c685a711ac2518291010614742ef842717d2499c08882d3098e2822148c291267218cc34b846b006a473428e83b7008e1e4c2c9872d06220c5498c842717d2499c42581af09821aac35c817b0ec62f4c33d8d12862b11ac01a911b256a2bda188c51d0ed22f4c95b8b068597114c31381f9292e205c7ef82ca861707e4134936e859b114c312819f06150a466048c2b1cb109a633c8f43059903be14880ef1e0e489c18883b7212e0ed403f8bfb04d10c4616290e908f50c067838d6285ff0b1423d40efa44e03bc14890b905fe4ce46978f231af50bfe99c90b909664a8217acc0f1af10bce3139464849b1024126429198560a42168c84b0cf20b42169c45325190b4662490e4849b114c2eb82d081e303c4a4b41f383e6189c00d85db217a3d1c12690b082eb0ed403f811f02ea08648ca913d001e3892168d14706ed0b0e2c392a08523) (q (ReplayFast.packedGroup 6 0xa40f4802f003216142cc858f1d9a3b1c746877f1b52328c216801922c2021c2488fb307de171450b8639022638fa026c075007201c4086802f014631f402640a380ea3c1c05180388167285c12640a3a12638da046c039005e44b48498ec880eb489c017405180a21c22030d093007100be01c9093005e01d40a780611e0e00bc01c807d00e2043403a8e371d92305c0f48697011a0984736408d807201f40388e3703d23314283829f03ea042455a40758072028c017807d011a01c4162807481473c1c046802f007201f4038810d1c7a3b5404fc1e90099023622f802f007201f403882fe80eb09ac04f4061991a00e2017c0a3011a018403a804f005e3bd470486970521023603080e90072006409280b300c2013c0178e0f04e60232059c0a30b2a0184027802f04e611ea051d129007102360c1847a80eb01f401c406194f600e2026c59508f610cc21a804c805f00bc01c807d009e09a401c807d01a900be027822d0c6600e4017846b0d2e011c030845f08ba44bc70881e9083101860278633045a1a5c02385eb08f5013e73d8038809b00e400c8c8a807302cc0c9803905e6013c059819300720134030822d0c66048403a8d5308ba028c2c68047011a354c01a846917d219bc8988c83290a3462090c0b300c2070c027c0b30072064c0278d531aae0134030822d0c660c3c07d404f816600e40c9804f1aad028e03a80b30072064c9588d5280eb00e4059819300c208b48d98075044e355a03ac0b3009f018411691b30406117c17a40398072064c78380751e5a013c0518d5d08a2116413640a3832602cc783807500723cb45fd8bf7009e048416280a30b2604ac11a824b1ac900e6927803900ea11740c993391ae2048600d8075086a10cc0598061009a07a464540759e0e064c03a81211aba4a5423c412183263c1c03a92e7021a11ec2c38d5f009e164c6b2886f1a36038e81190ba80eb109c83e847b007316140278469084e102401c80b300c201340c9822d0c6600d499c926717d24a8c0909087098212ec3c980470bda19bc33683ad00ea320c0ab8fb70e0e0a243ea84f90dc6038a027c04f08be099a027c2e704ce0c0418580b300c23c1c02681e9032611e48bf84110b8a013c6af8587252e3572027c04d016601840f4917f0c3218ec36684790822064c7838bf917ea0a2c6ae9375009e1cac6a283d507a61a9441390091a3643147af82948617109c83e93390166018402682e7032608b431990870f2603ea180c2e701660184783804d03d2064c1808d25058a163c6ae81cf1abd0c0613380b300c208b404191d304060bd60268479082228445f44267832602cc0308f071ac60b9c116804d0c664ce41338d7a85cf064c23d845f08ba43a499c8d7a852b02cc030804d03d208ec30289f2849b15fc2be85110499099e2c680fa832701340598061045a3c1c0c98267244a07a40df92e9194e010c22c845d040600742248e9684cf0134059806103d2064c116846b037e10949748ca7086611741018c832366128c089840d1b41093628983108327064c05980611e0e013411681bf084a07a49748ca7008610cc22c845d0406007403c80750226020c09591311fa1092e436831505cd073e252845108de142464091db0e52185c31d419388d610940598061037e013411686332672109c9338be90982073c9518039003628c412591e90cf219fc0238b2904ce3ec40c9424b81660184116842724ce006c2358035094614e20e7c6970d6e011c594879316e63c543c782db05c6064a0e1c22d0c3902fe004943e809b02fc02683251e0e02fc02680b3064e353208ec37f224a44da026c0b300c23c1c05f804d084a0d1c61593d11da9013689680bf009a212408e808d20d1013608e9069221e006c229912d0166018478380bf04ea070c66a8339099211bc8b382bf21ea36b4323801d0099070e08e8aa920d1047605f80b31e0e44b474d8577236903ce28a81b2817f02cc05f827501e6355400d8c8504ea02fc079811d1af2117417a8d72823b02fc13a80f301664ce46aa40f388d600d408e80f3292d047623591cd01660184116811d1aa207bc94f81c2823b02cc8968d5708be04746078d52823b02cc01a912d023a355a0d7c10913d9049621392670976114c01a846b049a0fc205fc0b300c208b42358035017e3f0c11390330106128c3ef92b5025204949e88fef062e0f64789830521f617d40d888031ecd02fe05f924f016601840d7822d0d2e092c139802d039e11ea125d339017f06bc0598061045a109405f822723663ac418091c8817f06bc0598425017d06be60481ae81e748fc00d80f3052906be0d780b3225a1094125411d823a46d20d7c46701660184896822d006a4fe48d9811d035e444c101884b236a329c0f28e67255e0c2a180c22d195a3ac42c6802c85ab02149da424ba55611e205fd1b51d6d02ce05f8a471e0e02cc12580bf06a1048609084b31ae102ce05f8a47016502fe8969355017e0b5410b843d1af50b5620f912d017e4d541ae4283a47e42f40e18375226507be3138300817f02fc89681ef10923e620f7c217017e3c1c210912d0506449c76540ef83ee48fc85e913706fe32e41ba8b0e817f07bc059863304ea44b48e6846b017e079407782d508ba3e6216ac1bb04fe0a5e0e18c2906a502fe0f780b3045a) (ReplayFast.packedGroup 6 0xa400a8085217a088c1088381045a4b041b580710242013c53b8157021202a41ca9183052216941454037811a00dc247c1e9052d00de01481e303ca0a541b5817f185221cc65c8017217a482400a8203011e4af401b447d88fa06ca245c44d0c4618943208f24890f0ae415380d724710bc62d682f089071afc35585d31ced11fe061809888fb120c2bc847b8a261c7c0d9446d88da03a223cc7690d2629aa23bc857062d11d630c81eb1e5d11ce12c914688db03bc73d812488d3109c2ad40a78d52029a009c2f72876004a233d04d21e511861c383f7062d117e03e8325000607ba078c46b17d603c4a03445d80fa07bc1fb80c688b70d641fb855a88b3044c24c41af810606ba225c3330a8a0422224d43504c110a60418428861b099c953822881c30c9495381ee81bb038406e830d022643440aa444383ea0a7c084843d8d2e2ad20c7c18f232510d6507834b14d510be7fd809e885709cc0468c7900e910a60bf8111071a280c80989ec884b030c1ca814c86cb1cd40a5415b82b60d92210d12d04cd07fe0ff817e883f01841928063011a301403a4419885e13e2209c72d013d07b60f481ec881b45742ad440b8e0e13e2204c11107922b52200c38d0e6a0c7a1fcc72f0e6a0a421f5c07100c10f76038827287b71f8c1ed41f1a0f607c21edc451233a0f64314840687b3143c0d940a9815229cc1ec8a8c848f091c0d943d982862a4212dcb5904b62e4a07ed4a301f907c60f8817e87af05fc1dfc38d02a90c460f5817e839b01c413640f38c4e073407983ba82eb1bf418840f581ea05d214fc211053d0eee0fb8b1286571acc19541278aa6049a053c6bd014d0ee6288865e86ef114c1bb43b5892e304a0cbc197224a066a1b9c273191e402427f80ee83930c940e4826c8587145416142b5856a17e49094039807215ea016c02d06e50ebe0168c14875300b45d443a7805a0e9a1d2c02d18a10e8e0168bfc873f00b45ff438b805a33b21c3c02d1dd10dee0168c0286e300b4610436f805a33ba1b5c02d19c105fe016817e86d300b46724363805a337a1afc02d19b50d760168cba86b300b47014353805a33c21a8c02d186d0d1e0168c3a868b00b467d4341805a33ca19bc02d19cd0cc60168c3c865b00b42ce4325805a35aa18bc02d1d810c560168ee2861f00b4775430b805a3802180c02d1c890bfe0168e2885eb00b472342f3805a3902173c02d18b50b160168c5c852f00b476e4295805a3372148c02d1dc10a2e0168eda851300b47734275805a37fa139c02d1ad109b60168d4e84d700b464b4269805a326a133c02d1d4509860168e9284af00b474f4255805a3a82126c02d1d4d092e0168de4848700b464c4235805a3272114c02d1d4908260168ee483df00b46b641c3805a3b7a0d2c02d1dd9064e0168e42830700b46e5416d805a38120abc02d1bf9053e0168d9e827b00b46db4131805a36e2092c02d1b6904860168db2821b00b46dd40ef805a3472074c02d1b4d03960168d9681ab00b476140c9805a3afa063c02d1ab502f60168ebc816f00b471a40a3805a32fa04fc02d1d8902360168d6680eb00b46b74063805a349a030c02d1a6d01360168c0080733d642bc402f805a01c46e5402d809a00b48968633007201f4017841f00c63c1c0308fb51d9639ec96f80c880c30134016912d007201f4783854d00ea11ac0304075809a00b4896802f1e0e153420f80c7005a11543198275225a11bc12c85091a82095a031c03900e200b4896810d24a2117473d8e10805f00e403e8071009a00b4896802f1bda3c1c74d802d225a00bc01c92df1cf63aca026c45f24a23c1c01c802f01ca01342158062809b00e403e807108be01d417f804c80eb00e403e8071021a3c1c0179481042e00b2031d26717d2130401c8017005a44b485e8f4301dd01860168283005a18cc13a829703dd00de104823e805b00e4156802d005e00e401b822d00e23c1c6f58e991cf64b7c7584037807200b40178242805b018403a8039045a01c40468e7b067600dc01c808d1cf600bc03a822d0d2e3acc031802c806f00e40468e7b006e01d4116865d08be1a5c97a802c811b00dc01780751e0e023474d8471007200a478381e9005e4b7c74b809f08f611f41cc84351d3a18e474686111b3a08ec40a9024813f00e4014802f1e0e4b7c74b8017045a01c41628599009a3a7474685390279023603a8037045a197434b861908be3c1c0f4802f236a11ec31d825522fe16143948e9d0c22180c3308413048100de0178075007208b4038808d006e37b2046c03900ea08b4038810d1cf60cea01bc02f007201d41168071021a39ec6f4865d061e1a5c01b4075805e00e403a8e7b085601f4a2181a51c5901d6783802f02da00e2030c2ad0071013e00b821f10e602da026c131005f00bc01c807500e20cec02780751e0e0184017804d007201c489682c51c76511c23d4061807239ec783808d009b00e403a8071005e013419d40498e520122026c0391cf600e403a8071005e0cec01c807500e20434026809f1e0e01842168cc5005203a401793b301460adc099822914ee3f6c05e93d88147028c01c807500e20434026809f1e0e0184216802f08e200a40f48da9073211ec76684350b4a1dfc31c85c5218240ac50b40a3807201d4038810d009a027c7838061085a))) (q (ReplayFast.packedGroup 6 0x9c02880b5a7a205fa028c02727b6044c1138051225a0ab403e82ff04ce07a4038824b060e0e342998fef0b0a0ba4200831f04ae1ca42a580e7020d009e068802700fa01c408880f9004e01f403880d1020e05fc05a8051005207fc10b82b7055a099c101828c83ff034405a80f9004e05fc1c6807d00e2041c287805103fe0ab48bb817f071a07941e481b1074107fe0f28229047a080c85e826704a203ea07cc02700fa01c406881070a1e014412582ad042e45dc190816c804f034405a805103fe040c04782ad004e040c03e807114e2085c103918506e203e2103ca7100fa01c419b80f8804f01f403882ad004e0f3c183834706b22fbc10b827f010e09d42e285032882460407583e71b56186c08b849509363f72047c103029e08a411a807d00e2092c1218029230a095410b82670c3207a431c85c5002e07d44398bd703360054904828f065e023c7fa8fe283ff034402881ff00fa01c411a829f021107fe03e80d100e20ab4313829281f307e465c86270052005c149887318520054904848304ee023c1e340d1816a03440bf81e501f20ab401d81ff006e42f40fb828300d627ea0ffc1e5092e07c60fb8ab282df431c308912681f302d4068817f00fa01c4028803b049608a41c6801702de00dc07c8285037b07940aa8241040606d485e8199267a099a0b7c07d00e2092c1c6830d022b42f4101815481f303440bf80b500a201f4038824b071a079418e82e906461ca42a585850a66044c2d5859f273e093412a8115029d034602880d101f208d414f814e81f302d403e807100760ab40b7803701f205bc01d803701a20ab4960803b27423d8c236416f855a01f46c982fb0361034605a807d00e200ec06882ad02de00dc22a87610a9e152c27d876100fa07e46c98dab03621f3ca2b416f876a03e60d581f915fd034603e8071016a0144014824b045203e412a846f02de099c0f481b90e5206f42a585850b4203420dec229007600dc73d84ff033b323c130416f8076014407c8255010e189c10b81f908ce00da07cc051010e01f40389183049503461cc824c816b01f405a805105fe0ab4038803b01a2085c01b81111cf6125c00b81f728da0ea457540d180fa014417f802f0076064c068807d0326014417f82ad01f20394287917706420ffa07cc07d230a00ba05ac07d00a20bfc156802f016a064c07c8357230a039207cc07d005e00ec068d3a1006d02d603e805105fe0ab431381f90076085c8f6803701a20392053c497040e431a028c0a700a2006403e807100520cec9e8822727b632247f78015060a1aec04940b18616162c18a40a78032424c21683ef088210fc21d8fb3221e01f403882930052006400a842d0a0e171434b803b006e02c49b9809102fe064405a90c90606029c03480f8816b0d0423a836e816301f40388029002a171434b8293183205bc5718af325962c041d483fb01aa0af418b40518a0e00a403e910f016a1a5c21680cd201602c427884f500a21e4c2d28046816b067409a93da816302c405a82b905620a9400c83f3037a48320cec07d00e20cea0bbc1f7022227ea01bc0370385051e03e851d009a04ec0a3813d1f2e461485d8267062a0ba499c901f08c1051e03e851d009a030c10a813b244e0e1c1fb8317006a501c15b8113062a162c0a3410b90ae0982070d0f9064e0bfa054c00301a9017613a800304110136026826d00ba00940e48063011b489c22f405d80ba09cc026826d011a02a41ce40d381a605f40bb83b1021d034604384ff092e464c295819d1b5502a68aa91fe80bb0234026826d092e0174046804d04da44b405480d1217211ac27e855306f60e7c9338be9097613041f0807501c2320c25181131f4203ba070c5b10446087c81a9195075a1c1c9038d05223d03461ce826c8153125c27e8b5b00c5013602683270649013604680a904e613f4319810b009a034403f80630b1607c422f40d1809a042c046863301520184041842b0f2603ec2d8811f0c660dec1cf8471044e40cc80f8c830026002400e803100660bf4063808b02fe41c48ca80cf01a21c1c2088491227213ca026c10b011a02a413980ef03fe018431984fd009a0e8c8418dab022e0ba480f81ef01c21864a2081b907aa0f4c11041ff810e01fc8c18062821702a4139808d09fa08940bf907b0b1201d42c5806306f60e7c0ff80ef0216047c06382c70535089604680a904e613f411280ef03ff3e846d5811305d206dc0ff429b991e07ba112c08d015209cc27e82f7021607fe0638c8f203e07ba085c08d015209cc27e81b70eda047c0f78063084e038e2328e2081530e7c054933901c6018406381ef011a0c9c192861903d24dd431d90d502fe01d464785a509fe148408580ef010621442258a248217154c9ba837302fd038e9d7845c8153023491380a901c603ba054d12d00c2023428a8e8d083e01d4085822703fe3fba042c497049900de01b82f300fa0232027c65d0aa616441124037845a1974046804f0c66186401b801700520dac156807104ae055c2168015010a02a431c82030b8a43041f98443087612440bf807901320e340898ca3029102a621680170c7208ec2e281b50535013e0468037052e02a40fc8cb9217a013c81040a9845a42f4101807102fe0efc0ab4037806e023424781e303ca32e40bf804f802e) (q (ReplayFast.packedGroup 6 0x40e20b912681db11bc07640f5810243e40d840ed8b1211ac0648471041214743c981a101da03d4647831481eb11ac06480f501b903b62c4851d0f26068406e846b019211c410483af0a3e03b418a80f590ae43e40c940ed866e4dd40f681bb01ea064a06ec3dd00fa09ca06dc46f057d028e1be8076813b075432a40938d7e4a3a015c7930b221dc434540278e0e0ef2006c0a3012600ac09d809d055a023c8498037004e124400680db031e04f206dc02b00fa04ec04e82ad011e028c0499093006e009c24880db01ca13fc8f99161027e149a06dc02b00fa024c04e813b055a023c84980370146036c006817f03d2110a06dc34106de01ac1b8861907a2118c8c440a3827600ac04e82ad011e424c0498037004e124403e80a306820dbc16281e925da45ac1a283370b4a04cca1640a38056003414f817e813b00ac09d8c8d013a04ec0158c8d011e009c24880a3239a4f1438040a3805600340bf8027094e127c09d8c8d011e08442488a9f1ced024e00680b4811b101c228862907b100ae049802b0119024e0158325009a00340bf813b00c200940478451010607a40498075072a12940e78273275a4d7412083a50226080c0da850f020639a49cd833513f9024e015813b004a023c006817f009a1d6422884a5248e32041d2402ba25a0134006817f21f200ac6c9827f06f60e7c24185d919961a6a015c00d02fe013413f8491009a12942e2813b07ce023a006c00d0146024c030813b0056023c745845e8147003404990f900c1024e09d802b011e08b41c68115004900ae006839f06f6024c026845120f200aa049c01b060e024c22f910f0bb607f40cb4093801a0134588800d00c20e3409d83250d2e01840f3801b047a080c04181ef1066474c2fe91b1018d003609d80270126036c006838d022901ae8e680a2801b01f406e82c5002e084401483070276424c0478283247e189c85e81f7002a11ac1ba806b016e09f40068415020e42449af831881bb009c09d80db855a12940474093805201f4183813b01263f0c04e8c8d0d2e064204ec017005202740134093802e00a403e8027060e024c0f1819701b6176c0f281eb0601027604782ad03ee036a049c13b002e009c248807d01260bcc8b581931cf602dc7b1808f191a10b41b2830081270c1c09d8111002e009c248838d0126027455792ff01ba023c15683e70b8a0dfa06ec13b00fa0c1c1c68aaf07921e4c646833b01f5027604e8c8d004e124403e813b067600dc78280fa813b04ec04e4093871a0c1c09d81110126005c0138491005201f455792ff01da03740ca841107d21c040474093871a009c183813b0126027604781f70559024e2378017042200a421684a1013a005404982a505620ae409a80cd0c96083c90640dd88de00a403e80ed00be294c06e903c81db11bc0da82db046e03b41e14155882a1c02076c20301b9036e1278014811f023c136824b01860344248847f000200fc06d8229037e03b207ec2e901f903b610f82fe811f092c03e82ff01a2023c31980f907ae005c01482350486080461480150912082c95e827e811f092c06d822901a21244076817f00fa0bfc13381e901b608d422181f5011e10f2076c07d05fe005c014838d037a0b5400a40db81da4f6c12580ed00fa0bfc9e8817f071a044c0aa820301b6053c099833a81b73fc406d40ed84da489c17f80830eda042a06ec13700f103460ff82ff01a2014412540d183fe0bfc10380dd01da09541b3817f2012053c06881e904ce085c11040d183fe034417f4221844213fc12b4207840e09dc0bf4207849a492412b80ed04aa07fc10382290276037417f9009029e13fc6d5822104ce07a416c81b884ef07fc17f81e501a30374068420781ba07fc17f802704da045e7e9842081bb07fc17f802704da03b412a82032366042a002c5032882001406e40ed83fe0bfc013826d040e099c0f4826904d603b40a7850304ee095c22b828d02fe4f4411484650c3206e48bf90c308724314366872b022e0f541e98fdc851b0bfc183830d044e0a1c7f790db1906042a13bc1ff05fe099c13b817f010e36ac174901f045206e464780dd04c109de0ff82ff00a2092c2d68dbf0e5206e49e8822881db07fc17f820704ce0144125811f01da505c08085ad001e152c8198729037208a2076c2670aa608d4121825708ae31e412680fb0b62047c113862d2066407c533803100660bf40769420840f07fc17f802704da08940df81ff05fe081c1258277029e4b040bf81e5023e4434641427783fe0bfc013810b04d908962818221a4b248fa103c1ff00a20bfa0ffc1ff040e092c10fc0030441081e103814f03fe01fc87c82670c3208940bf81eb043e51041fe80051116098422c9180844b07fc87c82670c3201fc103814f04864ebc12a84650a06089412b8105110610e2112c50308ca186464784492185081e0ff8207044343e4133420780061864125807f040e087e9be8254840f3a241308b39266e095a0ffd22704510146013805103c607a40f2842104ce05fc6148cb90c4e4dcc09d822d010609b411a824310ae09842358035036e044c0ff9113257a4fe420784c3083507fe3139373029e462c8f9825681f343ac1334051804e09b409d822d0106030c07c91d304c2008c028803e81f3080c068c23b00a3009c0df826c804f) (ReplayFast.packedGroup 6 0x9b42288061064a07a40068063013609cc0598619017e4674077944107a2031c31d87291b7e00140bf40bf817e0132059c0cb0142013401280b281970284192804d01360284006827300c6072422890ad01de032c0f78619042a0034031807f23a6031c1e89440819701fc0b840bf801a16b403140b3894a09b204dc0590135028604d804d016616bc22a875526c6028419381f7050609b40c5846b244a2da2059d12d06f6016403a832b064e0b4a050c04d08aa0dec1cf848305e102760ed8f3681370034031409980b2026499c91ff22aa023a04cc0590ab6003404c808f2446449a04cc0590ab61474006803b06ba01ac23790f9059602dc06184288117028408d406794b61e5c536405980ce02cc04580592706026404e8379247d02660128267049a08a404c82fe80cf02cc28e808b2706454c026809d00b211bc99c80670a261c7c872809b01aa02dc09f81b9062d019e045809d0772169c02c837900ce04ac3c5837d03c211040ba86708167027437c8059011611bc05980bf0a12476c38f878b1b4a0024228850908de476c033805907721294640847307ea072c83f40bf8166454c026938326720bcc42b80bc814711ec05140b3813a0164045812b016600d46d2878b0a26084a059c0b3017e4e0c17940bf817e022c8a98fbd095e4e0c17a80b705fe016c62b40bf80ce4ebc1f540b380b2022c04e83790166168c284822d013a1dbc02c808b042e009412682610452099c231861903d218ec394872f02fe09ec84540b3845a282c12b409d80b24e0c0d8812b0b4e15f487f8a17285a4e0c1dc8067013a144c226817501660bfa04ec08b0256169c2be90ff0a26113450b942d27060ee4033809d02ea08a4059c0b30049027650685a721fe144c095857d0772285c03381752706016404e85a721fe04ac50b8067089a50b4059c53121c102760128257049a099c04cc72d0371019e02c808b02560aa435e878b141a0a542d383a721fe285c22680be80b3019c059805900e30edc523824280b302cc02c809900e21334033812b0b5250b48a9846f252201fc04e40b38166016404c8067090a085c25640b3825616a4a16846f00b2026403884cd0d5e4a4403f80670922454c91280b30e020bfa059c05900e202cc12c915300ce489402684910e02042a059c12b0b5250b42378059013201c426686af252201fc0339153013b00940cb4071897a0262033c059094a016404c808b095212f48a9804d090a04ac2d4942d08de01c4059877b0f0605d486486c30882170c1f185fd0546192a02cc099025616a4a16808b22a611bc033910f077212f49c1869700b2013403880b30ef643242c084d5013a11dc180409d8136035405b861903d23fe431d8381202d026e802885705e901c61a9900506b90166033812b0b520ee400d910f285a11bc2848059202a496c8ed817f0ef617148648617199e33aa033d38300ce00940684067813604ac2d4942d168a00c485e903500ce01c204dd153231e01fc0688025250e013404e809b0529027609585a9285a0274237843f025a026425f84bd22a650fc06590350e0e106204ed18f00fe034401283b9025616a4a16846f01b60b0c313809d0775026609585a9285a11bc8d086710af610fc27d85130a224e0c04c80bf235a0344012809d01e502fe045915308de0a040268353052a026c01a835d191e3f8c0798cea81371b04155808b03be39e400d835d0206090a04cc5a9025611bc2bd8511234202fc04c86af03be006c25640998132022c09585a923424e0c05f9153287e080c237857b0a22144c21f8671285a026c04e802501a6099c86c84ad03d21bac11d81b525b5034e86490f526720f8c2e1409d84024af404e409b840605fc0f28ca70099026609585a923424e0c8a9804d092211bc2bd84fb087e47dc3c9813b0aa60bcc07291930a560cb4422880b013205fc39a80f30601026618380870132026c062931c817f16a4095846f0afa1e0c33891a123ee50b48a980bf06c2078205fc031006600d4033804d01a6063415d408b822a04ac23793ef1e3a022c2d4818e811702fc11393911f92400c0fa9153009a44b40f1812b0c5a00d400e800f22ca11bc0ce85151f8e05a42bd84af0c7a17840dd808b083a02da045c17f006a00740458405085d06ee2018043037e02da0ced00303ea3c74095901f27de04542378f130b4e02ca0c6c3b710ae0d7208ac0bf225a45940128fc9006a098417f9153022902fe7e4803522ca454c0c68025017e065e136810b05fd06460d8926d160d02fe78e812b0b4e50b41dc850903a211440c8820d017d06462378509094a16e480e86e124b5063e3bf80b2800f02dc07283d1000d04fe209831680eb01d4006806d02d904e68e685d11e860ad42fc86b719060abc1bb8138826f15141bc870481db089c7e18077006248a48fe813881471e2c09b80a2802b005423780ed026b111c238939701f501c615282a3053101be0ce822880db01f40384015a1f211ac237813500da005459a819280db03242c5855a802b11bc09a801504ea215c006401588de04d428e846b225a16142c581ab03ee42f491f832700de01b488c808f161a123400a80170206013209ad0f908d604d409f832704c104fe038846b07be0e7209ad0f9026a1474038804d0206038209ac51d21f201c408ac8570099)))) (q (q (ReplayFast.packedGroup 6 0x2ef2012c003004904ae00192728237000c7d1411580063e92041c0030105042e00183008207000c0d840fd80060bfa079c00305e903c600182f281df000c17340e580060b1206fc0030d2d031600181928183000c0c140b78006039203ec0030791018600183ca80bb000c1e24057800602da022c00303a500f64f88a41007a286a010c0030d29007e00182a3055e0f2a001c00305f2000c00f83410655007e001807d009a4014035832a802b0ebc14585030241000e0018015244e116a00ac003002a43e4185401580060cc403e804d215e023c0bc84bb042a187a001c0150006007c9138130803f000c11683b7004244b41a09185041211bc00f933908a60afc11683b703fa006c887946d0c8e43d2010d227000601f4026838702360114010807d1b360132022c003070e4ce48c2805c8007005432e8003008a015c0608061027903062138be9002a05e411984bb267211ac081822d076e114c16690e5027215b4123865104be1fd2030c057008a4ce400191850629015e001822d076e005400f90f9062a04f49cc8a86808b1974001812a804f282407989ec803f005400f808f004e47fc2088f3b21f204fc09e83e50b8a0714a2d807d009a07ec82a8194804f023c913845b21f2009a00fd227011e43e400f915d1e7610448ff80218042116a00fd22708de0054230830b027a47fc240841107ca171400f8215272e4cec51b401f80fa01340fd9055184d005600f949302fe005403e804d008a44b4509808f027e015c0898133215e0c3c1e6831480af01148968a13003e023c09f807d009a08747888c83003a48948524045a926425c03e804d003e023c022922508b6009c1f280c3214a171400081fd04563a42022c01f011e524c03e804d02fe43e4022813f01860e4488290af00ae05140a681130f8e49d200fccd301821144287949302fe0854143806108d600d464180f107b20adc08980450c2e007c17583cd06150186060850f08a20a1c10a949302fe018487c8461048a0baa060c1f329260054060858503421c140998cbd06f240cc00781111fd90306a49817f002a031406080df0521030600a9493018203143b4949302fe005407e839107f207aca37814905d2044c65e85b304b50316096830a8183524c00a876902fe03bc062830f052e1cc406040ef802a16140d0846f01dd031600a810b018a16ca085c015292605fc1fc8a5e81fb037c0ab40c1822221442d981a115f102c66cd809e8153136c8374061802a01840d2409d8a760272022c01502da01140d2407f9cc601fc3d287a1173501fe5ce87a717c101861fb809e80af042c14b404580060c3a010c0a908c1007e02e8314802b00542d5801f00fe047c08085ba803f00542d5807d0042023c25284870042023c00a801f0ea21d1411683b7008a109c878856d20822fa2022c05700fa013408a80150a1e0084129808e8043015c010813e804f1184001915d01a9008603e804d08460f942e2807d183a013200fc057002a143c03e804d0182023c013868f016204fc06190af003e11842498144803f01f40268f3101860f3c02b80150b5642bc211838b070e0c541f290a50e02011407585cd0b8e008400f8491092a070435283ab10360e140bf402780ae005428780c1011e16ac030813f004e01f4026842301860f9485287010b8a00042488e910756152c022828502fe06d40ca8313093203f407386b514fd04fe03e804d215e0c2a030c0150a1e0304047805700c2103418540c1894a11448bc406180ae01f4026948f215e0c5a02bc15f002b01f4026805701821a3c348813f00b201fc74483c10b6201840bf8015195a0e1c88a8316827f0304348805700fa013404790af027e0a5a058c6910d1e04cc058848108c104ae87c84608183030409590f9052d04ae02b812b027f023c03e8137a20a0132095c0c100ae08b41db807d00fe047c74483c10b620864912909d02fa465410d826f03fa0a5c89382668183015c66980c0823742bc04740c1811e01f406040b180fa016409985a5011e29349128f3a80af02c408d922700ad046e11683b700fe047c1e085b1043242740be9195043609bc13880770036061c21d83f509c60fc202bc11b016243e4095842702f2130402b830b06b2055c9ba949302fd015e02b812d828e0a5a02bcbe9006a11ac11683b700fa013402e810b0b163c7c0898c832932086c7ab870700ad04ae03e81150099046e23785152672525c03e804d00b20452058c07d009a1a3c34880b100b24ce408ac45b08c2000c6cd80d48163524c0bf868f0162005402e810b26ea4a6c1ac410b82ae000c0e140158d1e01f4026807f023e3a241e085b102fa00540e190050179005600a84fd26ea082200ac11f00fe086411683b726ea41ec1a0801523c24652058c6910d1e0a5c6698387062a119423080b102f250cc240410380d60fdc1a040f38286280a077c13300ee087409b40d38e621cb473240cb80b2031e2a2948b10a10316099846f21ad0306857804c817f0f3c55b84231ff2329c2e685c70e020d6c10280eb092a40b435280c5018102ce0ad83668143109c2fa8601232a102a04dc0531a25018e22982010bb6443c0cf865880c3047c0b0404d809a003403185ad00c207bc02680cb014200941368451001a018c04d82730166467416780ee80c3013406580a1004a) (q (ReplayFast.packedGroup 6 0x17c082803b00ce29b452d8a6b0f3e0d0c522402b8df601bc0078005089a1704318807101461d3408285ed06a60da40158c3881471bec22685c10c6201c4223800f000a1e4c01c822f0eca028c36c802109e61a9c0b1807c80e300e42a384a500e239f2051c631088e01bc00780050f2600e411787650db20084353807d023619d402e8163054a481a037c03900b2020c01c800f000a1e4c010859f0a120164237805f08a200ec83e80d70146135432d400f80de00e4012808f08a200143c9862d04ca003a060ca2d0f361e7c3cb8a2914460a74515406f80b200143c9800f8206038a002c039018a0014007816d00b242b40238289021a0b3c010400f8072003c02c806f01f502860508129279101be00284510182003e00280c500be00ec04c812f0ab5001601c802500be001c01c800500de10ec047818303d2505c00791310406031a002c05f000e023c0a7800500b2095408b90830132080c0898c8304c101be07e824c800b00e40c182290c32053c047805904aa140c1358269000e1474a208501057a06e41ea83d30e221b340378005268903f604780590072030407d40c5818a017c09d803a818b049c09d808f094a114401c813101fa031407d40fd84ca167c6408c6f0eb203f2098c05f024e04ec04780b1025f00e48e99339084e15b4023900f17d1049e01c8024821707a47fc40e390a63dbc80f409f804a016a02fc039004a016c2288019094a03b41f740398072017c2d5810280bf017c071809f00d9038e02f8331001a017c04fc09900d501d602789f880bf017c285850d007217b4071834900be143c28683ba80bf00e42f680e300ea017c252845500b601b40d9846b001a156c248815480bf00e42f680e308aa06cc03a84a5092211ac881805e80eb00e48bb81028073364c01c868480bf016c04c826080731d54003803900ea050c02780990482027c11d802d006a11ac1018059226201e41449485021900e6003810b024e00e40bf838f0eb61d540978b4d1e92013c5914039a25a1d5422a800d00be30e4198827504ca142401c84b908e504be0bf8007071e44b408587550e9204bc3538a450f12016401d412f800e05fc0f2810b024e44b43aa874100fa145c02c864f010215b404c80c882171d5429e810b0b5a01d403e802d0076280a085c2170a6e443c04041078352011207ec191020d03160628286804719d401140f3827e0b7470f40f185b60112077c1ad05c60112041c025011d013602c846f13da04e4501403b8076020a022c03b008900be017804c80ab015402640ed885a0132066c0cd009901b6036804c803300640264017802e013203dc07b009900a6014804c814311c405040bf817e001a04dc793013500ae2a9802a81cb00940c340e38882122a070c44b0221018e53a806281bb40b400340d788de11f201cc46f0071031e65380068147028c27740c5888a03b2060c47102c902de0d58006813b11ac2a8409990ae001a048c46f0b05023623892d880ef11bc23d405f80b2037202dc161011d015e02c813317dd013e0df8006805f00a402f402385b60182009c00d0615002e8d7931900ed001e009800701e204dc0054013807600340174007802602dc026800b004a013c02d805722d2030402c80c5004644b407980ef079e0ff4075800718ae4b3c30d900707ca12c42f786d30301013e0058025002602dc02782250189013e235800b004a115413281310cf24fe2009c00b004a143c8b9804d00160094896805b00ae45a40608059023e10c4a0b8101018a446424685ad151d002e00580e10215002e02780c1002602dc319800b01e601640628179005e037c07d8793200a1dc4128805702fe11ac0ad80ff26322c22009c00b009e030402c80c5002603c4046810b18f203ea046c0fd0026002c06c80f3009e030402c80c502f2420c089900500ae11ac2138c8305a22fa2009c04f0182002c07981790026401402b4013a49e03f2005c0fd009e030402c80c501ca0edc00980f10132114423894170202143c1ed808d07b2002c04883f50a9e18a404e4013809e030402c80c50026026616780b68027013c0608059018a44b40858179023e026402b8227002605fc1888735025d026602780c1023e508a027c0fd009e44b40858195001a00ec09d809901064254063800d01e204ec01d8083018605f405b810901ae0b748f99053291a42ec0a084ff029a09742944099832a03c4006803b018a162c8c280b70326015c2138be9018a13f4896810b08e2056c294866f0e5a011a027c0fd009e00340ca80f1027600ec04180f31b36026402b80c5084e13f4071404f81fa03cc0ca800d0276037c6cd80572672031407d87930b66013a0cac195018a11440cb9185016e143c14341978276003401d80831b36015c0d391d2832b064c63480568327366c0064191826611bc2a281d700ed063e87e804c827319d409c418d806a11ac979418b81fa01b442b804c830f0954012818301a2095c12684910a49060e01282668007000c0c840078006001a07dc00301f505f600181ae82f3000c1f5417580063e420b8c0030811058600181cc805f000c017415f8006071a023c003008d056e00184a2805b000c016405b8006016a0a4c00305ad051e0018f4a8287000c528413f800616d209ec0030d3504e6001903c8263000c8d9412d8006) (ReplayFast.packedGroup 6 0x23ca17843302b1019e00c80ed1e66114c1f884a101b6376202fc005001a055c014805d08de00bc03c8203000e015c1c4838f0f2600b405b83311872154c02f879d0f4e14a42968433086e125c33290d5011e0d64009801901da188202fc00517c22d945858b2102120ccc06c8b8302321fc440f82ef23b21c2c7e08be680af00a4003805d001a11bc05b803da04201e2015c00b0f2600ac01e815d00bd00f6005802b00d2001c3c9803d02a2040c297403d80ba002c015803b005f0014089800d02ae47cc02b402b8f2600ac0178f6f203e1e4c0178681005500be002802b000e002c3c9846f00b200bc896803b0052003401b81ab1b4a01e401e820308a608ec0b7808e805f00ac02c808308de1bdc005803b005200640768da503be00bc06682e520e100ae0158059010a019c04880a5844e04b2048c0590016024401d800c812300143c9802102ae0c2c3968109160d0216002805908de001c005912d007600a40068037035601e4101836702fe08f41c0806702122fbc85d82e90149019e28a870509a2024202dc0050f260204072402b8f2600ac08188528057002c3c9805b005601740338169020601c2033c005000e019c0bf8185071e2b1c56b831b0e5e1cc455781f7052d019e003879300ce14bc85e802080cf1e4c42a835480bb018402d402b80ce0b7c3c9802b00ba002c0b3814900ee189c0fc81030102114c32b40778f26008457b8b070f2e2c22033c0050dee002c3c982b105520abc111836d01ee076401080ad00c205ec0bf81852421018601d800a80bf0b7c0ba405383ea482201ec05300ee1e2a015c2df00c1008e05782e11c3d002e3c9802b007a008c02c805f00160304015805f007a008c03380590f26002c51689fb000e28940b58a23071e1e640bf852901fe0eba005d12d0015017e042805e8017002c7c7813d18bd0216011808502fe03fc01e805900ce001400a80b30b12149c248849710460342059c397024902160f2800680df040c62f4023800a001c3c9806f016e00341ca815f000a11bc06581091406008c03a406f80561e4c002806b019651e2035c0050b6606845124067800a00f4896802b000e1e4c01b806b02ae0e540618067000a44b400381e502fe4b0409e860c80d7001401e912d038600ac003879300b20a2c3b8806b03ca05fc41180f480d744b43648a2c807b001401e8297000e07a40158793144e400c0104067944603cc4f7403d800e019c0358013007a0c2a035c06700b20c540158793200600841c3877114da3dbc98c8d9903b9019e396802b00ce01ac05b863b0c32400c1ac406b980a001a033c0590e5a00ac003900318f206e4104402b8056017e5078793020500f62cb842480570014003803d03ee0a5c015805f016605fa02fc0390057001401e81f7052e1e4c01081c304a200ac0bf403d83ee001401e847100be043c088811f2035017e01e80398666407a015c005067e00e43c9805f0056039201ec00500721e4c02f80e50042019c069833f005700f401540678f26008421a80050f2611e202fc005001a00a43c9806700be016401c806e80cf01ac01c805b80da00143c98067001a09d40ab84fd0a5250bc396805b0a4e004c00c80ed05d901ae002800d005201ac02c806f90a24ae40ab824917dd01ae003879300ce01ac0bf838f15a601b403e406b8f26019c0fc80290f262bdc7e1802080cf001403681a080bf001403685b2807b00f43948434807b15a401e8039141d00f6003879309ce1374275805f0d1200f411387932632098c21a405fa5f2160201cc00500b20382015ca45086a1e9452d400f80b2038c02c800f08a6011c003844100562d1c0d1878f173e07a41c38771062900ae56a8059001e114c023834b0666291402c844102d20b24038400f800a115c0408291049a0a2404284fd03f20cf2002c039000a1e4c007806f00561144012802101a2020c0c1825504521504128861902fe2b6c0a788e3288100ae0338039005616b400780050f26008402f803b141d019e0338039005616b400780050f26008402f853d007629b453585b70f321bdc522811502560b7c09f827906522f62033c06f001e00143c986e8805701bc00780050f261ba4015806700d641f406b406b97d200e4007802500be1294114900504c1019e01c800f000a1e4c010802500de019c12a80830452035c3b884c909c22f545e586a70aba2c7c0a98b0880cf01bc02f842700d60314033900501910316007805f01320352033c005000e019c0bf838f0072003c3c980210ee22e7c08d8a6c80d701ac01c800f000a1e4c0109027018a142c07e40d780720094068406b801e017c03590050681028e15382b300c101c606b859b0f4a1e7c5f2402b800a1e4c01c86fb00561aec35f850b093e01c42a480670acd00ae37d85e100de003c00280390056028c01280c501fa09540c182290c321dc4232866081fb1294850823123590316002800f00de0d4c1b487711611028e00780050f2600e4010402b8056001c00780050f2600e4010806702fe0e3c05180d7018a01f206bc59b173e1e5c5ce40c5820205fc01c800f000a1e4c010811b028e054c0db85ff0d561ae416091d70d05028e00280670072003c3c98021004a150c29a81b308d6034405181470bf9028e00287930d4e3dd485440678072003c00287930042))) (q (ReplayFast.packedGroup 6 0x407d800f000e31f47fc400f800603ec006809f002a01ec00980b7001e02d200ac003031e03ea004c005001244b401b800b8002001c02790bd040608fa004c003000a00040038025052e03ec12b93d118fa05fc085806d001a003a000c009001a04ec01d80050012003400080c3002a001c09d885701ba02f4604808e8003002400680c3002e11fc000800a802f002400380150922125c8878050802b000c004800d0276020c00a8017267202c200bc003000a001c004838d02fe04ec00a830f03d2011c2d981a100d6008401c8a08802b000c00a846f02690056001801701f60014004813b002a042480d80e7203d005600a800922b2003200ac009001a04ec00a4017800a0024006813b070216940088109004e0056011807480230014065400b809e00fa004c005001600542388c7d0012004400b80bd013200a403d8072802f320c0db8203018e01ea008c00500b20a2c089811f21060482004c00b002a000c003806d0702016489680470206005c2f6847100120c540f48099018e03241018035003244c41d74009800601b402c912d008e040c2d88381002e17b427e8019003a1bdc38387b10c9a02340778f6d00360024018803300ca3dcc2fd8c7d0d7e13145868a8f0022066200ec0030702016489680470206005c2f6806d09fa006400f85b11f9a1f5400d86f90f02002400e8033232a02ec208804f0085007e0018059225a011c08187290f7a1eac9988491011a000c0368059225a011c08185b11eda006c004801d006200cc7b985fb07e61afc20884c524ee010200dc4711e2244c408991f3013203a200cc5b1006a47342138be90142124404e80490a55005e002912d004a016412b825501a2062c27e849104c214ac2d88035013a01240c6401580060014003800b00b20e0407d806d002e00640e1828b04ae0d7c1b180bf03ca05fc91f92c105d200546d58120803301b400c85b100b2001400c8099220a098412a80d1006a13f42488393012602740c6852b0bf21ca41578e1a803300140018291220a093200bc0030016016419380fa8017000c1c0800b000e05b400b808f00320c2c00d8275003e0d6406f85a5267218640dc855b0e52118c2f3909b0fad007e002801b04ea055c09180a48037000c2a9801927a203ea00cc003002e023c198816d0eae018a00bc00500060d1c1a88157060e0f3c01284970c6644b41ac9127218e006413a8e6b01d64cc430d86cd03f21ce443888190846005c04480a6803310448ff84150ab5002e003817f0016006400f912d0616020c00281570036026423480ce803f000c2a980fb000a02dc01d817680330014001800b02fe055c016838304ea169401d8111019628245f7832d09fe021c8f98dab10860c243f7808b012d002e0bf800b03560c2c04f800f800a00640ab873501da052a005c00502ae005c005841101da449c047400b800a055c05b811120d2023c24b81f1000a055c86385c50239000e002800300161e4c003817f02060e3c0f281711ff601ea001c005000e000c394800f03d218ec30c801f27a2070a00fc01f00b2003c0018729000e07a431d8619237e4f44104400f800a007c007805900061ca414b91bf0629007e0fa8005001e000c3c9802b0dca007a015c02b001e020c00d819a8057001400780030f261b8400fcc290ec5003e001860b0402000c3c9912d0206007c007802b00b23e3c02d83390d4d00ae3c98103001600ec017800d016e2d743078b60801f00142e285db01020164007808f218e00da00fc7930402000c2f292f910aa012a007c05900c1000e3c9801f00b2002c015800f02ce05cc0ae807b00060b6c022810700663c44a0180768057002c007801f00f6000c16d87930056051c022402b8016003c00f815d00061e4c100802b006606a403780788057002c007801f00f603c4001401f8f26003c051801f00fa000c16d813f04f2014a007c00f0056000c0da800b0f26040c017805900f6020403384530bb617cc1009389013500be003800b00ba00ec2378029001a00bc03c80b72219003e0038003036a002c007839500aa017401d80b708de00a401790cf0475015602a87930206000c005805900f6015c02f40558f26040c02a80031a2601c497c84e709ba160202ac00501060164072400f8f26040c0078007000606d43c9807f25f22e745c88b9700aa001400382970736162418a80590615003e00784dd0152131c0348003173a2e6c5c78085062e0fec5cc80b90a3502160028007036a1cb405e83fb173202e45cb80558c6a0902007c02501a201a402a802b00161e4c04283f307da0064007803a810b0014015800300161e4c97c81891a2602141bc834d069e02ac0b4844f09e902163c992f91736021433f860717310216002847100161e4c04283ef088246dc05c803526724ad42d940858012006495a803a80d32e1c02ac00300d2002c02a8b9d010a1cb42748a8101862b540b4830a810b0014003810b052d01a63c9807f09c213b442a8a81171602545b74067855e0a84022405785c61c2402286a9055e1e32015c17f000e0794003838f0a7e000e00580570f26040c015806702d205cc001406780ae00ac005807f02ce2a6a02fc00302d201fa02bc00500560184014805d001a11bc017815718720cc402b80790406017c3cc87a50e5a004c896835900ce) (q (ReplayFast.packedGroup 2 0x2402c803b00060044084800e80070004001800900b200ec0a28113036e02c2007c0011406002484a8059009a27b41d98e1e8013003c009806d0012023c076906880130004009800f00da003405b8009000e449c863861121d608e2009c0130002013c003800f0c66002411f910501f1004e193800f8006) (ReplayFast.packedGroup 1 0xa0004004805908de001c0018029001a055c05b81230079000e000800900b2001c005800302160c2a001c0c3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40901 : (runProg 6 (evenMask 217) (s40901,get4 s40901 0) p40901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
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
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h14 h38 h52 h56 h71 h74 h82 h85 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u7 := (R u71 Z300 71)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u134 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u14 14) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s40901 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3538,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1139 82),(R (R Z4756 u8 8) u14 14),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z1788 u163 163),(R Z5999 u104 104),(R Z1788 u163 163),(R Z1788 u163 163)⟩,⟨(R u52 Z2649 52),(R Z7465 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z396,(R Z3976 u8 8),Z396,Z396⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5008 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2074 57),(R Z6502 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2852,Z7718,Z2852,Z2852⟩⟩,⟨⟨Z701,(R Z4239 u56 56),Z701,Z701⟩,⟨Z1489,(R (R Z5183 u14 14) u56 56),Z1489,Z1489⟩,⟨(R u37 Z2290 37),Z6655,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4528,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1606,(R Z5704 u56 56),Z1606,Z1606⟩,⟨Z2433,Z6882,Z2433,Z2433⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1187 85),(R Z4796 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1831,(R Z6264 u104 104),Z1831,Z1831⟩,⟨(R u101 Z2729 101),Z7638,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4032 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),(R Z5083 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2145 108),Z6546,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2918 57),(R Z7743 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z753,Z4312,Z753,Z753⟩,⟨(R (R Z1525 u14 14) u158 158),Z5310,(R (R Z1525 u14 14) u158 158),(R (R Z1525 u14 14) u158 158)⟩,⟨Z2332,Z6782,Z2332,Z2332⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z941 27),Z4588,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1632,(R Z5757 u56 56),Z1632,Z1632⟩,⟨Z2464,Z7357,Z2464,Z2464⟩,Z3276⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),Z3724,(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),(R Z4849 u8 8),(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z1892 101),Z6330,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2781,(R Z7661 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u10 Z567 10),Z4104,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1396 27),(R (R Z5111 u14 14) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),Z6577,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2943 121),(R Z7773 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z787,Z4388,Z787,Z787⟩,⟨Z1541,(R Z5414 u56 56),Z1541,Z1541⟩,⟨Z2373,Z6828,Z2373,Z2373⟩,Z3184⟩,⟨⟨(R u52 Z1009 52),Z4652,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1652,Z5788,Z1652,Z1652⟩,⟨(R u121 Z2525 121),Z7390,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3303⟩⟩,⟨⟨⟨Z192,Z3859,Z192,Z192⟩,⟨Z1244,(R Z4888 u8 8),Z1244,Z1244⟩,⟨(R u37 Z1969 37),Z6470,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2827 u56 56) u183 183),Z7691,(R (R Z2827 u56 56) u183 183),(R (R Z2827 u56 56) u183 183)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u141 141),(R Z4172 u14 14),(R (R (R Z643 u5 5) u14 14) u141 141),(R (R (R Z643 u5 5) u14 14) u141 141)⟩,⟨(R u91 Z1428 91),(R Z5152 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2263 108),(R Z6608 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2977 121),(R Z7807 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z814,(R Z4456 u56 56),Z814,Z814⟩,⟨(R u27 Z1564 27),(R Z5503 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,Z3204⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4712 u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1726,(R Z5869 u56 56),Z1726,Z1726⟩,⟨Z2594,Z7443,Z2594,Z2594⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1169 u7 7) u21 21),(R (R Z4761 u8 8) u14 14),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨Z1812,Z6010,Z1812,Z1812⟩,⟨(R u52 Z2656 52),Z7476,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z3988 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1329 u18 18),(R Z5052 u56 56),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u121 Z2100 121),Z6513,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2858,Z7725,Z2858,Z2858⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4256,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1501,(R (R Z5189 u14 14) u56 56),Z1501,Z1501⟩,⟨(R u101 Z2304 101),Z6681,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u82 Z924 82),(R Z4540 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1615,Z5716,Z1615,Z1615⟩,⟨Z2438,Z7298,Z2438,Z2438⟩,Z3258⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1193 71),(R Z4810 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1848,Z6302,Z1848,Z1848⟩,⟨(R u101 Z2738 101),(R Z7644 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4044 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1383 91),(R Z5087 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2157 108),Z6552,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2931 121),Z7754,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4332,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1529,(R Z5378 u56 56),Z1529,Z1529⟩,⟨(R (R (R Z2353 u14 14) u38 38) u174 174),Z6787,(R (R (R Z2353 u14 14) u38 38) u174 174),(R (R (R Z2353 u14 14) u38 38) u174 174)⟩,Z3158⟩,⟨⟨(R u91 Z967 91),Z4604,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1640,(R Z5770 u56 56),Z1640,Z1640⟩,⟨Z2471,Z7364,Z2471,Z2471⟩,Z3291⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1232,(R Z4857 u8 8),Z1232,Z1232⟩,⟨(R u101 Z1898 101),Z6345,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2794,(R Z7666 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z596,Z4120,Z596,Z596⟩,⟨(R u27 Z1400 27),(R (R Z5123 u14 14) u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2251 108),Z6584,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2949 57),Z7784,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z801 u8 8) u14 14) u144 144),(R Z4408 u56 56),(R (R (R Z801 u8 8) u14 14) u144 144),(R (R (R Z801 u8 8) u14 14) u144 144)⟩,⟨Z1545,Z5463,Z1545,Z1545⟩,⟨Z2377,Z6834,Z2377,Z2377⟩,Z3192⟩,⟨⟨Z1021,Z4664,Z1021,Z1021⟩,⟨Z1656,Z5829,Z1656,Z1656⟩,⟨Z2547,Z7425,Z2547,Z2547⟩,Z3307⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3864,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1248,(R (R Z4898 u8 8) u56 56),Z1248,Z1248⟩,⟨(R u101 Z1996 101),Z6486,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2834,Z7696,Z2834,Z2834⟩⟩,⟨⟨Z648,(R Z4184 u14 14),Z648,Z648⟩,⟨Z1447,(R Z5156 u14 14),Z1447,Z1447⟩,⟨(R u108 Z2267 108),(R Z6617 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2981 121),(R Z7815 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z818,Z4472,Z818,Z818⟩,⟨(R u27 Z1571 27),(R Z5547 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2414,(R Z6858 u104 104),Z2414,Z2414⟩,Z3208⟩,⟨⟨(R u6 Z1111 6),Z4728,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1752,Z5907,Z1752,Z1752⟩,⟨(R u52 Z2601 52),Z7448,(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1175 85),(R (R Z4765 u8 8) u14 14),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1818,Z6026,Z1818,Z1818⟩,⟨(R u52 Z2663 52),Z7481,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4000 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1356 u74 74),(R Z5066 u14 14),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2117,Z6533,Z2117,Z2117⟩,⟨Z2900,Z7732,Z2900,Z2900⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4276,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1507,Z5217,Z1507,Z1507⟩,⟨(R u101 Z2313 101),Z6702,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u82 Z929 82),Z4556,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1622,(R Z5734 u56 56),Z1622,Z1622⟩,⟨Z2445,Z7304,Z2445,Z2445⟩,Z3263⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3619,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1203,(R Z4827 u8 8),Z1203,Z1203⟩,⟨(R u37 Z1878 37),Z6312,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7650,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z4068,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),(R Z5092 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2181,Z6562,Z2181,Z2181⟩,⟨(R u121 Z2935 121),Z7760,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z764 71),(R Z4355 u56 56),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1533,Z5401,Z1533,Z1533⟩,⟨Z2361,Z6818,Z2361,Z2361⟩,Z3174⟩,⟨⟨(R u91 Z982 91),Z4620,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1644,Z5776,Z1644,Z1644⟩,⟨(R u108 Z2480 108),Z7369,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3295⟩⟩,⟨⟨⟨Z184,Z3806,Z184,Z184⟩,⟨Z1236,(R Z4865 u8 8),Z1236,Z1236⟩,⟨(R u101 Z1936 101),Z6457,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2800,Z7677,Z2800,Z2800⟩⟩,⟨⟨(R u108 Z609 108),(R Z4140 u14 14),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1404 27),(R Z5138 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2255 108),Z6594,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2953 57),Z7789,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z805,Z4424,Z805,Z805⟩,⟨Z1550,Z5472,Z1550,Z1550⟩,⟨Z2381,Z6842,Z2381,Z2381⟩,Z3196⟩,⟨⟨Z1032,(R Z4680 u56 56),Z1032,Z1032⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5847 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2573,Z7432,Z2573,Z2573⟩,Z3311⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z3876,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1252,(R Z4903 u8 8),Z1252,Z1252⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6491,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2840,Z7702,Z2840,Z2840⟩⟩,⟨⟨Z660,Z4208,Z660,Z660⟩,⟨(R u85 Z1475 85),(R Z5165 u14 14),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2271 108),(R Z6622 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7835,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z822,Z4488,Z822,Z822⟩,⟨(R u91 Z1585 91),Z5607,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2421,Z6869,Z2421,Z2421⟩,Z3219⟩,⟨⟨(R u85 Z1123 85),(R Z4740 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1761,Z5990,Z1761,Z1761⟩,⟨Z2632,(R Z7453 u104 104),Z2632,Z2632⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1180 71),(R Z4783 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u52 Z1824 52),Z6246,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u37 Z2703 37),Z7633,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),(R Z4016 u8 8),(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138)⟩,⟨(R u27 Z1369 27),(R Z5074 u14 14),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u10 Z2136 10),(R Z6538 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R Z2909 u104 104),Z7738,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z748 u7 7),Z4296,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1515,(R Z5294 u56 56),Z1515,Z1515⟩,⟨(R u101 Z2322 101),Z6769,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4572,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1628,(R Z5743 u56 56),Z1628,Z1628⟩,⟨Z2455,Z7342,Z2455,Z2455⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1223 u56 56) u152 152),(R Z4842 u8 8),(R (R Z1223 u56 56) u152 152),(R (R Z1223 u56 56) u152 152)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R Z6318 u104 104),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨(R (R (R Z2776 u38 38) u56 56) u182 182),Z7655,(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z2776 u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u91 Z557 91),Z4088,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),(R Z5100 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2197 108),(R Z6569 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2939 121),Z7767,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z773,Z4372,Z773,Z773⟩,⟨Z1537,Z5405,Z1537,Z1537⟩,⟨Z2368,Z6823,Z2368,Z2368⟩,Z3180⟩,⟨⟨(R u52 Z999 52),(R Z4636 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1648,Z5782,Z1648,Z1648⟩,⟨(R u57 Z2493 57),(R Z7375 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3299⟩⟩,⟨⟨⟨Z188,Z3837,Z188,Z188⟩,⟨Z1240,(R Z4882 u8 8),Z1240,Z1240⟩,⟨Z1958,(R Z6462 u104 104),Z1958,Z1958⟩,⟨Z2804,Z7685,Z2804,Z2804⟩⟩,⟨⟨Z618,(R Z4156 u14 14),Z618,Z618⟩,⟨(R u91 Z1424 91),(R Z5147 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2259 108),Z6600,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2973 121),Z7796,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z809,Z4440,Z809,Z809⟩,⟨(R u27 Z1554 27),Z5492,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2386,Z6847,Z2386,Z2386⟩,Z3200⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4696 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5854,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u82 Z2585 82),(R Z7436 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3315⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z3882,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4914 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),Z6497,(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168)⟩,⟨Z2845,(R Z7707 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R Z668 u69 69),Z4224,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1482 85),(R Z5176 u14 14),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u108 Z2275 108),(R Z6627 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7847,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z826,Z4512,Z826,Z826⟩,⟨(R u91 Z1592 91),(R Z5649 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2429,Z6875,Z2429,Z2429⟩,Z3239⟩,⟨⟨(R u85 Z1130 85),(R (R Z4752 u8 8) u14 14),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1772,Z5995,Z1772,Z1772⟩,⟨(R Z2642 u116 116),Z7459,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3539,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,(R (R Z4757 u8 8) u14 14),Z1148,Z1148⟩,⟨(R Z1789 u163 163),(R Z6000 u104 104),(R Z1789 u163 163),(R Z1789 u163 163)⟩,⟨(R u52 Z2650 52),(R Z7466 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R (R Z3979 u8 8) u14 14),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5017 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2086 u169 169),(R Z6503 u104 104),(R Z2086 u169 169),(R Z2086 u169 169)⟩,⟨Z2853,Z7720,Z2853,Z2853⟩⟩,⟨⟨Z707,Z4244,Z707,Z707⟩,⟨(R u85 Z1493 85),(R Z5184 u14 14),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z2291 37),Z6656,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u82 Z920 82),Z4532,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1608,Z5705,Z1608,Z1608⟩,⟨Z2434,Z6883,Z2434,Z2434⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z4802 u8 8),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u52 Z1834 52),Z6269,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 Z2732 101),Z7641,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z520 27),(R (R Z4035 u8 8) u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1380 91),(R (R Z5084 u14 14) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2148,Z6549,Z2148,Z2148⟩,⟨(R u57 Z2925 57),(R Z7745 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z754,Z4320,Z754,Z754⟩,⟨(R (R Z1526 u14 14) u158 158),(R Z5369 u56 56),(R (R Z1526 u14 14) u158 158),(R (R Z1526 u14 14) u158 158)⟩,⟨Z2341,Z6783,Z2341,Z2341⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z945 27),Z4592,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1634,Z5759,Z1634,Z1634⟩,⟨Z2465,Z7360,Z2465,Z2465⟩,Z3277⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),Z3758,(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨Z1229,(R Z4852 u8 8),Z1229,Z1229⟩,⟨(R u101 Z1894 101),Z6332,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2784,(R Z7662 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u10 Z576 10),(R Z4108 u56 56),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1397 27),(R Z5112 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2211,Z6578,Z2211,Z2211⟩,⟨(R u121 Z2945 121),(R Z7774 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z796,Z4396,Z796,Z796⟩,⟨Z1542,Z5415,Z1542,Z1542⟩,⟨Z2374,Z6829,Z2374,Z2374⟩,Z3186⟩,⟨⟨(R Z1010 u18 18),Z4656,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1653,(R Z5813 u56 56),Z1653,Z1653⟩,⟨(R Z2537 u81 81),Z7395,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3304⟩⟩,⟨⟨⟨Z193,Z3860,Z193,Z193⟩,⟨Z1245,(R (R Z4890 u8 8) u56 56),Z1245,Z1245⟩,⟨(R u37 Z1970 37),Z6473,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2829 u56 56) u183 183),Z7692,(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩⟩,⟨⟨(R (R Z644 u5 5) u141 141),(R (R Z4175 u14 14) u56 56),(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u91 Z1429 91),(R (R Z5153 u14 14) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2264 108),(R Z6609 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2978 121),(R Z7809 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z815,Z4460,Z815,Z815⟩,⟨(R u27 Z1565 27),(R Z5505 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2404 u175 175),Z6854,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3205⟩,⟨⟨Z1095,(R Z4716 u56 56),Z1095,Z1095⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),(R Z5870 u56 56),(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,⟨(R u52 Z2595 52),Z7444,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u21 21),(R (R Z4762 u8 8) u14 14),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1813,Z6018,Z1813,Z1813⟩,⟨(R u52 Z2657 52),Z7477,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u1 Z417 1),(R Z3991 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u82 Z1344 82),(R Z5053 u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u121 Z2102 121),Z6514,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2887,Z7726,Z2887,Z2887⟩⟩,⟨⟨(R Z720 u74 74),Z4260,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1502,(R Z5190 u14 14),Z1502,Z1502⟩,⟨(R u101 Z2307 101),Z6682,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3105⟩,⟨⟨(R u82 Z925 82),Z4544,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1617,(R Z5721 u56 56),Z1617,Z1617⟩,⟨Z2439,(R Z7299 u104 104),Z2439,Z2439⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u71 Z1194 71),(R Z4811 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 Z1853 108),Z6305,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2740 101),Z7646,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4048 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1384 91),(R Z5089 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2160,Z6558,Z2160,Z2160⟩,⟨(R u121 Z2932 121),Z7756,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u71 Z759 71),Z4336,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1530,Z5379,Z1530,Z1530⟩,⟨(R (R (R Z2354 u14 14) u38 38) u174 174),Z6788,(R (R (R Z2354 u14 14) u38 38) u174 174),(R (R (R Z2354 u14 14) u38 38) u174 174)⟩,Z3166⟩,⟨⟨(R u91 Z970 91),(R Z4608 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1641,Z5773,Z1641,Z1641⟩,⟨(R u108 Z2473 108),Z7365,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3292⟩⟩,⟨⟨⟨Z178,Z3764,Z178,Z178⟩,⟨Z1233,(R Z4858 u8 8),Z1233,Z1233⟩,⟨(R u101 Z1899 101),Z6450,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2795,Z7673,Z2795,Z2795⟩⟩,⟨⟨(R u108 Z598 108),(R Z4124 u14 14),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1401 27),(R Z5127 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2252 108),Z6590,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2950 57),Z7785,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z4412,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨Z1546,Z5466,Z1546,Z1546⟩,⟨Z2378,Z6838,Z2378,Z2378⟩,Z3193⟩,⟨⟨(R u82 Z1026 82),Z4668,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1657,(R Z5834 u56 56),Z1657,Z1657⟩,⟨(R u52 Z2553 52),(R Z7426 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3308⟩⟩,⟨⟨⟨(R u71 Z336 71),Z3873,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1249,(R (R Z4899 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6488,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2836,(R Z7697 u104 104),Z2836,Z2836⟩⟩,⟨⟨Z650,(R Z4188 u14 14),Z650,Z650⟩,⟨(R Z1468 u21 21),(R Z5160 u14 14),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u108 Z2268 108),(R Z6618 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2982 121),(R Z7816 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z819,Z4476,Z819,Z819⟩,⟨(R u27 Z1572 27),Z5550,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2415,(R Z6860 u104 104),Z2415,Z2415⟩,Z3209⟩,⟨⟨(R u6 Z1115 6),Z4732,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1756,(R Z5922 u104 104),Z1756,Z1756⟩,⟨(R u52 Z2604 52),Z7450,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1176 85),(R (R Z4766 u8 8) u14 14),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1819,Z6028,Z1819,Z1819⟩,⟨(R u52 Z2667 52),Z7482,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4004 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1363 27),(R (R Z5069 u14 14) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u10 Z2124 10),Z6534,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7733 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z724,Z4280,Z724,Z724⟩,⟨Z1509,Z5221,Z1509,Z1509⟩,⟨(R u101 Z2316 101),Z6704,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4560,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1623,Z5736,Z1623,Z1623⟩,⟨Z2449,Z7305,Z2449,Z2449⟩,Z3264⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1206,(R Z4831 u8 8),Z1206,Z1206⟩,⟨(R u37 Z1879 37),Z6314,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,Z7651,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z550 91),Z4072,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),(R Z5093 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2188,Z6564,Z2188,Z2188⟩,⟨(R u121 Z2936 121),Z7761,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4356 u56 56),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1534,Z5402,Z1534,Z1534⟩,⟨Z2362,Z6819,Z2362,Z2362⟩,Z3175⟩,⟨⟨(R Z985 u81 81),Z4624,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1645,Z5778,Z1645,Z1645⟩,⟨(R Z2485 u104 104),(R Z7371 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3296⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,⟨Z1237,(R Z4867 u8 8),Z1237,Z1237⟩,⟨(R u101 Z1937 101),Z6458,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2801,Z7679,Z2801,Z2801⟩⟩,⟨⟨(R u108 Z610 108),(R Z4144 u14 14),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1421 91),(R Z5141 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2256 108),Z6595,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2954 57),Z7790,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z806,Z4428,Z806,Z806⟩,⟨Z1551,Z5481,Z1551,Z1551⟩,⟨Z2382,Z6843,Z2382,Z2382⟩,Z3197⟩,⟨⟨(R Z1040 u116 116),Z4684,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5848 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u82 Z2574 82),Z7433,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3312⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),Z3879,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1253,(R Z4904 u14 14),Z1253,Z1253⟩,⟨Z2016,Z6492,Z2016,Z2016⟩,⟨Z2841,Z7703,Z2841,Z2841⟩⟩,⟨⟨Z663,Z4212,Z663,Z663⟩,⟨Z1476,(R (R Z5168 u14 14) u56 56),Z1476,Z1476⟩,⟨(R u108 Z2272 108),(R Z6624 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7836,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z823,Z4492,Z823,Z823⟩,⟨(R u91 Z1586 91),Z5610,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2424,Z6871,Z2424,Z2424⟩,Z3232⟩,⟨⟨(R u85 Z1125 85),(R Z4741 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1762,Z5992,Z1762,Z1762⟩,⟨Z2633,Z7455,Z2633,Z2633⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3579,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1182 71),(R Z4788 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z1825,Z6249,Z1825,Z1825⟩,⟨(R u37 Z2712 37),Z7634,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),(R Z4020 u8 8),(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138)⟩,⟨(R u27 Z1372 27),(R Z5076 u14 14),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u10 Z2137 10),(R Z6539 u104 104),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7739,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4300 u56 56),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1518,(R Z5303 u56 56),Z1518,Z1518⟩,⟨Z2325,Z6770,Z2325,Z2325⟩,(R u121 Z3137 121)⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R Z4576 u56 56),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1629,(R Z5747 u56 56),Z1629,Z1629⟩,⟨(R Z2458 u44 44),(R Z7345 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3270⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),(R Z4844 u8 8),(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z1889 101),(R Z6319 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R (R Z2777 u38 38) u56 56) u182 182),Z7657,(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z2777 u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u91 Z558 91),Z4092,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),(R Z5101 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2198 108),(R Z6570 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2940 121),Z7768,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z777,Z4376,Z777,Z777⟩,⟨Z1538,(R Z5408 u56 56),Z1538,Z1538⟩,⟨Z2369,Z6824,Z2369,Z2369⟩,Z3181⟩,⟨⟨Z1006,Z4640,Z1006,Z1006⟩,⟨Z1649,(R Z5783 u56 56),Z1649,Z1649⟩,⟨(R u57 Z2497 57),(R Z7376 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3300⟩⟩,⟨⟨⟨Z189,Z3839,Z189,Z189⟩,⟨Z1241,(R (R Z4885 u8 8) u56 56),Z1241,Z1241⟩,⟨(R u37 Z1959 37),(R Z6463 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,Z7687,Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u141 141),(R Z4160 u14 14),(R (R (R Z639 u5 5) u14 14) u141 141),(R (R (R Z639 u5 5) u14 14) u141 141)⟩,⟨(R u91 Z1425 91),(R Z5148 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2260 108),(R Z6605 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2974 121),(R Z7803 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z810,Z4444,Z810,Z810⟩,⟨(R u27 Z1558 27),Z5493,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2388,(R Z6848 u104 104),Z2388,Z2388⟩,Z3201⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4700,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5857 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u82 Z2586 82),Z7438,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3316⟩⟩,⟨⟨⟨(R u71 Z384 71),Z3883,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4917 u14 14) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),Z6498,(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,⟨Z2847,(R Z7709 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z669 u69 69),Z4228,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1483,(R Z5177 u14 14),Z1483,Z1483⟩,⟨Z2276,(R Z6628 u104 104),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7848,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z827,Z4516,Z827,Z827⟩,⟨(R u91 Z1596 91),(R Z5659 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2430,Z6876,Z2430,Z2430⟩,Z3240⟩,⟨⟨(R u82 Z1132 82),(R (R Z4753 u8 8) u14 14),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1773,Z5996,Z1773,Z1773⟩,⟨(R Z2644 u116 116),Z7460,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3540,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1155,(R (R Z4758 u8 8) u14 14),Z1155,Z1155⟩,⟨(R Z1791 u163 163),Z6005,(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R u52 Z2651 52),(R Z7467 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z406,(R (R Z3980 u8 8) u14 14),Z406,Z406⟩,⟨Z1307,Z5020,Z1307,Z1307⟩,⟨(R u121 Z2093 121),(R Z6504 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2855,Z7722,Z2855,Z2855⟩⟩,⟨⟨Z713,Z4248,Z713,Z713⟩,⟨Z1496,(R (R Z5187 u14 14) u56 56),Z1496,Z1496⟩,⟨(R u37 Z2294 37),Z6662,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u82 Z921 82),Z4536,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1609,Z5710,Z1609,Z1609⟩,⟨Z2435,Z7295,Z2435,Z2435⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1189 85),(R Z4806 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u52 Z1837 52),Z6282,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 Z2734 101),Z7642,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4036 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),(R Z5085 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2154 108),Z6550,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2929 57),(R Z7746 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u71 Z755 71),Z4324,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1527,Z5376,Z1527,Z1527⟩,⟨(R (R Z2350 u38 38) u174 174),Z6784,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z947 27),Z4596,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1635,Z5760,Z1635,Z1635⟩,⟨(R u108 Z2467 108),Z7361,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3280⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),Z3760,(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨Z1230,(R (R Z4855 u8 8) u56 56),Z1230,Z1230⟩,⟨(R u101 Z1895 101),Z6338,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2790,(R Z7664 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u10 Z579 10),Z4112,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u27 Z1398 27),(R Z5115 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,⟨Z2946,(R Z7775 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z798 u8 8) u14 14) u144 144),Z4400,(R (R (R Z798 u8 8) u14 14) u144 144),(R (R (R Z798 u8 8) u14 14) u144 144)⟩,⟨Z1543,Z5417,Z1543,Z1543⟩,⟨Z2375,Z6830,Z2375,Z2375⟩,Z3187⟩,⟨⟨(R u82 Z1016 82),(R Z4659 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1654,(R Z5819 u56 56),Z1654,Z1654⟩,⟨Z2541,Z7423,Z2541,Z2541⟩,Z3305⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1246,(R Z4891 u8 8),Z1246,Z1246⟩,⟨(R u37 Z1972 37),Z6474,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2830 u56 56) u183 183),Z7694,(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩⟩,⟨⟨Z645,(R (R Z4176 u14 14) u56 56),Z645,Z645⟩,⟨(R u91 Z1430 91),(R Z5154 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2265 108),(R Z6610 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2979 121),(R Z7810 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z816,Z4464,Z816,Z816⟩,⟨(R u27 Z1566 27),Z5506,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2406 u175 175),Z6855,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3206⟩,⟨⟨(R u6 Z1109 6),(R Z4720 u56 56),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),(R Z5871 u56 56),(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,⟨(R u52 Z2597 52),(R Z7445 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1173 u7 7),(R (R Z4763 u8 8) u14 14),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1814,Z6020,Z1814,Z1814⟩,⟨(R u52 Z2661 52),Z7478,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3992 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z1348 82),(R Z5062 u14 14),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u121 Z2106 121),Z6515,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2889,Z7730,Z2889,Z2889⟩⟩,⟨⟨(R Z721 u70 70),Z4264,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1504,Z5214,Z1504,Z1504⟩,⟨(R u101 Z2310 101),Z6684,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u82 Z926 82),Z4548,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1620,Z5724,Z1620,Z1620⟩,⟨Z2443,Z7301,Z2443,Z2443⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,(R Z4812 u8 8),Z1201,Z1201⟩,⟨(R u108 Z1859 108),Z6308,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7647,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4052 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),(R Z5090 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2168 u74 74),Z6560,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2933 121),Z7757,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z760,Z4348,Z760,Z760⟩,⟨Z1531,Z5381,Z1531,Z1531⟩,⟨(R (R (R Z2355 u14 14) u38 38) u174 174),Z6790,(R (R (R Z2355 u14 14) u38 38) u174 174),(R (R (R Z2355 u14 14) u38 38) u174 174)⟩,Z3172⟩,⟨⟨(R u91 Z971 91),Z4612,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1642,Z5774,Z1642,Z1642⟩,⟨(R u108 Z2474 108),Z7367,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3293⟩⟩,⟨⟨⟨Z181,Z3783,Z181,Z181⟩,⟨Z1234,(R Z4861 u8 8),Z1234,Z1234⟩,⟨(R u101 Z1901 101),Z6452,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2796,Z7675,Z2796,Z2796⟩⟩,⟨⟨(R u108 Z600 108),(R Z4128 u14 14),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1402 27),(R (R Z5134 u14 14) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2253 108),Z6592,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2951 57),Z7786,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z803 u8 8) u14 14) u144 144),Z4416,(R (R (R Z803 u8 8) u14 14) u144 144),(R (R (R Z803 u8 8) u14 14) u144 144)⟩,⟨Z1548,Z5468,Z1548,Z1548⟩,⟨Z2379,Z6839,Z2379,Z2379⟩,Z3194⟩,⟨⟨(R u82 Z1027 82),Z4672,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1658,(R Z5839 u56 56),Z1658,Z1658⟩,⟨(R u52 Z2555 52),Z7428,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3309⟩⟩,⟨⟨⟨(R u71 Z345 71),Z3874,(R u71 Z345 71),(R u71 Z345 71)⟩,⟨Z1250,(R (R Z4900 u8 8) u56 56),Z1250,Z1250⟩,⟨(R u101 Z1998 101),Z6489,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,Z7699,Z2837,Z2837⟩⟩,⟨⟨Z654,Z4200,Z654,Z654⟩,⟨(R Z1469 u21 21),(R (R Z5161 u14 14) u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2269 108),(R Z6619 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2998,(R Z7817 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z820,Z4480,Z820,Z820⟩,⟨(R u91 Z1580 91),Z5602,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2417,(R Z6861 u104 104),Z2417,Z2417⟩,Z3210⟩,⟨⟨(R (R Z1117 u18 18) u21 21),(R (R Z4733 u8 8) u14 14),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z1759,Z5970,Z1759,Z1759⟩,⟨Z2606,Z7451,Z2606,Z2606⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3574,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z4776 u8 8),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u52 Z1821 52),Z6233,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R (R u52 Z2672 52) u56 56) u180 180),Z7486,(R (R (R u52 Z2672 52) u56 56) u180 180),(R (R (R u52 Z2672 52) u56 56) u180 180)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4008 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1367 27),(R Z5072 u14 14),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u10 Z2126 10),Z6536,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R Z2907 u116 116),Z7735,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z728,Z4288,Z728,Z728⟩,⟨Z1511,(R Z5273 u56 56),Z1511,Z1511⟩,⟨(R u101 Z2317 101),Z6764,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4564,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1626,Z5737,Z1626,Z1626⟩,⟨Z2450,Z7332,Z2450,Z2450⟩,Z3265⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1212,(R (R Z4834 u8 8) u56 56),Z1212,Z1212⟩,⟨(R u37 Z1880 37),Z6316,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,(R Z7652 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z554 91),Z4080,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R (R Z5098 u14 14) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2193 u44 44),Z6566,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2937 121),Z7762,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4360,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1535,Z5403,Z1535,Z1535⟩,⟨Z2365,Z6820,Z2365,Z2365⟩,Z3178⟩,⟨⟨Z989,Z4628,Z989,Z989⟩,⟨Z1646,(R Z5779 u56 56),Z1646,Z1646⟩,⟨Z2488,(R Z7372 u104 104),Z2488,Z2488⟩,Z3297⟩⟩,⟨⟨⟨Z186,Z3833,Z186,Z186⟩,⟨Z1238,(R (R Z4872 u8 8) u56 56),Z1238,Z1238⟩,⟨(R u101 Z1939 101),Z6460,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2802,Z7680,Z2802,Z2802⟩⟩,⟨⟨(R u108 Z611 108),(R Z4148 u14 14),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1422 91),(R (R Z5144 u14 14) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2257 108),Z6596,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2955 57),Z7794,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z807,Z4432,Z807,Z807⟩,⟨Z1552,Z5487,Z1552,Z1552⟩,⟨Z2383,Z6845,Z2383,Z2383⟩,Z3198⟩,⟨⟨(R u85 Z1070 85),Z4688,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5849 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u82 Z2577 82),Z7434,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3313⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z3880,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1254,(R Z4910 u14 14),Z1254,Z1254⟩,⟨(R (R (R Z2032 u38 38) u56 56) u168 168),Z6494,(R (R (R Z2032 u38 38) u56 56) u168 168),(R (R (R Z2032 u38 38) u56 56) u168 168)⟩,⟨Z2842,Z7704,Z2842,Z2842⟩⟩,⟨⟨(R Z665 u69 69),Z4216,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1477,(R Z5171 u14 14),Z1477,Z1477⟩,⟨(R u108 Z2273 108),(R Z6625 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7840,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z824,Z4496,Z824,Z824⟩,⟨(R u91 Z1590 91),(R Z5613 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2427,Z6872,Z2427,Z2427⟩,Z3233⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),(R Z4744 u8 8),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1763,Z5993,Z1763,Z1763⟩,⟨Z2639,Z7456,Z2639,Z2639⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R u71 Z1184 71),(R Z4789 u8 8),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u52 Z1828 52),(R Z6261 u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u37 Z2714 37),(R Z7635 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),(R Z4024 u8 8),(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138)⟩,⟨(R u27 Z1377 27),(R Z5078 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2138 u44 44),(R Z6540 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7740,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z750 u7 7),Z4304,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R (R Z1521 u14 14) u158 158),(R Z5308 u56 56),(R (R Z1521 u14 14) u158 158),(R (R Z1521 u14 14) u158 158)⟩,⟨Z2329,(R Z6771 u104 104),Z2329,Z2329⟩,(R u121 Z3138 121)⟩,⟨⟨Z936,Z4580,Z936,Z936⟩,⟨Z1630,(R Z5748 u56 56),Z1630,Z1630⟩,⟨(R Z2460 u44 44),Z7353,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3271⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R Z4845 u8 8) u56 56),(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z1890 101),(R Z6320 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2778 u38 38) u182 182),Z7658,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨Z560,Z4096,Z560,Z560⟩,⟨Z1394,(R Z5105 u14 14),Z1394,Z1394⟩,⟨(R u108 Z2201 108),(R Z6571 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2941 121),(R Z7770 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z783,Z4380,Z783,Z783⟩,⟨Z1539,Z5409,Z1539,Z1539⟩,⟨Z2371,Z6826,Z2371,Z2371⟩,Z3182⟩,⟨⟨(R u52 Z1007 52),Z4644,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1650,(R Z5784 u56 56),Z1650,Z1650⟩,⟨(R u121 Z2516 121),Z7386,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3301⟩⟩,⟨⟨⟨Z190,Z3841,Z190,Z190⟩,⟨Z1242,(R Z4886 u8 8),Z1242,Z1242⟩,⟨(R u37 Z1960 37),(R Z6464 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z7688,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u141 141),(R Z4164 u14 14),(R (R (R Z640 u5 5) u14 14) u141 141),(R (R (R Z640 u5 5) u14 14) u141 141)⟩,⟨(R u91 Z1426 91),(R Z5150 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2261 108),(R Z6606 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2975 121),(R Z7805 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z811,Z4448,Z811,Z811⟩,⟨(R u27 Z1559 27),(R Z5495 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2389,Z6850,Z2389,Z2389⟩,Z3202⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4704,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5863 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u82 Z2587 82),Z7439,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3337⟩⟩,⟨⟨⟨(R u71 Z385 71),Z3885,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4933 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),Z6500,(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168)⟩,⟨Z2849,(R Z7710 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R Z670 u69 69),Z4232,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1487 85),(R (R Z5179 u14 14) u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2278 37),Z6653,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z828,Z4520,Z828,Z828⟩,⟨(R u91 Z1597 91),Z5671,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2431,Z6877,Z2431,Z2431⟩,Z3241⟩,⟨⟨(R u82 Z1134 82),(R (R Z4754 u8 8) u14 14),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z1786 u163 163),(R Z5997 u104 104),(R Z1786 u163 163),(R Z1786 u163 163)⟩,⟨(R Z2645 u116 116),(R Z7462 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3563,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨Z1157,(R (R Z4759 u8 8) u14 14),Z1157,Z1157⟩,⟨Z1799,Z6006,Z1799,Z1799⟩,⟨(R u52 Z2655 52),Z7474,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z3984 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u10 Z1319 10),(R Z5038 u56 56),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u121 Z2096 121),Z6509,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2856,Z7724,Z2856,Z2856⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4252,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1500,(R (R Z5188 u14 14) u56 56),Z1500,Z1500⟩,⟨(R u37 Z2296 37),Z6678,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u82 Z922 82),(R Z4539 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1614,(R Z5713 u56 56),Z1614,Z1614⟩,⟨Z2437,Z7297,Z2437,Z2437⟩,Z3257⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3596,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨(R u85 (R u71 Z1190 71) 85),(R (R Z4809 u8 8) u56 56),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u108 Z1846 108),Z6301,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7643,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4040 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1382 91),(R Z5086 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2155 108),Z6551,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2930 121),(R Z7747 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z757,Z4328,Z757,Z757⟩,⟨Z1528,Z5377,Z1528,Z1528⟩,⟨(R (R (R Z2351 u14 14) u38 38) u174 174),(R Z6785 u104 104),(R (R (R Z2351 u14 14) u38 38) u174 174),(R (R (R Z2351 u14 14) u38 38) u174 174)⟩,Z3155⟩,⟨⟨(R u27 Z954 27),Z4600,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1636,Z5767,Z1636,Z1636⟩,⟨(R u108 Z2468 108),(R Z7362 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3283⟩⟩,⟨⟨⟨Z172,Z3762,Z172,Z172⟩,⟨Z1231,(R Z4856 u8 8),Z1231,Z1231⟩,⟨(R u101 Z1896 101),Z6340,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2792,(R Z7665 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R Z590 u44 44),Z4116,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1399 27),(R Z5116 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2250 108),Z6582,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2947 57),Z7782,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z799 u8 8) u14 14) u144 144),Z4404,(R (R (R Z799 u8 8) u14 14) u144 144),(R (R (R Z799 u8 8) u14 14) u144 144)⟩,⟨Z1544,(R Z5460 u56 56),Z1544,Z1544⟩,⟨Z2376,(R Z6831 u104 104),Z2376,Z2376⟩,Z3188⟩,⟨⟨(R u82 Z1018 82),(R Z4660 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1655,(R Z5828 u56 56),Z1655,Z1655⟩,⟨(R u52 Z2544 52),Z7424,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3306⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3863,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1247,(R (R Z4894 u8 8) u56 56),Z1247,Z1247⟩,⟨(R u101 Z1995 101),Z6482,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2831 u56 56) u183 183),Z7695,(R (R Z2831 u56 56) u183 183),(R (R Z2831 u56 56) u183 183)⟩⟩,⟨⟨Z647,(R Z4180 u14 14),Z647,Z647⟩,⟨Z1446,(R Z5155 u14 14),Z1446,Z1446⟩,⟨(R u108 Z2266 108),(R Z6612 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2980 121),(R Z7811 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z817,Z4468,Z817,Z817⟩,⟨(R u27 Z1570 27),Z5529,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2409,(R Z6857 u104 104),Z2409,Z2409⟩,Z3207⟩,⟨⟨Z1110,Z4724,Z1110,Z1110⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),Z5872,(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,⟨(R u52 Z2600 52),Z7447,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1174 u7 7) u21 21),(R (R (R Z4764 u8 8) u14 14) u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨Z1817,Z6022,Z1817,Z1817⟩,⟨(R u52 Z2662 52),Z7480,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3996 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1351 82),(R Z5065 u14 14),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2112,Z6516,Z2112,Z2112⟩,⟨Z2894,Z7731,Z2894,Z2894⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4272,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1505,Z5215,Z1505,Z1505⟩,⟨(R u101 Z2311 101),Z6686,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u82 Z927 82),Z4552,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1621,(R Z5728 u56 56),Z1621,Z1621⟩,⟨Z2444,Z7302,Z2444,Z2444⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1202,(R (R Z4822 u8 8) u56 56),Z1202,Z1202⟩,⟨(R (R Z1867 u104 104) u116 116),Z6310,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7649,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z546 91),Z4060,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1387 91),(R Z5091 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2170,Z6561,Z2170,Z2170⟩,⟨(R u121 Z2934 121),Z7758,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4352,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1532,(R Z5399 u56 56),Z1532,Z1532⟩,⟨Z2358,Z6791,Z2358,Z2358⟩,Z3173⟩,⟨⟨(R u91 Z980 91),Z4616,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1643,(R Z5775 u56 56),Z1643,Z1643⟩,⟨Z2477,Z7368,Z2477,Z2477⟩,Z3294⟩⟩,⟨⟨⟨Z182,Z3805,Z182,Z182⟩,⟨Z1235,(R (R Z4864 u8 8) u56 56),Z1235,Z1235⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6454,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2797,Z7676,Z2797,Z2797⟩⟩,⟨⟨Z608,(R Z4136 u14 14),Z608,Z608⟩,⟨(R u27 Z1403 27),(R Z5135 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2254 108),Z6593,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2952 57),Z7788,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z804,Z4420,Z804,Z804⟩,⟨Z1549,(R Z5469 u56 56),Z1549,Z1549⟩,⟨Z2380,(R Z6840 u104 104),Z2380,Z2380⟩,Z3195⟩,⟨⟨(R u82 Z1029 82),Z4676,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5843 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2566 u18 18),Z7429,(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3310⟩⟩,⟨⟨⟨(R u71 Z346 71),Z3875,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1251,(R Z4901 u8 8),Z1251,Z1251⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6490,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2839,Z7700,Z2839,Z2839⟩⟩,⟨⟨Z656,Z4204,Z656,Z656⟩,⟨Z1470,(R Z5163 u14 14),Z1470,Z1470⟩,⟨(R u108 Z2270 108),(R Z6620 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7834,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z821,Z4484,Z821,Z821⟩,⟨(R u91 Z1584 91),(R Z5604 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2418,(R Z6862 u104 104),Z2418,Z2418⟩,Z3211⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R Z4736 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1760,Z5982,Z1760,Z1760⟩,⟨Z2613,Z7452,Z2613,Z2613⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3575,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u85 Z1178 85),(R Z4777 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1822,Z6245,Z1822,Z1822⟩,⟨Z2700,Z7487,Z2700,Z2700⟩⟩,⟨⟨(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),(R Z4012 u8 8),(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138)⟩,⟨(R u27 Z1368 27),(R Z5073 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u10 Z2135 10),(R Z6537 u104 104),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7736,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z740,Z4292,Z740,Z740⟩,⟨Z1513,Z5276,Z1513,Z1513⟩,⟨(R u101 Z2320 101),Z6767,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4568,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1627,(R Z5739 u56 56),Z1627,Z1627⟩,⟨Z2451,(R Z7335 u104 104),Z2451,Z2451⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1222 u8 8) u152 152),(R Z4838 u8 8),(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,⟨(R u37 Z1885 37),(R Z6317 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z2774 u38 38) u56 56) u182 182),Z7654,(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R (R Z2774 u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u91 Z555 91),Z4084,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),(R Z5099 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2195 u44 44),Z6568,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2938 121),Z7766,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4364,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1536,(R Z5404 u56 56),Z1536,Z1536⟩,⟨Z2367,(R Z6821 u104 104),Z2367,Z2367⟩,Z3179⟩,⟨⟨Z995,Z4632,Z995,Z995⟩,⟨Z1647,Z5780,Z1647,Z1647⟩,⟨(R u57 Z2490 57),(R Z7374 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3298⟩⟩,⟨⟨⟨Z187,Z3835,Z187,Z187⟩,⟨Z1239,(R Z4876 u8 8),Z1239,Z1239⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z6461 u104 104),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2803,Z7681,Z2803,Z2803⟩⟩,⟨⟨(R Z612 u74 74),(R Z4152 u14 14),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1423 91),(R Z5146 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2258 108),Z6598,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2956 57),Z7795,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z808,Z4436,Z808,Z808⟩,⟨Z1553,(R Z5490 u56 56),Z1553,Z1553⟩,⟨Z2385,Z6846,Z2385,Z2385⟩,Z3199⟩,⟨⟨(R u85 Z1083 85),Z4692,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5853 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2584,Z7435,Z2584,Z2584⟩,Z3314⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z3881,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4911 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),Z6496,(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,⟨Z2843,(R Z7706 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z666 u69 69),Z4220,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1481 85),(R (R Z5174 u14 14) u56 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2274 108),(R Z6626 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7846,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z825,Z4504,Z825,Z825⟩,⟨(R u91 Z1591 91),Z5616,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2428,Z6873,Z2428,Z2428⟩,Z3234⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R (R Z4747 u8 8) u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R Z2641 u116 116),Z7458,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3591,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R u71 Z1186 71) 85),(R (R Z4795 u8 8) u56 56),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u52 Z1830 52),(R Z6262 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2722 u21 21),Z7637,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z512,(R Z4028 u8 8),Z512,Z512⟩,⟨(R u91 Z1378 91),(R Z5082 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2144 108),Z6545,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2915 57),(R Z7742 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u71 Z752 71),Z4308,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R (R Z1524 u14 14) u158 158),(R Z5309 u56 56),(R (R Z1524 u14 14) u158 158),(R (R Z1524 u14 14) u158 158)⟩,⟨Z2330,Z6781,Z2330,Z2330⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z938 27),Z4584,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1631,(R Z5749 u56 56),Z1631,Z1631⟩,⟨(R u108 Z2462 108),(R Z7354 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3274⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3722,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R (R (R Z1226 u8 8) u56 56) u152 152),(R Z4847 u8 8),(R (R (R Z1226 u8 8) u56 56) u152 152),(R (R (R Z1226 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z1891 101),Z6325,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R (R Z2779 u38 38) u56 56) u182 182),Z7659,(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R (R Z2779 u38 38) u56 56) u182 182)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨(R u27 Z1395 27),(R Z5107 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2203 108),(R Z6572 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2942 121),(R Z7771 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z784,Z4384,Z784,Z784⟩,⟨Z1540,(R Z5412 u56 56),Z1540,Z1540⟩,⟨Z2372,Z6827,Z2372,Z2372⟩,Z3183⟩,⟨⟨(R u52 Z1008 52),Z4648,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1651,(R Z5785 u56 56),Z1651,Z1651⟩,⟨(R u121 Z2519 121),Z7389,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3302⟩⟩,⟨⟨⟨Z191,Z3858,Z191,Z191⟩,⟨Z1243,(R Z4887 u8 8),Z1243,Z1243⟩,⟨(R u37 Z1961 37),Z6469,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,(R Z7689 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u141 141),(R Z4168 u14 14),(R (R (R Z642 u5 5) u14 14) u141 141),(R (R (R Z642 u5 5) u14 14) u141 141)⟩,⟨(R u91 Z1427 91),(R Z5151 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2262 108),(R Z6607 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2976 121),(R Z7806 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z812,Z4452,Z812,Z812⟩,⟨(R u27 Z1560 27),(R Z5499 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2392,Z6851,Z2392,Z2392⟩,Z3203⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4708,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1712,(R Z5865 u56 56),Z1712,Z1712⟩,⟨(R Z2588 u116 116),Z7442,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3339⟩⟩,⟨⟨⟨(R u71 Z387 71),Z3886,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4998 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2067 57),(R Z6501 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2850,(R Z7711 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z700,Z4236,Z700,Z700⟩,⟨(R u85 Z1488 85),(R Z5180 u14 14),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u37 Z2285 37),Z6654,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3052⟩,⟨⟨Z829,Z4524,Z829,Z829⟩,⟨(R u91 Z1598 91),(R Z5689 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2432,Z6881,Z2432,Z2432⟩,Z3245⟩,⟨⟨Z1136,(R (R Z4755 u8 8) u14 14),Z1136,Z1136⟩,⟨(R Z1787 u163 163),(R Z5998 u104 104),(R Z1787 u163 163),(R Z1787 u163 163)⟩,⟨Z2646,(R Z7463 u104 104),Z2646,Z2646⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40901 ok40901)
