import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s37515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375401) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 107215269199936) (lf 1318945) (lf 1318945)) (node (lf 4362543129) (lf 9297996777246626889772) (lf 4362543129) (lf 4362543129)) (node (lf 8523538463) (lf 114359544709146) (lf 8523538463) (lf 8523538463))) (node (node (lf 9740205152083657170950) (lf 3277149) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 88255274414894044227608580) (lf 1026906486611935260) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905906333) (lf 806232303356608520) (lf 139100905906333) (lf 139100905906333)) (lf 16846282987)) (node (node (lf 7674566190327676371080) (lf 107214464483380) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 128655344124066) (lf 8264916047727113371672) (lf 128655344124066) (lf 128655344124066)) (node (lf 11953940559313576148996) (lf 891816092325429308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007157)) (node (node (lf 102814874558611) (lf 1135014319085289502) (lf 102814874558611) (lf 102814874558611)) (node (lf 132503030849681) (lf 8412670146501176623132) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843434569) (lf 6493893502061884063756) (lf 62127843434569) (lf 62127843434569)) (lf 17114603713))) (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516209176) (lf 13087211592) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 94905178124558541550665754) (lf 8855446057362144362542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913040483) (lf 7674737335355692335136) (lf 6913040483) (lf 6913040483))) (node (node (lf 1206980094170578948) (lf 3441003) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1368103) (lf 92368641392680) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 806222408020246540) (lf 12953575611) (lf 12953575611)) (lf 110620845065368920025317422)) (node (node (lf 5704458259) (lf 139651064135806) (lf 5704458259) (lf 5704458259)) (node (lf 846773498580074636) (lf 8412426952121298173980) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1035945575865442498) (lf 13289021510) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1135041811574325428)) (node (node (lf 237595) (lf 878297596391964716) (lf 237595) (lf 237595)) (node (lf 483379) (lf 1035913684256079900) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 87970325725196) (lf 5839167571) (lf 5839167571)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 106113677861009) (lf 123158389522528) (lf 106113677861009) (lf 106113677861009)) (node (lf 33539064504365) (lf 9298239979323086733370) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443547845) (lf 8781532981377116962864) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723245044522893318) (lf 3408249) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 31339370061861) (lf 1035926880006225972) (lf 31339370061861) (lf 31339370061861)) (node (lf 11806208975238779502624) (lf 1112496869630050318) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1657386792661942320)) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 5838725143) (lf 5838725143)) (node (lf 131404458762415) (lf 7084324429206577840156) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695949) (lf 7674476113383164837896) (lf 1695949) (lf 1695949)) (lf 8523833403)) (node (node (lf 103914654638221) (lf 878307492130979886) (lf 103914654638221) (lf 103914654638221)) (node (lf 846777897163571364) (lf 9298113863140357341214) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16443416773) (lf 130851279847436) (lf 16443416773) (lf 16443416773)) (lf 3244303))) (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 15235063971) (lf 702645114417414168) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187757) (lf 1080980466855444564) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076870067985174806694) (lf 8781587036667273412678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 97316511015049) (lf 3408255) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716168319113) (lf 1035951069262037088) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953526433) (lf 16577200160) (lf 12953526433) (lf 12953526433)) (lf 1007667)) (node (node (lf 3825410057) (lf 107212853674012) (lf 3825410057) (lf 3825410057)) (node (lf 62126769446959) (lf 9297942725255005323292) (lf 62126769446959) (lf 62126769446959)) (node (lf 663631) (lf 90169080578056) (lf 663631) (lf 663631)) (lf 16980549821)) (node (node (lf 2080595983) (lf 1035935128759353396) (lf 2080595983) (lf 2080595983)) (node (lf 1564851) (lf 9297996775047603634216) (lf 1564851) (lf 1564851)) (node (lf 15034138776) (lf 108861181181966) (lf 15034138776) (lf 15034138776)) (lf 3162395)))) (node (node (node (node (lf 155655) (lf 3359023) (lf 155655) (lf 155655)) (node (lf 35736342749209) (lf 1026927930309902400) (lf 35736342749209) (lf 35736342749209)) (node (lf 8120639513) (lf 954857687056285740) (lf 8120639513) (lf 8120639513)) (node (lf 12913288357932064948254) (lf 7231862355198526914592) (lf 12913288357932064948254) (lf 12913288357932064948254))) (node (node (lf 92918464454789) (lf 3211615) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517413531813) (lf 1144000076923781148) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 846775145363636232) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 13087408200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538393350157) (lf 8264952076524132401176) (lf 33538393350157) (lf 33538393350157)) (node (lf 954875284410613892) (lf 16577429564) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121131061)) (node (node (lf 837756402579759250) (lf 878300894658461736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106114751766673) (lf 8265105201110486532124) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513271052884099144) (lf 8781289767206029213708) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16175079617))) (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 123705863954589) (lf 1026937276360065108) (lf 123705863954589) (lf 123705863954589)) (node (lf 12685107355) (lf 9297996781644673400884) (lf 12685107355) (lf 12685107355)) (node (lf 15504023779) (lf 7231916400593078714404) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (node (lf 6912598055) (lf 1008900884195442732) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 806241099718197260) (lf 12819325103) (lf 12819325103)) (lf 140203907735727)) (node (node (lf 5704687641) (lf 878297595049787416) (lf 5704687641) (lf 5704687641)) (node (lf 61026184060943) (lf 6346436651858344083484) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486466157489704943750) (lf 13959618640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974935)) (node (node (lf 4093911069) (lf 107213927022636) (lf 4093911069) (lf 4093911069)) (node (lf 1532083) (lf 9372026939125384740892) (lf 1532083) (lf 1532083)) (node (lf 14698602707) (lf 7231916387398939181068) (lf 14698602707) (lf 14698602707)) (lf 3227913))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 7084274890716363292816) (lf 1080989267981631588) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860077) (lf 1008911876090298432) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099004218327990436) (lf 130853695766576) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 96217938911367) (lf 3506553) (lf 96217938911367) (lf 96217938911367)) (node (lf 89462576903014139050622984) (lf 1008908580776837178) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691421857) (lf 16577052686) (lf 106115691421857) (lf 106115691421857)) (lf 16175194289)) (node (node (lf 10268893319) (lf 878296495806578716) (lf 10268893319) (lf 10268893319)) (node (lf 12819226767) (lf 8412490002516081475612) (lf 12819226767) (lf 12819226767)) (node (lf 1695939) (lf 78074452492296) (lf 1695939) (lf 1695939)) (lf 16980599003)) (node (node (lf 103364630364300) (lf 1008913530592428078) (lf 103364630364300) (lf 103364630364300)) (node (lf 1098981675319574692) (lf 9372080983420424912926) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839052823) (lf 7305631307199385174030) (lf 5839052823) (lf 5839052823)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3244369) (lf 10134610055) (lf 10134610055)) (node (lf 29139809902627) (lf 864774701003046936) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399599773) (lf 1144030862041350228) (lf 103916399599773) (lf 103916399599773)) (lf 16175112361)) (node (node (lf 114910844559503) (lf 107213926793227) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416589993) (lf 1080989264559079524) (lf 12416589993) (lf 12416589993)) (node (lf 565315) (lf 12013830180) (lf 565315) (lf 565315)) (lf 2007267)) (node (node (lf 10268893321) (lf 878296495940796446) (lf 10268893321) (lf 10268893321)) (node (lf 62126769446953) (lf 7822257242551085383708) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731143) (lf 8781442887394336833544) (lf 7449731143) (lf 7449731143)) (lf 8523735103)) (node (node (lf 88521357615247) (lf 1144021519816441908) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564823) (lf 1134999473396187176) (lf 1564823) (lf 1564823)) (node (lf 8389402709) (lf 7231844337501482516506) (lf 8389402709) (lf 8389402709)) (lf 3293467)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 1135014321366990912) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416622745) (lf 810743595270570030) (lf 12416622745) (lf 12416622745)) (node (lf 794657) (lf 96767761055776) (lf 794657) (lf 794657))) (node (node (lf 756683911430455428) (lf 3514795) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125906229502117) (lf 1080950781652107294) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 936823494652878856) (lf 4362592303) (lf 4362592303)) (lf 69826572574823)) (node (node (lf 679955) (lf 123158389719136) (lf 679955) (lf 679955)) (node (lf 11879686285) (lf 1080947480969412632) (lf 11879686285) (lf 11879686285)) (node (lf 1630279) (lf 1112503470323793988) (lf 1630279) (lf 1630279)) (lf 7852564565)) (node (node (lf 981886983952621714) (lf 954870334661230632) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 132504104607889) (lf 8855446047466539712540) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178579089) (lf 7231817308207136849932) (lf 132505178579089) (lf 132505178579089)) (lf 1144052859925168320))) (node (node (node (lf 73733) (lf 3309885) (lf 73733) (lf 73733)) (node (lf 106113677910161) (lf 1144030866671910996) (lf 106113677910161) (lf 106113677910161)) (node (lf 16845889723) (lf 8855446060660679245876) (lf 16845889723) (lf 16845889723)) (node (lf 64328208785445) (lf 8781532974780047196196) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 918820095555379332) (lf 3506545) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503515811) (lf 1008901983707070510) (lf 15503515811) (lf 15503515811)) (node (lf 17114325167) (lf 936847138179645452) (lf 17114325167) (lf 17114325167)) (lf 8855513644349823500462)) (node (node (lf 10182981046451145162756) (lf 107212584845336) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11142328850567662002190) (lf 8264898035527627112476) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 44535120437257) (lf 15973376110) (lf 44535120437257) (lf 44535120437257)) (lf 206716307161204)) (node (node (lf 4093911069) (lf 1026927928967725100) (lf 4093911069) (lf 4093911069)) (node (lf 33538930286629) (lf 756691603649003550) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933445) (lf 103363488743436) (lf 5704933445) (lf 5704933445)) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 8265006124671624741008) (lf 126456924405862) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723839311925) (lf 105561169920064) (lf 68723839311925) (lf 68723839311925)) (node (lf 13208400238163494748198) (lf 114361826410556) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 927837190414786694) (lf 3375485) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318121824421) (lf 123154966773832) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575585) (lf 12013748250) (lf 12953575585) (lf 12953575585)) (lf 1974481)) (node (node (lf 14429708439) (lf 878307490923020316) (lf 14429708439) (lf 14429708439)) (node (lf 131404458745999) (lf 9371720694350722990108) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 7674539163777948139528) (lf 1925315) (lf 1925315)) (lf 17114816699)) (node (node (lf 2214846491) (lf 107214061633582) (lf 2214846491) (lf 2214846491)) (node (lf 516119) (lf 783718698971414568) (lf 516119) (lf 516119)) (node (lf 1108003719927611542) (lf 7231916388498450808846) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (node (lf 29140078370853) (lf 711654512695427100) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138589) (lf 1135033558257041510) (lf 106115557138589) (lf 106115557138589)) (lf 15436906664)) (node (node (lf 97317584773261) (lf 125357412614155) (lf 97317584773261) (lf 97317584773261)) (node (lf 12550791341) (lf 138548129792120) (lf 12550791341) (lf 12550791341)) (node (lf 1614019) (lf 882803945067020336) (lf 1614019) (lf 1614019)) (lf 2023651)) (node (node (lf 12416393353) (lf 878307491057238046) (lf 12416393353) (lf 12416393353)) (node (lf 11216124835161333678124) (lf 837755300651417628) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731087) (lf 107761266884616) (lf 7449731087) (lf 7449731087)) (lf 17114718399)) (node (node (lf 87421577519247) (lf 963877535123947578) (lf 87421577519247) (lf 87421577519247)) (node (lf 2023575) (lf 9371900844932887904296) (lf 2023575) (lf 2023575)) (node (lf 191323345518676) (lf 96767358402586) (lf 191323345518676) (lf 191323345518676)) (lf 3277089)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652056) (lf 123158389325896) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 864792845361676440) (lf 1008901980485648430) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101206689) (lf 7305793446681575456800) (lf 15101206689) (lf 15101206689))) (node (node (lf 106507) (lf 3359079) (lf 106507) (lf 106507)) (node (lf 8412490009117514285188) (lf 864783497096069160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 9127223304) (lf 4228341791) (lf 4228341791)) (lf 61030076833839)) (node (node (lf 14161207443) (lf 131951059927107) (lf 14161207443) (lf 14161207443)) (node (lf 103915728511141) (lf 6420178592157042720796) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768226848834) (lf 16577495108) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16980549813)) (node (node (lf 33537319477275) (lf 1080971124227833896) (lf 33537319477275) (lf 33537319477275)) (node (lf 8855301943827497320592) (lf 8855464061865049227292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080978823360118928) (lf 6936696424625011425292) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938201) (lf 1135024766928781398) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026805) (lf 8855392020763685584954) (lf 35738222026805) (lf 35738222026805)) (node (lf 1603345245796859940) (lf 103365904662576) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1171471) (lf 3473779) (lf 1171471) (lf 1171471)) (node (lf 8486285992611741450374) (lf 98965710766132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738221944865) (lf 16577036300) (lf 35738221944865) (lf 35738221944865)) (lf 1974385)) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 9371702679952213475356) (lf 16040468655) (lf 16040468655)) (node (lf 1477224663142137864) (lf 5903588682303826657288) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8523849851)) (node (node (lf 4093878285) (lf 1135014320024813612) (lf 4093878285) (lf 4093878285)) (node (lf 103916265447589) (lf 864777994706092062) (lf 103916265447589) (lf 103916265447589)) (node (lf 696389) (lf 7674737324360576057356) (lf 696389) (lf 696389)) (lf 3293453))) (node (node (node (lf 1543626759) (lf 3539273) (lf 1543626759) (lf 1543626759)) (node (lf 6644080675) (lf 1144046259834699888) (lf 6644080675) (lf 6644080675)) (node (lf 68723570810909) (lf 1135039055815114824) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 8781541999571487998020) (lf 16040911047) (lf 16040911047))) (node (node (lf 88520417992845) (lf 3473789) (lf 88520417992845) (lf 88520417992845)) (node (lf 11342766217) (lf 1008922874427998292) (lf 11342766217) (lf 11342766217)) (node (lf 12953559217) (lf 936847139521822752) (lf 12953559217) (lf 12953559217)) (lf 1007733)) (node (node (lf 2214797335) (lf 1008892084880957468) (lf 2214797335) (lf 2214797335)) (node (lf 35737416622125) (lf 7895990175650529263644) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432077) (lf 7305631303900850290696) (lf 14027432077) (lf 14027432077)) (lf 8389615677)) (node (node (lf 4228128799) (lf 107214463893556) (lf 4228128799) (lf 4228128799)) (node (lf 1564857) (lf 8264952085320225423400) (lf 1564857) (lf 1564857)) (node (lf 15101239449) (lf 103363622961166) (lf 15101239449) (lf 15101239449)) (lf 3424537))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (node (lf 88253503491431971867082756) (lf 864776900026302492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472861) (lf 1144052852273938552) (lf 139101174472861) (lf 139101174472861)) (lf 7449960547)) (node (node (lf 114909770817673) (lf 107212988088350) (lf 114909770817673) (lf 114909770817673)) (node (lf 102266259734690) (lf 6862891440528599253016) (lf 102266259734690) (lf 102266259734690)) (node (lf 1613893) (lf 12013928496) (lf 1613893) (lf 1613893)) (lf 1859795)) (node (node (lf 10404098780955983101962) (lf 1026927928028200990) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106114751783081) (lf 8855301932278463594524) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714439) (lf 8781587002582412951560) (lf 16040714439) (lf 16040714439)) (lf 17114833121)) (node (node (lf 855771900802187414) (lf 1080971125435793466) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 3825639465) (lf 783720897994670124) (lf 3825639465) (lf 3825639465)) (node (lf 191323345420316) (lf 7674728324857902694426) (lf 191323345420316) (lf 191323345420316)) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 155653) (lf 155653)) (node (lf 18144022470681) (lf 954870336271843392) (lf 18144022470681) (lf 18144022470681)) (node (lf 8120705081) (lf 864785691287486508) (lf 8120705081) (lf 8120705081)) (node (lf 1576329145255379022) (lf 130852219371546) (lf 1576329145255379022) (lf 1576329145255379022))) (node (node (lf 9740205152083657170948) (lf 3293533) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 125905424130211) (lf 1080949682140479516) (lf 125905424130211) (lf 125905424130211)) (node (lf 7084401006900703232156) (lf 1112477078017802248) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 107214867136570) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1417261) (lf 8855211858086892765208) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 12616958003) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8389599349)) (node (node (lf 120409073885339) (lf 1144021518340046878) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751766697) (lf 954848890963263516) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192777) (lf 7231763265011608305676) (lf 62128917192777) (lf 62128917192777)) (lf 16980517089))) (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 88521357631641) (lf 138551552344136) (lf 88521357631641) (lf 88521357631641)) (node (lf 11585104751532957909018) (lf 9298194936729743179822) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181475939) (lf 108862389141536) (lf 7181475939) (lf 7181475939))) (node (node (lf 1206988890263601156) (lf 3260783) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3154452519) (lf 1134999474738790440) (lf 3154452519) (lf 3154452519)) (node (lf 12953575599) (lf 806229005090111500) (lf 12953575599) (lf 12953575599)) (lf 110621361578709332567638062)) (node (node (lf 5704491027) (lf 878287699444989976) (lf 5704491027) (lf 5704491027)) (node (lf 1433647) (lf 8855148809891132719132) (lf 1433647) (lf 1433647)) (node (lf 963883583311200390) (lf 16577511494) (lf 963883583311200390) (lf 963883583311200390)) (lf 991351)) (node (node (lf 1946378253) (lf 878300894926897196) (lf 1946378253) (lf 1946378253)) (node (lf 417827) (lf 9298194926834138529820) (lf 417827) (lf 417827)) (node (lf 12470386349580669698066) (lf 7231862344203410636812) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 123705863905425) (lf 1135030264486920288) (lf 123705863905425) (lf 123705863905425)) (node (lf 33539064504349) (lf 1135009369001230394) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547813) (lf 7674737344151785357360) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3424633) (lf 96216999387271) (lf 96216999387271)) (node (lf 26940786647049) (lf 1080962876280012852) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238511067168) (lf 891811142040076302) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 202317723467824)) (node (node (lf 84023517438318590189256710) (lf 1144021517937393688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 131403519221903) (lf 774704902646890524) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679555) (lf 76974940848136) (lf 1679555) (lf 1679555)) (lf 8255266875)) (node (node (lf 846764701413228684) (lf 107214061240366) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9002857885867424759972) (lf 8855446048566051340318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154714497220) (lf 84671925010446) (lf 134154714497220) (lf 134154714497220)) (lf 3260687))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 1368227) (lf 756688309945958424) (lf 1368227) (lf 1368227)) (node (lf 106115557187741) (lf 9298239993616737894484) (lf 106115557187741) (lf 106115557187741)) (node (lf 16175128805) (lf 130855172161606) (lf 16175128805) (lf 16175128805))) (node (node (lf 114908697059465) (lf 3441023) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524453) (lf 1080987065535823968) (lf 12416524453) (lf 12416524453)) (node (lf 12953460897) (lf 806241101328810020) (lf 12953460897) (lf 12953460897)) (lf 111830139851395718072385586)) (node (node (lf 10330428900450345598984) (lf 1135014318951071772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737416605737) (lf 9371729701549977747484) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449747535) (lf 7231916385199915925512) (lf 7449747535) (lf 7449747535)) (lf 139105000128700)) (node (node (lf 2080563215) (lf 1080971125033140276) (lf 2080563215) (lf 2080563215)) (node (lf 1466535) (lf 864783492264230952) (lf 1466535) (lf 1466535)) (node (lf 15034122392) (lf 114358739402766) (lf 15034122392) (lf 15034122392)) (lf 3195163)))) (node (node (node (node (lf 286727) (lf 3178801) (lf 286727) (lf 286727)) (node (lf 53328528793625) (lf 1035935129564659776) (lf 53328528793625) (lf 53328528793625)) (node (lf 94300641436780481642561560) (lf 9371900847131911159852) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1576329144584224798) (lf 90170691190816) (lf 1576329144584224798) (lf 1576329144584224798))) (node (node (lf 92919001391241) (lf 3277151) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692598437) (lf 810734804009386014) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 882803942382665736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 62129856929895)) (node (node (lf 1204243) (lf 116561319952468) (lf 1204243) (lf 1204243)) (node (lf 33538124849165) (lf 810731503863889944) (lf 33538124849165) (lf 33538124849165)) (node (lf 1026932878448541828) (lf 891820490371940420) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8389566565)) (node (node (lf 981871590655615122) (lf 878304193193394216) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 132503030833297) (lf 9371909845535072895004) (lf 132503030833297) (lf 132503030833297)) (node (lf 1513271053890756686) (lf 5903651734897633214476) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 139654890127584))) (node (node (node (lf 873787397950718084) (lf 3440955) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357598865) (lf 1080980471888609364) (lf 88521357598865) (lf 88521357598865)) (node (lf 16845873339) (lf 864790089333997620) (lf 16845873339) (lf 16845873339)) (node (lf 8634112179769926238370) (lf 96768029491236) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479126669) (lf 3441009) (lf 112710479126669) (lf 112710479126669)) (node (lf 6912532487) (lf 1080958478233501740) (lf 6912532487) (lf 6912532487)) (node (lf 12819325087) (lf 1112485874379390988) (lf 12819325087) (lf 12819325087)) (lf 140203773452463)) (node (node (lf 5704491013) (lf 878300893584719896) (lf 5704491013) (lf 5704491013)) (node (lf 61026049777679) (lf 6420223628153316507676) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453701) (lf 16577593424) (lf 44535120453701) (lf 44535120453701)) (lf 2089207)) (node (node (lf 270365) (lf 954870334929666092) (lf 270365) (lf 270365)) (node (lf 1466531) (lf 1134992876326813724) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 7674638245168773726220) (lf 14430134419) (lf 14430134419)) (lf 3260681))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 8264866511433774596240) (lf 125357412778084) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860061) (lf 1026926274868215872) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 7305793462074738245692) (lf 1892455) (lf 1892455))) (node (node (lf 113811198828687) (lf 3539321) (lf 113811198828687) (lf 113811198828687)) (node (lf 10920724719606218145828) (lf 102264246042682) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953575613) (lf 806241100657721370) (lf 12953575613) (lf 12953575613)) (lf 16175194321)) (node (node (lf 14429659287) (lf 878297595318222876) (lf 14429659287) (lf 14429659287)) (node (lf 16040583343) (lf 8855211860285916020764) (lf 16040583343) (lf 16040583343)) (node (lf 1794255) (lf 8781289765007005958152) (lf 1794255) (lf 1794255)) (lf 16980598971)) (node (node (lf 103364831715468) (lf 1026927929101942830) (lf 103364831715468) (lf 103364831715468)) (node (lf 516153) (lf 7084324435803647606824) (lf 516153) (lf 516153)) (node (lf 12618104419007622332438) (lf 7674566188674247294990) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3260753) (lf 11208351879) (lf 11208351879)) (node (lf 55528088969251) (lf 1008889889079164952) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021037) (lf 9372081013107238862932) (lf 139100906021037) (lf 139100906021037)) (lf 16108011748)) (node (node (lf 88520417976457) (lf 107214866432011) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879653513) (lf 125353990226020) (lf 11879653513) (lf 11879653513)) (node (lf 581699) (lf 16577232932) (lf 581699) (lf 581699)) (lf 2007251)) (node (node (lf 101715631349897) (lf 878297595452440606) (lf 101715631349897) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 8264979100320919928860) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5302181903) (lf 7231970428395444469768) (lf 5302181903) (lf 5302181903)) (lf 14093884496544902529086)) (node (node (lf 105014166282395) (lf 878307492936286266) (lf 105014166282395) (lf 105014166282395)) (node (lf 2023615) (lf 8265096200508301541416) (lf 2023615) (lf 2023615)) (node (lf 6510256157) (lf 87971265249306) (lf 6510256157) (lf 6510256157)) (lf 3326235)))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 1144021520621748288) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526441) (lf 837765196256067630) (lf 12953526441) (lf 12953526441)) (node (lf 6510223393) (lf 7231970441589584003104) (lf 6510223393) (lf 6510223393))) (node (node (lf 756688309476966532) (lf 3375461) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436549) (lf 774711504548495400) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 936847137911209992) (lf 4362592287) (lf 4362592287)) (lf 62129856897071)) (node (node (lf 1812127763) (lf 125357412974692) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 8855446045267516456984) (lf 12684992677) (lf 12684992677)) (node (lf 56630151028807) (lf 13153894451) (lf 56630151028807) (lf 56630151028807)) (lf 7852564533)) (node (node (lf 1286173) (lf 963877533915988008) (lf 1286173) (lf 1286173)) (node (lf 7084346957107568115856) (lf 1008892086491807772) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 132506252353681) (lf 84671790792716) (lf 132506252353681) (lf 132506252353681)) (lf 139654084690112))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954577) (lf 1008923977362178134) (lf 123705863954577) (lf 123705863954577)) (node (lf 16845856923) (lf 864793387868880954) (lf 16845856923) (lf 16845856923)) (node (lf 1603345245797105732) (lf 108862657576996) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 918828891648401540) (lf 3359091) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745419399) (lf 1080959577745129518) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 9395658764) (lf 17114325151) (lf 17114325151)) (lf 9372026984762365821102)) (node (node (lf 10182981059645553180690) (lf 954870333587488792) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11879702695) (lf 8855193845887406506012) (lf 11879702695) (lf 11879702695)) (node (lf 12101424440460528091144) (lf 15972884590) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1693419988264583224)) (node (node (lf 4093878285) (lf 1035935128222482476) (lf 4093878285) (lf 4093878285)) (node (lf 3825639461) (lf 8264916051025648255006) (lf 3825639461) (lf 3825639461)) (node (lf 696403) (lf 7674728317161321299980) (lf 696403) (lf 696403)) (lf 3195149))) (node (node (node (lf 1543577607) (lf 3375433) (lf 1543577607) (lf 1543577607)) (node (lf 8265006124671490523280) (lf 1135033563021803622) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723839311917) (lf 1135012667535720512) (lf 68723839311917) (lf 68723839311917)) (node (lf 13208400242012120989734) (lf 130854501072956) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 927837191354318991) (lf 3391869) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11342766245) (lf 126453501706312) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171377) (lf 16577151002) (lf 106115557171377) (lf 106115557171377)) (lf 1974449)) (node (node (lf 14429642887) (lf 107212853280796) (lf 14429642887) (lf 14429642887)) (node (lf 8781505959783715618958) (lf 6862972507520915324956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925339) (lf 84671522357256) (lf 1925339) (lf 1925339)) (lf 16846119099)) (node (node (lf 18144022421519) (lf 1135014320159031342) (lf 18144022421519) (lf 18144022421519)) (node (lf 319511) (lf 7822203205952626606120) (lf 319511) (lf 319511)) (node (lf 15101255893) (lf 7674638246268285353998) (lf 15101255893) (lf 15101255893)) (lf 3326229))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 55528357437477) (lf 756690508969213980) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472885) (lf 9372081023002843512934) (lf 139101174472885) (lf 139101174472885)) (lf 16108011688)) (node (node (lf 114909770817677) (lf 107212585435160) (lf 114909770817677) (lf 114909770817677)) (node (lf 15772016813) (lf 6198808653873847435288) (lf 15772016813) (lf 15772016813)) (node (lf 1630403) (lf 882802291974373424) (lf 1630403) (lf 1630403)) (lf 2056419)) (node (node (lf 828750302635278472) (lf 107212987498526) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11216124835161333678120) (lf 9297996768450533867548) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14027448519) (lf 108860778528776) (lf 14027448519) (lf 14027448519)) (lf 140204578824383)) (node (node (lf 105014032031887) (lf 1008913531397734458) (lf 105014032031887) (lf 105014032031887)) (node (lf 9076653869361316282518) (lf 8855446054063609479208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 191321466372124) (lf 7231970438291049119770) (lf 191321466372124) (lf 191321466372124)) (lf 3326241)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820312) (lf 125357412614216) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1531963) (lf 1080959575597318190) (lf 1531963) (lf 1531963)) (node (lf 1843361) (lf 7674728328156437577760) (lf 1843361) (lf 1843361))) (node (node (lf 122891) (lf 3408231) (lf 122891) (lf 122891)) (node (lf 8412526037914533249156) (lf 1008898685172187176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 12013600776) (lf 8523341883) (lf 8523341883)) (lf 69826438324271)) (node (node (lf 14161240211) (lf 131954482741360) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 7822131141761518780444) (lf 97318390243469) (lf 97318390243469)) (node (lf 98530627489893313900199942) (lf 1112519962998456388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16443547861)) (node (node (lf 2214830107) (lf 107213658980392) (lf 2214830107) (lf 2214830107)) (node (lf 8855301943827497287824) (lf 1026906485001322524) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8855446076609906966672) (lf 7231844329804901122060) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227907))) (node (node (node (lf 4630618117) (lf 3473729) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893777) (lf 1026943873429831776) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738222026797) (lf 954865383637680186) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789637) (lf 7305793455477668479024) (lf 15369789637) (lf 15369789637))) (node (node (lf 9961593097067773902854) (lf 3539315) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1384489) (lf 954862086713409588) (lf 1384489) (lf 1384489)) (node (lf 35737953509409) (lf 806232303759261710) (lf 35737953509409) (lf 35737953509409)) (lf 62129856716849)) (node (node (lf 2080579607) (lf 1026927927625547800) (lf 2080579607) (lf 2080579607)) (node (lf 97318524477583) (lf 6420241642551826022428) (lf 97318524477583) (lf 97318524477583)) (node (lf 876623) (lf 6051162634893771505672) (lf 876623) (lf 876623)) (lf 8389615723)) (node (node (lf 88521223397517) (lf 1144021519279570988) (lf 88521223397517) (lf 88521223397517)) (node (lf 134702859493557) (lf 1008893184392626206) (lf 134702859493557) (lf 134702859493557)) (node (lf 958549) (lf 108861046964236) (lf 958549) (lf 958549)) (lf 3326221))) (node (node (node (lf 2617368583) (lf 3162443) (lf 2617368583) (lf 2617368583)) (node (lf 10699552943005363372067) (lf 138551552344184) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 95507501207548606221221916) (lf 8855446078252865290324) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040911015) (lf 114362363281476) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015053) (lf 3539325) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716705222821) (lf 1135023663994601556) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953559201) (lf 10737836064) (lf 12953559201) (lf 12953559201)) (lf 958563)) (node (node (lf 1677910025) (lf 1008913529384468508) (lf 1677910025) (lf 1677910025)) (node (lf 62125695688749) (lf 8264925057125391384604) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758931085) (lf 7674566185375712411656) (lf 13758931085) (lf 13758931085)) (lf 8389566525)) (node (node (lf 17044242358287) (lf 954870335466537012) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515687) (lf 7084387486198430908456) (lf 1515687) (lf 1515687)) (node (lf 15034138836) (lf 7305793436785970806798) (lf 15034138836) (lf 15034138836)) (lf 3473689))) (node (node (node (lf 9740061028098481635332) (lf 3178845) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88255274414894044227608610) (lf 85771571232796) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103915996946589) (lf 806221308240166920) (lf 103915996946589) (lf 103915996946589)) (lf 8255299691)) (node (node (lf 114910844559497) (lf 107213659177000) (lf 114910844559497) (lf 114910844559497)) (node (lf 128654538801314) (lf 8264843990133075312664) (lf 128654538801314) (lf 128654538801314)) (node (lf 55531042054213) (lf 16577331248) (lf 55531042054213) (lf 55531042054213)) (lf 1859763)) (node (node (lf 10404224882845128286218) (lf 1035935127282958366) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 97318524493969) (lf 1008892084880998428) (lf 97318524493969) (lf 97318524493969)) (node (lf 13893165199) (lf 130851011411976) (lf 13893165199) (lf 13893165199)) (lf 17114833089)) (node (node (lf 855771900802187406) (lf 107214866939962) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 3825639449) (lf 8264952087519248678956) (lf 3825639449) (lf 3825639449)) (node (lf 8523620439) (lf 107762474844186) (lf 8523620439) (lf 8523620439)) (lf 3227941))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 963877535526600768) (lf 35736342749213) (lf 35736342749213)) (node (lf 3825541145) (lf 1080958476085690412) (lf 3825541145) (lf 3825541145)) (node (lf 1576312651909808158) (lf 6493992592248802672672) (lf 1576312651909808158) (lf 1576312651909808158))) (node (node (lf 84122371432583) (lf 3342685) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517413499043) (lf 85771571626012) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697964) (lf 806234502379896840) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1925347)) (node (node (lf 7674638256168252850316) (lf 107215269789760) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538393350181) (lf 783709902878392344) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377182341) (lf 12617932860) (lf 125908377182341) (lf 125908377182341)) (lf 8121131109)) (node (node (lf 102815008776339) (lf 878296496611885096) (lf 102815008776339) (lf 102815008776339)) (node (lf 97318390276241) (lf 9298113862040845713436) (lf 97318390276241) (lf 97318390276241)) (node (lf 12396716473473078771784) (lf 7305550241306580729868) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980517057))) (node (node (node (lf 1335443) (lf 3227961) (lf 1335443) (lf 1335443)) (node (lf 88521357631633) (lf 139651063988296) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819341499) (lf 1135002771931463726) (lf 12819341499) (lf 12819341499)) (node (lf 6778806307) (lf 114359947362336) (lf 6778806307) (lf 6778806307))) (node (node (lf 1206988891270258698) (lf 3285391) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 6912548903) (lf 810742500590780460) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 1112473779751305228) (lf 12953575583) (lf 12953575583)) (lf 110621361578709332299202606)) (node (node (lf 3557007385) (lf 878288798956634136) (lf 3557007385) (lf 3557007385)) (node (lf 26941189316623) (lf 9297870667660967264284) (lf 26941189316623) (lf 26941189316623)) (node (lf 1035941177349128326) (lf 13959299123) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1040503)) (node (node (lf 4093878299) (lf 878304193461829676) (lf 4093878299) (lf 4093878299)) (node (lf 417811) (lf 1080949680529866780) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 90169349013516) (lf 14430150867) (lf 14430150867)) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 1144037463741677664) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 9372080998813587701818) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369543845) (lf 108863462883376) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 31338833158153) (lf 98965711159348) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208974138999439392) (lf 936847138313863182) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1974511)) (node (node (lf 10268893331) (lf 878288799225069596) (lf 10268893331) (lf 10268893331)) (node (lf 11745419407) (lf 7822194192156302082076) (lf 11745419407) (lf 11745419407)) (node (lf 1794253) (lf 7231763262812585050120) (lf 1794253) (lf 1794253)) (lf 17114833147)) (node (node (lf 87971467575436) (lf 954870335063883822) (lf 87971467575436) (lf 87971467575436)) (node (lf 1098981675520925874) (lf 9298194927933650157598) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 6936696425724523053070) (lf 1761367) (lf 1761367)) (lf 3293455))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 1859747) (lf 810731505474502680) (lf 1859747) (lf 1859747)) (node (lf 103916399665325) (lf 9372026969911710318676) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023721) (lf 130855843250256) (lf 15504023721) (lf 15504023721))) (node (node (lf 97317584773263) (lf 3473791) (lf 97317584773263) (lf 97317584773263)) (node (lf 11342749833) (lf 123154966970464) (lf 11342749833) (lf 11342749833)) (node (lf 7121298999747529801888) (lf 792723702357032996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2023669)) (node (node (lf 88520954929289) (lf 1144021518205829148) (lf 88520954929289) (lf 88520954929289)) (node (lf 62125695672361) (lf 810733699665920028) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465167) (lf 7674638242969750470664) (lf 5436465167) (lf 5436465167)) (lf 2089087)) (node (node (lf 4228112399) (lf 107214464286772) (lf 4228112399) (lf 4228112399)) (node (lf 1466519) (lf 1008898681950765096) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 130851414065166) (lf 14698569883) (lf 14698569883)) (lf 3244315)))) (node (node (node (node (lf 548871) (lf 3211569) (lf 548871) (lf 548871)) (node (lf 53330676293663) (lf 1080971125838446656) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526453) (lf 1080958476622889004) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 7231916398394055458848) (lf 1843297) (lf 1843297))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229469349) (lf 86871082860574) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 891811141637423112) (lf 1564735) (lf 1564735)) (lf 69826572574827)) (node (node (lf 188435) (lf 117660831580246) (lf 188435) (lf 188435)) (node (lf 11879686309) (lf 864774696171208728) (lf 11879686309) (lf 11879686309)) (node (lf 1026937276495052932) (lf 1112497972765573188) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8389566549)) (node (node (lf 981886983952629915) (lf 878307491728326696) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106114751733905) (lf 8412724189696705167388) (lf 106114751733905) (lf 106114751733905)) (node (lf 1513271053890756680) (lf 6493947545257412608012) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 139654890127552))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 116561319755860) (lf 106113677910169) (lf 106113677910169)) (node (lf 138001394393243) (lf 1080962874132201524) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 103365099356196) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745435815) (lf 94567664648236) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 882803942651101196) (lf 17114325179) (lf 17114325179)) (lf 9372026984762366017742)) (node (node (lf 5704687645) (lf 878304192119652376) (lf 5704687645) (lf 5704687645)) (node (lf 61027123585039) (lf 7084306414808068325404) (lf 61027123585039) (lf 61027123585039)) (node (lf 40136939708425) (lf 1112519963803762768) (lf 40136939708425) (lf 40136939708425)) (lf 2023655)) (node (node (lf 33537319477261) (lf 963877534184423468) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466515) (lf 1144000075715772444) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 96766418878476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773784) (lf 1135032463510175844) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221977645) (lf 1035933474257174592) (lf 35738221977645) (lf 35738221977645)) (node (lf 13208400242012121219142) (lf 107764756545596) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 783713206245908614) (lf 3187075) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 10920724715757726105608) (lf 1008911879311720512) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115691323553) (lf 846775146571595802) (lf 106115691323553) (lf 106115691323553)) (lf 16175194289)) (node (node (lf 10671546515) (lf 878300893853155356) (lf 10671546515) (lf 10671546515)) (node (lf 16040452239) (lf 774704905868115996) (lf 16040452239) (lf 16040452239)) (node (lf 1925327) (lf 7231817306008113594376) (lf 1925327) (lf 1925327)) (lf 17114816747)) (node (node (lf 1302559) (lf 1035935128356700206) (lf 1302559) (lf 1302559)) (node (lf 466983) (lf 774711499716657192) (lf 466983) (lf 466983)) (node (lf 14430134471) (lf 87970459942926) (lf 14430134471) (lf 14430134471)) (lf 3227925))) (node (node (node (lf 13355835527) (lf 3293521) (lf 13355835527) (lf 13355835527)) (node (lf 55528357404707) (lf 83572548370456) (lf 55528357404707) (lf 55528357404707)) (node (lf 139100906021021) (lf 8855464099248444571744) (lf 139100906021021) (lf 139100906021021)) (lf 131956832239784)) (node (node (lf 97316510998665) (lf 107215269134347) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416524425) (lf 1080990364070707302) (lf 12416524425) (lf 12416524425)) (node (lf 680003) (lf 846775148047990832) (lf 680003) (lf 680003)) (lf 2007219)) (node (node (lf 10805780617) (lf 878300893987373086) (lf 10805780617) (lf 10805780617)) (node (lf 91882494649641645491191848) (lf 8412553052910864777244) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 909391) (lf 103363220307976) (lf 909391) (lf 909391)) (lf 17114816751)) (node (node (lf 88521357582479) (lf 107214866546746) (lf 88521357582479) (lf 88521357582479)) (node (lf 1368215) (lf 8486457129393218813992) (lf 1368215) (lf 1368215)) (node (lf 8389402653) (lf 90170288537626) (lf 8389402653) (lf 8389402653)) (lf 3178785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 116561319460936) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953526425) (lf 9297996778346138517550) (lf 12953526425) (lf 12953526425)) (node (lf 6510223393) (lf 7305757417884556427296) (lf 6510223393) (lf 6510223393))) (node (node (lf 756688309946753158) (lf 3391845) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 6641602578041397330052) (lf 810740301567524904) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 936823497270362120) (lf 8523358271) (lf 8523358271)) (lf 69826572574767)) (node (node (lf 5570256915) (lf 126456924602470) (lf 5570256915) (lf 5570256915)) (node (lf 11611185293) (lf 1008889887468552216) (lf 11611185293) (lf 11611185293)) (node (lf 56630687899719) (lf 13154803780) (lf 56630687899719) (lf 56630687899719)) (lf 16980549861)) (node (node (lf 2214830107) (lf 1008913530189774888) (lf 2214830107) (lf 2214830107)) (node (lf 8855301943827497320616) (lf 9298167905236374257692) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080987069898670284) (lf 6051252709085342334988) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 138554573062336))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 1026938375871692886) (lf 88521223381137) (lf 88521223381137)) (node (lf 9224227824150620029082) (lf 1080966172667084858) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1603345245797105700) (lf 114360215797796) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 918828892453732493) (lf 3391859) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15503581351) (lf 837768496401563700) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 12013633548) (lf 1581121) (lf 1581121)) (lf 9372026984762097385646)) (node (node (lf 10182981059645553131524) (lf 1008889885857349643) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12819243183) (lf 756690507358601244) (lf 12819243183) (lf 12819243183)) (node (lf 1477220814650114056) (lf 16577839214) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 206716307161144)) (node (node (lf 237581) (lf 1080971124496269356) (lf 237581) (lf 237581)) (node (lf 4094074917) (lf 9297942726354516951070) (lf 4094074917) (lf 4094074917)) (node (lf 5704933445) (lf 107761535320076) (lf 5704933445) (lf 5704933445)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 1335331) (lf 131954482544752) (lf 1335331) (lf 1335331)) (node (lf 68723839311901) (lf 1080987063388209224) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911075) (lf 7674737355146901635140) (lf 16040911075) (lf 16040911075))) (node (node (lf 927837191354310790) (lf 3416479) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318121824393) (lf 131951059927112) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953559225) (lf 806241101060374560) (lf 12953559225) (lf 12953559225)) (lf 16174948529)) (node (node (lf 7895918115861830975622) (lf 954870333855924252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 7084333436405832597532) (lf 1450033) (lf 1450033)) (node (lf 1053962173398220994) (lf 6936696422425988169736) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 9372081034554964132026)) (node (node (lf 2214846487) (lf 878304193998700596) (lf 2214846487) (lf 2214846487)) (node (lf 93696104730989123072213014) (lf 9297942731852075089960) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150809) (lf 96766553096206) (lf 14430150809) (lf 14430150809)) (lf 3227927))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 55528894308389) (lf 774704907478728732) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557073053) (lf 1135039055815180400) (lf 106115557073053) (lf 106115557073053)) (lf 16107995304)) (node (node (lf 114910844559501) (lf 85771571191836) (lf 114910844559501) (lf 114910844559501)) (node (lf 12550774947) (lf 6346382606463792283672) (lf 12550774947) (lf 12550774947)) (node (lf 1728707) (lf 1112496871911751728) (lf 1728707) (lf 1728707)) (lf 2056403)) (node (node (lf 1269787) (lf 954870333990141982) (lf 1269787) (lf 1269787)) (node (lf 11216124835161333661736) (lf 9371783744745506291740) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16040730831) (lf 8781541966586139164680) (lf 16040730831) (lf 16040730831)) (lf 1148555360443678910)) (node (node (lf 7010483411371519295630) (lf 1026927929907249210) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515577) (lf 9298194933431208296488) (lf 1515577) (lf 1515577)) (node (lf 1567320846488993820) (lf 103364428267546) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3359011)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 10625756967207516225564) (lf 126456924258376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11584834534455804051482) (lf 95665565270062) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101206689) (lf 107762877497376) (lf 15101206689) (lf 15101206689))) (node (node (lf 221195) (lf 3424615) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 1026913083681701928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 9127780360) (lf 4228243487) (lf 4228243487)) (lf 69826438291503)) (node (node (lf 945853788618670227) (lf 13087408248) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103915728511117) (lf 7895918118056491204636) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217785703672605851654) (lf 936857586157355078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443547829)) (node (node (lf 1946378253) (lf 1135014319756378152) (lf 1946378253) (lf 1946378253)) (node (lf 8855301943827363070096) (lf 9298185919634883772444) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1080987069898670224) (lf 7305631306099873546252) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3326211))) (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (node (lf 123705863938193) (lf 1035951072684589152) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738222026781) (lf 9298113878533520130106) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369789605) (lf 7674728336952530599984) (lf 15369789605) (lf 15369789605))) (node (node (lf 9961593105863866925062) (lf 3252619) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26940786663461) (lf 1008905282241953844) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779568176) (lf 806241099852414990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 202317723713616)) (node (node (lf 5838675991) (lf 1080971123154092056) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221927) (lf 6641602571436743295004) (lf 131403519221927) (lf 131403519221927)) (node (lf 647179) (lf 6493884492663606050824) (lf 647179) (lf 647179)) (lf 8389615675)) (node (node (lf 103914654638235) (lf 878300895061114926) (lf 103914654638235) (lf 103914654638235)) (node (lf 134702591025317) (lf 1080950779504295966) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 8781541968785162420236) (lf 7852433477) (lf 7852433477)) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3195211) (lf 4764852231) (lf 4764852231)) (node (lf 11208532131) (lf 139651063988344) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899516968988) (lf 1035944470581657684) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15503777959) (lf 130855037943876) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 3359103) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318121808009) (lf 1008923973939626070) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115288670369) (lf 12013797408) (lf 106115288670369) (lf 106115288670369)) (lf 1007715)) (node (node (lf 2214797321) (lf 1026927927893983260) (lf 2214797321) (lf 2214797321)) (node (lf 35737416622121) (lf 8855220867485170778140) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 87970057289736) (lf 1695823) (lf 1695823)) (lf 1711436586065756220)) (node (node (lf 2080595991) (lf 1008913530995081268) (lf 2080595991) (lf 2080595991)) (node (lf 1515671) (lf 837761894499958824) (lf 1515671) (lf 1515671)) (node (lf 123159665344664) (lf 7674728318260832927758) (lf 123159665344664) (lf 123159665344664)) (lf 3490073))) (node (node (node (lf 9740205143286557491204) (lf 3195229) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88255274378863047984037892) (lf 954848892573876252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 806222407751811080) (lf 139100905971885) (lf 139100905971885)) (lf 1630370142700265570)) (node (node (lf 114910844690577) (lf 107213927612460) (lf 114910844690577) (lf 114910844690577)) (node (lf 128655344124076) (lf 711652308840333336) (lf 128655344124076) (lf 128655344124076)) (node (lf 55530236715013) (lf 1071953475719815216) (lf 55530236715013) (lf 55530236715013)) (lf 1728691)) (node (node (lf 10404224881745549475850) (lf 1080971123556745246) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 132503030849705) (lf 1080949679992668188) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040714383) (lf 5903597691702104670220) (lf 16040714383) (lf 16040714383)) (lf 17114734817)) (node (node (lf 855771900802154638) (lf 1135014320964337722) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8120639541) (lf 9371756731943835041836) (lf 8120639541) (lf 8120639541)) (node (lf 6510272543) (lf 8781532969282489057306) (lf 6510272543) (lf 6510272543)) (lf 3260709))))) (node (node (node (node (node (lf 548869) (lf 3522857) (lf 548869) (lf 548869)) (node (lf 53328528793629) (lf 1008913531800387648) (lf 53328528793629) (lf 53328528793629)) (node (lf 8120639529) (lf 8486457131592242069548) (lf 8120639529) (lf 8120639529)) (node (lf 1576329145255313438) (lf 6936714450018637217824) (lf 1576329145255313438) (lf 1576329145255313438))) (node (node (lf 84122371432581) (lf 3162463) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436579) (lf 1134992877669023772) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697948) (lf 806241099449761800) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 9664266251) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 26941055082509) (lf 810731500642664472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964839618) (lf 12617441340) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 8121131093)) (node (node (lf 120409073901723) (lf 878297596123529256) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030833321) (lf 9371900838335818137628) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513262256791076936) (lf 78074720927756) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980385985))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 1008922877850550356) (lf 106113677910173) (lf 106113677910173)) (node (lf 105016045559963) (lf 1144009971320422446) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181492323) (lf 130852622024736) (lf 7181492323) (lf 7181492323))) (node (node (lf 9887652997285959254020) (lf 3309935) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6912532515) (lf 94567664255020) (lf 6912532515) (lf 6912532515)) (node (lf 17114341567) (lf 806232303625043980) (lf 17114341567) (lf 17114341567)) (lf 132507192058031)) (node (node (lf 5704491033) (lf 878296495538143256) (lf 5704491033) (lf 5704491033)) (node (lf 34637904994319) (lf 9371657643955939688476) (lf 34637904994319) (lf 34637904994319)) (node (lf 1035945575395639430) (lf 13960110160) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 974951)) (node (node (lf 2214830093) (lf 878307491996762156) (lf 2214830093) (lf 2214830093)) (node (lf 1482931) (lf 9298239962830412316700) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 8781388846397831544844) (lf 14698586323) (lf 14698586323)) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454609) (lf 1035953271707844708) (lf 123708011454609) (lf 123708011454609)) (node (lf 33539064438813) (lf 954868679756546112) (lf 33539064438813) (lf 33539064438813)) (node (lf 134705543946405) (lf 114361021104176) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 113811198713999) (lf 3473785) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339370061833) (lf 1135006071808557108) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691421873) (lf 12013649934) (lf 106115691421873) (lf 106115691421873)) (lf 16175194321)) (node (node (lf 10671562903) (lf 878294296783290396) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 8264916049926136627228) (lf 16040452263) (lf 16040452263)) (node (lf 1925325) (lf 7305550239107557474312) (lf 1925325) (lf 1925325)) (lf 16980599019)) (node (node (lf 103364831715482) (lf 963877534318641198) (lf 103364831715482) (lf 103364831715482)) (node (lf 1098979476296319140) (lf 9298239963929923944478) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5839151175) (lf 7231844330904412749838) (lf 5839151175) (lf 5839151175)) (lf 3326223))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 1351717) (lf 837753103238774808) (lf 1351717) (lf 1351717)) (node (lf 103916399665309) (lf 1135023662652391508) (lf 103916399665309) (lf 103916399665309)) (lf 16175128745)) (node (node (lf 114909770817679) (lf 3539327) (lf 114909770817679) (lf 114909770817679)) (node (lf 101716705222793) (lf 1135030261064368224) (lf 101716705222793) (lf 101716705222793)) (node (lf 1597507) (lf 891811143516471332) (lf 1597507) (lf 1597507)) (lf 2056437)) (node (node (lf 10805780631) (lf 878294296917508126) (lf 10805780631) (lf 10805780631)) (node (lf 62126769446957) (lf 8264952078723155656732) (lf 62126769446957) (lf 62126769446957)) (node (lf 647239) (lf 96766150443016) (lf 647239) (lf 647239)) (lf 8523833455)) (node (node (lf 88521357615255) (lf 1135014320561684532) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564839) (lf 1080956277062434856) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 6936696432321592819738) (lf 16846119067) (lf 16846119067)) (lf 3277083)))) (node (node (node (node (lf 286731) (lf 3244337) (lf 286731) (lf 286731)) (node (lf 35736342732825) (lf 107215269593152) (lf 35736342732825) (lf 35736342732825)) (node (lf 12416622761) (lf 9372080991117006307372) (lf 12416622761) (lf 12416622761)) (node (lf 794705) (lf 7674638256163890004000) (lf 794705) (lf 794705))) (node (node (lf 684626317392527492) (lf 3342687) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905424130181) (lf 1008893187614048286) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592315) (lf 1112497968739041288) (lf 4362592315) (lf 4362592315)) (lf 62129856929839)) (node (node (lf 221203) (lf 123154966773827) (lf 221203) (lf 221203)) (node (lf 12685025453) (lf 1008889885857742872) (lf 12685025453) (lf 12685025453)) (node (lf 8412670172895966150788) (lf 936856486645727300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8389566517)) (node (node (lf 981886983818403986) (lf 107213658587176) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 132503030800529) (lf 8486511165991677591580) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085556881) (lf 6936669403027247153164) (lf 123709085556881) (lf 123709085556881)) (lf 139654889996480))) (node (node (node (lf 872488965) (lf 3277117) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 1135023667417153620) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325083) (lf 8265096207105371308084) (lf 12819325083) (lf 12819325083)) (node (lf 55531981545509) (lf 107763145932836) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 774704907479523460) (lf 3482023) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503532199) (lf 95667175882798) (lf 15503532199) (lf 15503532199)) (node (lf 12819226783) (lf 1112496869495832588) (lf 12819226783) (lf 12819226783)) (lf 9372026984762366017710)) (node (node (lf 10182836931263069306884) (lf 878307490654584856) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11142328850567662002214) (lf 756690504137375772) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 44535120453641) (lf 15972810803) (lf 44535120453641) (lf 44535120453641)) (lf 2023639)) (node (node (lf 2214830093) (lf 1008913530458210348) (lf 2214830093) (lf 2214830093)) (node (lf 1482805) (lf 9372080982320913285148) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 7305757406889440149516) (lf 1744981) (lf 1744981)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773776) (lf 1144039662764933220) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977629) (lf 1080969471201968192) (lf 35738221977629) (lf 35738221977629)) (node (lf 13208400242012121219110) (lf 108864268189756) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 927828394321764486) (lf 3219847) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 10920724719606218145800) (lf 1026926277821235264) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953575601) (lf 891811142845382682) (lf 12953575601) (lf 12953575601)) (lf 132507191877809)) (node (node (lf 14429642899) (lf 878304192388087836) (lf 14429642899) (lf 14429642899)) (node (lf 131403384938639) (lf 9297933718055750565916) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794243) (lf 7305604282303086018568) (lf 1794243) (lf 1794243)) (lf 17114816731)) (node (node (lf 18144022454287) (lf 1080971124630487086) (lf 18144022454287) (lf 18144022454287)) (node (lf 516135) (lf 7822194198753371848744) (lf 516135) (lf 516135)) (node (lf 14430036119) (lf 90169483231246) (lf 14430036119) (lf 14430036119)) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (node (lf 55528894275619) (lf 1134990678645768216) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557138605) (lf 1080987063925211232) (lf 106115557138605) (lf 106115557138605)) (lf 131956832239784)) (node (node (lf 114908697043081) (lf 13086818315) (lf 114908697043081) (lf 114908697043081)) (node (lf 6789194545579406164104) (lf 1135033559599251558) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 811075) (lf 882802288551682096) (lf 811075) (lf 811075)) (lf 2056439)) (node (node (lf 12416458905) (lf 878304192522305566) (lf 12416458905) (lf 12416458905)) (node (lf 11216124826914795126824) (lf 8855274910680699322396) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 647183) (lf 7674728314962298044424) (lf 647183) (lf 647183)) (lf 17114816703)) (node (node (lf 105014166282383) (lf 954870335869190202) (lf 105014166282383) (lf 105014166282383)) (node (lf 2023591) (lf 9298113868637915480104) (lf 2023591) (lf 2023591)) (node (lf 8389304349) (lf 7231916395095520575514) (lf 8389304349) (lf 8389304349)) (lf 3211553)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796184) (lf 117660831105096) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12416524441) (lf 864786790799114286) (lf 12416524441) (lf 12416524441)) (node (lf 1843409) (lf 103364830920736) (lf 1843409) (lf 1843409))) (node (node (lf 756688309946753156) (lf 3457381) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8412526040113757855906) (lf 837761899331797032) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341807) (lf 1112503466297262088) (lf 4228341807) (lf 4228341807)) (lf 69826438324327)) (node (node (lf 10403111059) (lf 131951059927051) (lf 10403111059) (lf 10403111059)) (node (lf 12684992653) (lf 6346391615862070296604) (lf 12684992653) (lf 12684992653)) (node (lf 56629748359175) (lf 13154312260) (lf 56629748359175) (lf 56629748359175)) (lf 16980549845)) (node (node (lf 18143888236557) (lf 1026927928699289640) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855234388183685070992) (lf 9371954881531346681884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1008921229322190992) (lf 6493974566855176880140) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162371))) (node (node (node (lf 106501) (lf 3408193) (lf 106501) (lf 106501)) (node (lf 106113677893785) (lf 117660831383638) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 1135009369000837178) (lf 1548349) (lf 1548349)) (node (lf 1603336999258325028) (lf 130852890460196) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 918828892453707908) (lf 3424627) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15503515783) (lf 864790094165835828) (lf 15503515783) (lf 15503515783)) (node (lf 35738356162593) (lf 9396215820) (lf 35738356162593) (lf 35738356162593)) (lf 9372022478413690945710)) (node (node (lf 10182981059645553180676) (lf 1008889885857701912) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11879702671) (lf 9297915703657241051164) (lf 11879702671) (lf 11879702671)) (node (lf 1477224663142154248) (lf 5239505895649074839560) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2056315)) (node (node (lf 499741) (lf 107213927415852) (lf 499741) (lf 499741)) (node (lf 93091568025198314593337380) (lf 810734799177547806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433477) (lf 8781532961585907662860) (lf 7852433477) (lf 7852433477)) (lf 3260685))) (node (node (node (lf 4764803079) (lf 3490121) (lf 4764803079) (lf 4764803079)) (node (lf 2617548835) (lf 1135039060579942512) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 131949449314376) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504007367) (lf 108864805060676) (lf 15504007367) (lf 15504007367))) (node (node (lf 79724190736521) (lf 3441021) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879653543) (lf 139647641436232) (lf 11879653543) (lf 11879653543)) (node (lf 106115557105825) (lf 1112485875721568288) (lf 106115557105825) (lf 106115557105825)) (lf 16174948529)) (node (node (lf 1253401) (lf 963877533110681628) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 783712101901647900) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432133) (lf 7231844327605877866504) (lf 14027432133) (lf 14027432133)) (lf 2072701)) (node (node (lf 2214846479) (lf 878307492533633076) (lf 2214846479) (lf 2214846479)) (node (lf 1515699) (lf 7084360464600666636328) (lf 1515699) (lf 1515699)) (node (lf 15101255833) (lf 8781442890692871716878) (lf 15101255833) (lf 15101255833)) (lf 3375385))) (node (node (node (lf 22541666164743) (lf 3408215) (lf 22541666164743) (lf 22541666164743)) (node (lf 55528894341157) (lf 810733704497758236) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 9372081028500401651824) (lf 139101174472877) (lf 139101174472877)) (lf 1925227)) (node (node (lf 97317584773257) (lf 107212853870620) (lf 97317584773257) (lf 97317584773257)) (node (lf 12550791331) (lf 6641530511643681980440) (lf 12550791331) (lf 12550791331)) (node (lf 1859779) (lf 891811144321777712) (lf 1859779) (lf 1859779)) (lf 2056371)) (node (node (lf 32437673631771) (lf 1008913529518686238) (lf 32437673631771) (lf 32437673631771)) (node (lf 97318524526737) (lf 864776895194464284) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448463) (lf 114358336749576) (lf 14027448463) (lf 14027448463)) (lf 17114833137)) (node (node (lf 720663361889681550) (lf 1035935129162006586) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4362543157) (lf 9372080988917983051816) (lf 4362543157) (lf 4362543157)) (node (lf 191323345518620) (lf 7305793443383040573466) (lf 191323345518620) (lf 191323345518620)) (lf 3391779)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516225560) (lf 131954482479176) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11585104751533025091634) (lf 954858786567913518) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1859683) (lf 8781532972581023940640) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3539303) (lf 1155085) (lf 1155085)) (node (lf 8412526040113757855876) (lf 1080956279210246184) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341871) (lf 16577003528) (lf 8523341871) (lf 8523341871)) (lf 61029808201775)) (node (node (lf 3556974611) (lf 138551552508028) (lf 3556974611) (lf 3556974611)) (node (lf 103915460010125) (lf 8264852999531353325596) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821735768159698950) (lf 1112503470458011718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16443416757)) (node (node (lf 4093878299) (lf 1144021519011135528) (lf 4093878299) (lf 4093878299)) (node (lf 434227) (lf 9371972895929856196636) (lf 434227) (lf 434227)) (node (lf 1080987069898653840) (lf 7674566187574735667212) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3514795))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 123708011454621) (lf 1080987068958376032) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311931) (lf 9298194943326812946490) (lf 68723839311931) (lf 68723839311931)) (node (lf 125909316706469) (lf 107763951239216) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9961593105864873598986) (lf 3375481) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26940786663433) (lf 1026919680751468596) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238779568160) (lf 882803942785318926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 202317723713584)) (node (node (lf 2080563219) (lf 107212585238552) (lf 2080563219) (lf 2080563219)) (node (lf 105015240155279) (lf 6862963500321660567580) (lf 105015240155279) (lf 105015240155279)) (node (lf 1486246156383567882) (lf 7231754255613330292744) (lf 1486246156383567882) (lf 1486246156383567882)) (lf 8523833451)) (node (node (lf 103914386186381) (lf 878304193596047406) (lf 103914386186381) (lf 103914386186381)) (node (lf 134702859460773) (lf 8855392005370522796062) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916741) (lf 114358605185036) (lf 14295916741) (lf 14295916741)) (lf 3211535))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 1351843) (lf 1144052856904466556) (lf 1351843) (lf 1351843)) (node (lf 106115557187765) (lf 9298194957620464107604) (lf 106115557187765) (lf 106115557187765)) (node (lf 131407143297191) (lf 114362497499206) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 88520417992841) (lf 3383707) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879653541) (lf 1080981567977685078) (lf 11879653541) (lf 11879653541)) (node (lf 12953526449) (lf 10738393120) (lf 12953526449) (lf 12953526449)) (lf 1007699)) (node (node (lf 3825475609) (lf 1080971123422527516) (lf 3825475609) (lf 3825475609)) (node (lf 62125695688745) (lf 783712105122873372) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465223) (lf 8781370829800298774536) (lf 5436465223) (lf 5436465223)) (lf 16980598973)) (node (node (lf 34636696870927) (lf 1026927929504596020) (lf 34636696870927) (lf 34636696870927)) (node (lf 2023609) (lf 7822257249148155150376) (lf 2023609) (lf 2023609)) (node (lf 14363033752) (lf 107761669537806) (lf 14363033752) (lf 14363033752)) (lf 3522841))) (node (node (node (lf 9740205152082650513412) (lf 3244381) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 88255274414894044026257412) (lf 1008892088102420508) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905971869) (lf 806229004821676040) (lf 139100905971869) (lf 139100905971869)) (lf 16040943843)) (node (node (lf 6493974569610265067656) (lf 107214061830190) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 128655344107682) (lf 8264898033328603856920) (lf 128655344107682) (lf 128655344107682)) (node (lf 11953868501719538221060) (lf 1112519961656279088) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9224480056518695862450)) (node (node (lf 102815008792731) (lf 107212987891742) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751783057) (lf 8265096193911231774748) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 6051171644292049518604) (lf 1712209) (lf 1712209)) (lf 17114734785)) (node (node (lf 855771350710796430) (lf 1144021520219095098) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362543145) (lf 7822257251347178405932) (lf 4362543145) (lf 4362543145)) (node (lf 8523620383) (lf 108861986488346) (lf 8523620383) (lf 8523620383)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p37515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d61d484ab0869362e0d88d8a9fdb0d341474d8b837206946c549a1930a269c1ae89a09fd70ea421a47e18fc204c446687c89fd312e41b84fe78d0e1bfa041c56701053f9618a8ec49fc70c547f0c25f05fd2276462889c9fbf1a0c17e4fdd8b4a1bfa7edc157025d3ede3418f50916b22d43714fb380420a627cbc34d0d063eca793c34d1ee5020e0418e4e8f9717cc29ec87d10cd020e7cb8fb70c2e3edc041853c8f77233c3e540838ab21574793408181060004040453d9f6e36ec7ed8e570ada398c365853d1c46039c2ce453d83723e0c29e803b014e1ecc46787ef0f7620cc44284b90c2208842f981570b5e178a7edc55d1fb31b442ab85949faf0fa42724fd58f6e3f4e3f882209fa31b1c2ca47cd917a1f327e7c7e1119a2102793c0dd1e4d21e646288789f9b097c14d4fcb89ee1a142aa4fc98d0e1a1437f4fc78da2165210bc2171f8b1f8446687ec9f87018406b80d09f830d347bb4fbf80c2010c06b80908fe720cc3f94fbd9f7215527ddc6c50f153ee6340867f0dfd3ede2b08e5e9f6b12e410e4fb38602008406a4fb189a21e527d7c41b06013eb627880470a1539862b0856d1cc13eae087812e9f5309941804fa7808a05ac17080969f4b1ba437987629f471874365859c9efb01247be4fa189ee1bfa7cfc6831f353e760ab807a9f370c545ed4f9984be0be27cbc56f1bc13e560ae807a9f27097c14a4f8f83763e3c0584f91882a13927c7c54503153ca630e8f289f1b00640c74f8b8aa60c027c4c3151d8d3e1e0248f7584be3dd27c2c06101c63a0a417c8a5105d3e0e1848dba9f0320cc3dd4f7f8042034278ac53d1e293df618a80b69ef71b143b686b28fe322943f84f798d063d4e1808f5305f921f6467887c9eef1a0c3594f75862a0a527b9c0d31ee3035403081089edf0d343418bda9edb018406b80ce9ed713c42ad804b0c8a142a7b4c06101be033a7b3c68306013d9601780a29ec720444364f618a8e0d1413182fa9ebf097c0154f5d81ca3d6e1a180d09eb300bc03f4f5789b61e3a7aac1971e6e043c78647e7914a1f9a7a9c25f06413d4612f83009e9f011c0494f4d8ebe1d8437f4f4b80ce14927a4c3131e8f097c14c4f458d8a1e52268c4d109c20fca7a1c3ad075600aa7a0c16f0bc53cfe32c85249e7b1e54354878e9e770d340684811911a204279cc8850be53c2601d8f089e6f026401b81a701413cd60f681ef07e53cce2ad80b69e6301342864f2f808e1432796c7390e4a1a543b54f2b874e10441e24f298d96166a3dec7bd119a1e92793c6d10b35218e431853e9e4b210c4334f2381463c862c38f1f8f7620cc43747a9917a1ea2779c4130125237677988dc88430e840bb84209e3b0e842104f1b906a3c6646f88dc9e2f07840bc4f15821e05e2789cf0701453c463df8843919e210a787c09302053c360bc8f0b9d161ec2784c0a109fe3c1e3dd883310913c1642788bd0f813c0e44388cd10c9399e3938e66907b20f441f88da902f231440b482791be209a780c1410b42172a77fc16d011d07ee39183fd03f53bf625886b09d3b0b2c1ea8e9d10013bee38c83c69df30a8c7744d9d9b3a366c2958d9e9def06846f44ef5874e11cc206871907893bce46f88be9dd3101c3918ee89de33b9c1674805915e2012777c839118723144614eed82c63bae3cf88c887930e9c1e44ee9859e1ccc773c805115e231a772c3a7081a0f12771c4070e460e7c384827103f71ccc1db8815118107de0fb83e903f53b860d08d8a916708643d988cf0fdd1e863d0883c8fb323143ec47a38f4622cc371481591aa205240dc7a310360f5276fc83910072314401489991be2262456c8af11591f6e20282cf02c6201445787da9dbb1d1437f4edb8e3a0f1a646c16d01251f762958c8c8f3f1e7c3ee4ed987521cac3a886fe9da71c9c3108ed287870e9c1e143c7874e0f1a76bc73d083f0e8420f4ed584e60b2a43ac8df10e93b4e28a865097b7097c17d4bd784ba0ae23e7c8a50f9d0f061d383c088872cb45eb844317b53b4638b87629d9f1244766c4c31d970f5474e88349d93012c0584ec780923a1a26fc4df099e0fca422c8bd108939f60258e7c8a4b13cc2924ec58096156c0594ec3863602ca760c039060e028c1b78ebf8f66233c4064ebd819e0344048808f02a212bc75dc4171d013ae619c86b09d6f17dc75ac7b71d67229444047ff911a1ffa758c42703d60622757c32901793ab62bb85989d0b00e474280a29d5715d43638598814702640514ea581ea3a92754c041058614b4753c05700fd02f604d80bc9d4b0c447434ea3866e0342750c02100363a7e175809090ef1b8c43b88d51169212e466884a9d3b237c40d4e9b85ba024274cc029004219642924e9782ba086274ac05d01793a4e17280909d2315d42cc4e8f8f623a3646687bc82cb05941f94e8b919a1f82744c7e3119e1efa743c55901653a1613e87fb8f6a22f43fd4e838aee03422cfc5470a9a165a2cec59d0a82167a740c72d055e0fca73fc4ad0ea210d2147c57d01a90a0e141828f005539f62ad850a9cf7124c10684c29cf31cac3558e77856a198273ac5d10296178a739c6210c6939c60548235039539be1c280a9064139b61fb839f04ee11341db4e6b85d20b5c1f94e6987ee10e425e4e678c42193a398c7230e612c2e1fb84011615) (ReplayFast.packedGroup 6 0x41ce0ce9072a19f0c1c75490cd9ff23d92865c1b50b722312864c5b90261431e2e285e0a18b20cc33e50bfa17e0dd284fc047213d430e38f83c4a183186c3ca50bf896a094285ec61b21771e5485cc7930e8a1dd285bc4ad0ea21dd2412c63510e6209285ac0cf00d20fca859c26505fd417e2b8905ea163043c857c7bf0fc622320b5c5bf0b821bfa0b2c16b02c942b67c080a0a157212c42050a984e61402853c4a91fd542963d980a0a14716e427f508fa11e426a850c049063602ba046c2e50119427e033808ea13b186c2f1509b821e06840bc47538ea610d284cce8d0175425e3f387c30175425635c82bb0735424e15d836ea1231c6c2e1508b81e20c44845801b015d423e7e785a2a11b1be4324508b8622403a844c6c50d61421e32c8520a10b142c28485bf0e3618ec37f5081807a4202841ce890181420614081350c5a16bc287507f80ce00aa83ec11d005541ee284808f20f31754291507785f60bf412a841b0f361f940be4faf84aa3eba83ad0370a0141ce0878178a0e31504058506f8a5a13fa836c16d0129419e0249066a0d721ec2f9506381e2418a834c5af0a11419e18a80ae9d93156c764506589c60942831c3111d8941862748862a0bf01447574fef84c23fba82ec5c520b7186c2f050598a3e17142ed505780ce20fa82ac4bf105220da829c5c50a3d239e41688e68c8f006c17d463f8c7e191c37f45a38b72140a088c5b30b8e04442d1416182c201ea828c01104f9413e28f864b0cd541360338090a09716bc2f95049821e05f2823c04505ba0232822c6e3105a107a821c02f01414106341903f8af21964358503d86660fca80bc0510175404e2bc85229fdf18f432a862a9f8f03941a1857d01a53f060288f9783c202ea7bdc05101793d7e2a682fa9eab15ec0368f3a9e5315ec03680d49e2f05b42f04f0d8cb60ae2784c03701453c06051800101793af617280929d3b0ca474a4e7583c2223400480ba85cf01b441f42d585aa0b9c1f94e698af601b406748df8f623a3405e48d580ce13cc7af48d3883615f47cb48cf805e3a72466c0611d79231604c8f08917b02747aa48bb8e5e39d245cc0371e1922de2af9016916b157c80941fb8e1207ea457c30d207922862ba8f28912f15f47f748958c2e3f1a448c6811ef51ca63948f00911b027478b46518e4e1942329c7270ca51936393864c8c9f1c9c32744ff89d213fa281c4e90a051406274850088470e84211441d8742107239ac7230e691cce39187328b971ca42e5476b8e4a1daa28fc4eb0a3d05f604e817c82f702740bd451989d6146228ec4eb0a3905e604e8178817f026c05f43b7873e0eda060c09b018102ee04d80ba8a3713ac28d4887891e39a2050c0990141029604c80a4814f0264053485b8afa3f0241fc5791e7d20b641f882c900f20fc40347df907e1f7a419c8c510b51fd646287f48f3b20cc3ce47eb90661faa3e9c8330fa51f1e41987c6903b233c40e4015919e00523fcc8cf0ff1215e448885690e722bc44b4855915e2152438c8d511691e6646a879890c32354469485f91aa2252414c8d51051096e46f825a9013237c4044831911a20c2410c8bd1041102e45e840a828722f40a1479b917a1e6a427c8bd109d1fde46687f68f2f23343cb485d919a221a371c8bb0dc5216e45b86e2904b22e4371467d914219f22d1c8730b45208643885a28a7f218429f481f90be14fa40ec85d0a7d1fde42d853e8817209420543d590420f523fac81f07a91f5640e83d484b71fd412d47998fee096a0a1c7d5028500563cc80148f3b1e7400a479b8f3600523cbc79700293a562b5809b1d293cbe2788f2e9e5b127c7964f3189e23cc2294c4f30a51148627985209617100c58547758e561dd22d6c4f50b5914262788508823b0eb408e43c5874e0f1273bc72d1ced198639686609cdb1c4c736452789e6149a291c4f30a4518ae27b862a8a0f13c4283450f89e2143a286c4f10a19142e278850a9d3315e474c45d18e5e1742805c57d201539f62788e7ca07b039419b81e901a615345ed503b81ca2296036857b1d45228e451888b914a222a786c099033a043c78680a685eb009417a818ea0730c345ed503790861e9a81ac30d053140ce3698792a0630a5438e8ee4a05f0b7c14c502d8af215527afc0451ebd40ae19d83f2914f223445350298c76190437f5027861a0cdc12f82f917b61534343843501a509a6134812ea04b15f41a186b09eb715f47ad501181ee4042811c74b05fd408604d87a70f7e01f405d8157039a092a80dc0632035407e266901d86820e6a80bc099202d406e03283f29d3b3d6403e84051d39406602180b0a02b14ac01d90150b11405e01790168f5f20cc3d75017a026405643387b30141404e2978588a02305b404bc2eb012b025400b8096a01f1a0c19c82faa01b015c7ac429f85c60fca14bc29f00360a5a805c06b069e0342804c7150ec5401e0f883f29cc3159c730500585da0fca801c8bf0e61208e1ea883f10451f8e46787e2a0030c547b74fff80920a6a7d4c6851f513aee2f186751d7619aa7fec6750ce618a43304ffb89e2155c2844de79bce36640cd8d8e9bcf06bc0d18de69ff31e9c3d9c8cf0f653fde278804d0a153fd60ae807c9cff0ea473f4881910222944234ff38c3a16727f8c34907e53fbe3b883510d65)) (q (ReplayFast.packedGroup 6 0xc2c715528586120c1c71652839b624a061828da4a4ff12bc2558f669dbf12441ae82a31dbd49f61ae82a31d9d49ee2b280be818301742b580c0a4f315942c452778e061d728cec709233949d639e875ca4e7230c4555271904e2342937c03b1e2613fa936c55f0b1149ae396872b0d5949a6019926780a201fa932c5530a8a02dc00d82fea4c701bc29252618bfa161a92fc10f033e42ba92ece8d1d2942be85790f8a4b7331c74a8d20a4b3406c04952578032005c0aa4fd18aea3f4284cc05121321ec292ac1cd0b8a1822929c04301d6023a928c1b5244a3ad675a85f2a49f48a4295924d90ce492e421907aa493158440e524780ba1472922c8cf1ec9490e2ac80dd016145f60ca917ca48315642cc523f8a8e0c0291ec03b23b148ee0478091055a45ba91cc5770b2d48de26b8398a46b017428d5233808e2332570c04715c148c68248135088a17e2917c61b09b6094a916c7eb1109220644085f2a4573c7c2c548cf805e01447bd80bb1eb201f424e813b06ae0a8c46752298a56471a913c5470a8a10a40c7802505fd489601b9223836a0282910c0570a35487e79284fea43b00ec0504f1582ba065408781310f923a347458f14a0e3010c8388fc29dbf0ffc76f521b8852063a90cc57d1f85485e3828730a42b01e47744edf859e3b7c26147498276082c0b147478e8e1d242aa5213845603140fe5211893e1daa907c35103de034a906c52b0b0d482e3419038a4131d0478e520789423faa902c06d0af60342901c7390ed5480603385230bae023a775ceeb0e6547fe24a84bea3fb124c25f51fb8aae3eb28fcc47f1e5547de0bf8434a3eb124c8f9c4030e6647c677784bea3df15942c491cd017947b62b985070a12198c00b8524a3d703c405a502f809a097c322902ea3d3000405050278c1e161a457c8af204d47068e088b4a37f06bc8df91c6a3cf12cc3ba51e5809e033a8f1c60f0be53b0e0248ec29033201440c4fc78d923f1a8f0c06909bd477e3998eef09793fd60188ff4a3bb476c78f91c6a3b700bc8ecc1af0141475e8e28586a3ab05bc0b383f2a3a742643d251d189c6094a8e7d09910c947363e3886ea3971fdc43251c9839e02ea8e3c6150b0d47163d7886ea387015c888c02f222147064278868a37f3c7c05051bd9e3e028a8ddce8d101546e62b781d7017d3ef62798fbca36f03b485051a78e3a469a876c68321d943a68748604a36b1d2c7f551b181b646c28d9c2bb072d46c61888337016603442a3802105f546be4218500a35b208c46551ab80ba15ac05d51a98b9e148a8d3c29107853db67b684af1f85469630291a38b8a148a7dec5791f79468619480bea33f02a417d48cd8af6019c29288cd0a4545de02191769d5f15c4757519d87fa1cca8cdc5b920f646664238eb322ad465e3f1915ca32b211c42487cf0f5e464e8c98130a14700fc02b852d2145464e004807ca1473fd481bd03720f700fc8514ae180c215ec83d4add95a22b7428a8ae0a32321843ae518f839a0862765cecb097946360289188a3171a1c0b5518983ae1844897518790fa455a8c2c7e12135460e28485af2303455c88c917f8f8e221278ac0511e2945f601880511fea1e9c3d287e31d1a3c528bdc311016d45e6025855b22ef03b48bac311016545ce301868d0fed45c62dc9156a2ab01848aa500585b240128b7c17102d20fca8b6c17102d23fc28b5c061011e02440b8816905b23fc41f981f3019945a68a2861122cf3a2c83551658ada1fda815c0cf205603428b1c7d31109458627d8a08a2bf05fc180515d821e45128adc34f06a20fca823c06101c2411a7f8c3451fe140ae257902aa2b3011403080e11d35455e30885f2a2ab03847515153839a184410c51518f46453e468875ca29b16bc8a4514b850e00aa8a4c6451e61451e0e888bca28b07440bc426984d21e5a888c1a72221450e1a88f72a28301a403583f2a00f07cc8035111a222028289fc6770aa944d60479135012544f63d8913b9d1a448289cc1cf02f244de7e28218a12f073c84b8178a26b0bac082513380420a6a898c6b30cc61ada897d119043244b63f887c2a2570114047809305ba0412894c07107e5449e3d891259d1a44662b791189e2b073c78a80baa247043c098512180ba15ac88c511f81763a3c050511da236028281ac25f2069446e3d88e8d2233075c05d511782ba298288ac05100f943d687a80a0a2271ecc79b51118f6a1ea47fa510f85f60bfc156910d89520d4a885c04301d602c2884c6590cdd3c1e78385a2a20f1f3c3db51058cba149a881c7cd0fc9440618380a2a1ff099431550fd8b8a16bc2ef50f3a1e63a52046c045011943ee19982faa1f315bc0f080bea1ef037c2be900b1e6a3da279dc57d1e753d762be8f5ca1eb3c1c28050f38f7e1ecc05150f1821e067444650ef8a3a0c8c32586b0a1a314b486850ed869a0c02875c62d0a0143a640e8888a1cf16bc2e685aca1cb179c219818ea1c7417c3de807aa1c315bc7bd426184c2195c31550df804a0a62866c307058643348064f058a3a3c1474a50dd9eca3fe47ac50db82de094a865c4e9219543660f480d4a1af179437f4fc781ca3f1c1a1900b03de07b479a8e6b09ba0e6a86ac057005e1ec43da884b0f52211428e900d0a0213fc31082a50c9e1c44869c89b10be18d2868c4eb2195) (q (ReplayFast.packedGroup 6 0x377c833c1e120cd490e2ac80f30161419e3df87e321352bce2ac92b91cb508a630a858a819315c42b28e5d0d96396a055c0ab1bf603242ac924281571b4c71f82291c3a419c0c980ab0c1a1ae40df8af31c9a057425c82210fe221ac9b080dd1f11032606480dd248708a470e90670156183435c936110de1fcc0e8934e819303247268af300920c7c05940c98da638fc1148e1d20ce064c055860d09720574064422981b22bcc02492ab0156419c1148e57037637ec57981930d72151c2ac8e5b267a22d2833d2431c3a03648338af2a48702ac30686b915e60124921936110ce21bc3dd87e30fe64ab40a68049016e15143698e3f0c1a07340d5935f1c9a00c40ae8221096a1e0c2458489075e106c09790490216062c6fd535f8c1a431a956c31515e5465e18f80b6819308848cb87ee81572bcc18a86b90192037406c8e1d26c221bc3f98e5b0c2a02ac57980490da638fc05b8193269e07446fd81bf1c9a431e0ae84b9044102b602b852f1fe902ae06480d91c3a037472d86d31c7e1ae42a080ab015a18540d58b470062057495683632652431c0368e56a55b387430a86b904421fc4435930aa18f00c435c8b312652395c33385249d2f1fcc0a6c1ab1d2d032657980490d72345468c92ad0a82150c2a385591cb60c547cd9067068a0d2412f8fe3069a064c20d8e5d0ac6431c0e6817f019237ec015817b029a1f9c1f9886b05c622d414c8e570cc61492863c6b91a2a346473480cf1cae013c034852f116a0fcc43282e310960a5428d8411218d4ab69568af2a6b3105c1774af39c5e00cc3698e3f05861ae49ac8e1d26be037472d86152652395c2bd806d0a4a148c2e2936110da2194408885d15e6158430281d1039a37ec06a832306de0dcc18282050cce39340df8b3095e715ec03685230b8a149472d86150da638fc35c85d70ac218140e881cd1bf60354191836f06e60c1410282090cce39340df8af2a6c34c2c72d535fa6be396c2bb855925c94d7e3698e3f26b23874717803305861ae430a93291cae15ec03685250a46199c54d85d714c70574531532980ae14bc99453599c5e00cc3698e3f05861ae406c93591cb6183c2b0930b10ca21a442e87a926ba395c02b852f00fd4d762bd806d1cd2148c9adc1cd0b8a18129acc0d90aee15649abc6190b2d4d561f682eea6534ca445a53538c2638729a8c41107814d363698e3f0d720c0c9a6836f058638ba9a7c1931d2d4d363698e3f0d720c0c18f8fe91c994d268898866a68f4d1c0718e5b01be035c9a4534b8d061ada9a4ce1d0c2636d479b87b310ce1ae4984534780da15ec68a8d19240a39a425785230a4a173c15a83f322de4d161768094a61f01b49875343885e0be29a0c5c50a514cfe0ab8220a67b219c3f190492677106c7f1453d8a7a17da8e5c551005516168e585849ebf0c447af41d380b2074c05d51d3a3a601f299cc16d1c393ece00b8fb2a66f15a428e5035808a40d299ac5731e954cce44787c701754cc62b98596a65f00940c7532d8c1a0942995c56500a21624994d1c500fd4c9e29788b5238a4032741c0611d053a1e0218e86a643064401282f8a63f3cd4066459f8c1a345468c8303264236d418383091c5e39342cf931ea64b02ec991c7bf1f4f1ecc912459f808a097c0b6808f0b3e3e9c17f842520354c86181804301d63a1c98fc60f1cb54c760e0831d015d079e08b81e703154c6e20783c0a6330c5c98bc1c1015d4c560d88fb4a6270c4c5ed5311a4564892987c57b10da2194453885d0c0e180c0e685c501aa14a4191864b0d4908a611e82291cd14c3606a823301a14c2e30793098ac2162a983c5610b114c1615293038c421942980c1d725454bfe21482fca363155c7fb48258cf62092877c05d1d1a212c87780bc9ebf036c19b91b10166005c00d8f5f01a146c619b85410a8e191c8d852fd89720dd297dc55901ea3b0a971c04301de15cc90092e2a5f3010c96d52f780860c5c74341ad835a029a97ac0350a6213fa979c06101ae3f0e7e18f6d9eda48ea978c5570a0d469642e8e8d0c2244640eb804f23494bbe12f842905fd147602b851ca5db475412852eb8c2e1672974c6e90b854b9e30b85e2a5cb185c2cb52e38ab203bc2cb52e1835e42b62fb90ad11094b7e07e859ca5bb046c2d64f0b9e16028275aceb5014944160389104a25301bc89452db8ab6142296cc08b082e05ca96bce750f614b562b985d0a5a706cc0d38e168a1f012c28752d180a215948ebd1d700f94b3e45d85da80ab015440d52cd8ad2146a965c2cb25933b9c39952c79f9a0c82962c86b0b0d4b0e1bf82fa9e433c84050502d89e640b2960c1a7035236c295fc06d0af6148a843c579210d4af61c68674a577175c29152b98aca162a95bc3910ce94ad642f88c0a56714c42c35133802e44ca958c5630d761622957c56b24694ab602492ab862a02ca954c30b014d4a9e53d8a7d09f62a02952c7070e654a8e02891d300fd4a260878037251205f2941d28525054a869428daca53f05240a2802aa53b14c401a807ca53700ec05152998aca02f294bc6c50ce94a561a3834b07e54a4e31d865521fd39d67458e8d0ade39d2948c7e710d54a3e2048eeb9dd6058a87ac03b21e94a3632c8672a517053c015429b84be011414d52898fce1edc05352878e3e0f1a942d2851c72) (ReplayFast.packedGroup 6 0x1f9c3db921ca80b128c1a9540385ca0252a00c69b0c0d4ffe34a86069e07183c347869b26163c0c30353fd8d1e02f29fdc0fb1d3d4fe619c92fe9dfb3bf4356537f808a4dfa9fbc1eb099a093a783c03b1e0e48929fac60f0b154fce27488c4a7e31ecc9f7c86726154fb60238f2f0baa024a9f5c55b1d854fa62dc8134a7cf18542f94f3380963cca9f2c15d025d4f8e2ad8faca7c3015c94e53dfa49a471a9eec55f0a5e14728cdc1ab23353ac60de8eb0a7b70c3c212833505f14f6621282fca7af184492853d5910a3e049124e8381c63a0a91cc60d24713a6e0228e9aa7a70ca476053d1a2de024a9e7c2291e3e42fa77fc06101be3bfa838c0471d3d3db60308043016241c42a08f6ca79b15cc291482b918620aa9e5c02905f54f26021831101da02ba9e3c18b0a96033a7fccff901014f162b09026a78716bc93753c18ac2471a8c9c05122313e8627a8fa0a2bb06548ae4f3981b63d6a3e9c6150a6200d42dc815d03563ce43d787d32325448e0ca9122a77f00cc1619328a77b15cc2cc518ba55a3a527e5c4f10aaa3f2c8c551b3864646ca9ddc6830d923ae28d8c64523614ee62e985209d231b3c74853b789d6159c3fb53b58c5a141a9d9c5af24a14b162f985611d664b129d8c56f23494ebe02385088ea7210442488451d1a1ebc43480bd00fe0d7c2c44187830e1d4a91ac52d24694cce0eb856f0c224cca9d6c56f01754eae36a859ca75301840708f5aa25f075c89740c18652030235ac49b0e82107c473876a8d5f1ad42a686aea74f1874079859aa4170ce4905483d8e7220f48ff53998e1649d26f3c70b2731362e6c58de6a74b1c7c79553a385521a4c73353a188a61d729cfc705273b101c399539b88ae09dc1db53998e7a11243ae539788124a929cac4070e6907fe0a881fe9daf209c76b5393904e204a9c8c3ff271f1c248ef538d80f20b3a9c5c7030e654e2615182caa70f100c381843f0e7a12fc41ec83d0eb94e1638483b6a7071c641e15381828e07d29bfc2dd05314df678c9202a6f71cf478e5099a132410a9bcc8351e321daa9bbc861118143e68e690f88ff71fec13f51f38e0647ca9bacf4d0f1d4dce207871d051a0f1a9b8c05900b61fd29b7c10f026943be2b590ee905f20bc3db4ee58e3e3b929b6c4df0f194dae3d4807aa6d324440154f8f83d206ec7c780b1003e1504067523b895e48ea75fc3711d7e029a743c0ef1d0d4d9615a835281571b4405548a38d4a228c3015333a66618129a3c7c7111d03060f0888d1d12030290cc41707e53a0e1a68e82a17f06bc052459f869a4862170c04507720b8414a40ab8d8a396c0558d710da638fc72e85630b3e4d1c6ef8329217e219c436886510fa2044746885d017e183c9b2536786de0ffc1b85365839a02ac6b893471bbe1b4c71f86b903ae387430d816d20b6178c2e285af0c0617cc2f8876503261d5c3c7824b096a136c0758371257339341848db4a17f1ae4985459f9cb6397472b90bf1bbe167c9b24fe9860a3fa22cfc59f015635c40758e1d0ac601743698e3f065202f4746886525714d9672d8e5d0da6395c85f8ddf0b3e158c02e8e3f065202f474688650f7e1ecc0558d710d7236d408291010b1638bc3069353808a0b940b6809320b6178c03193398b4a1742849c309037202922cfc56300ba1b4c71f8329017a3a3443287c510221b4c71f83290ac6167c95c8e1c8b3f158c0558d710da638fc35c858b02da167c8498094a17f02ac6b88061217e36d402180d7011e4ce40558d710086035c68a8d1925e6150480c8193015635c406b80430d72345468c930b10ce1f8c8ae916b1bf542fe2b186d31c7e1ae49b2880d10ce162c30693671c5e0c1c9b485e30bc216949a9860d015635c43698e3f0d72037c2e8906d02a20aec85f5369815635c40b69352a6cf4d9443386b90ac6162c0558d7100c20114172809101be4d4a9b2c6d31c7e1ecc9b28e2f220300e488053658f6600dc0558d7105ca011403080a1034e024406f8e1ca6c3028c9afc3031edd4d36169865d17ad4ae635c82289f2b0fcc7f8842505f12286161830706e902ae0558db5244a1ecc43386b90da24d8202ac2c306dd014e0298054901701b401540c987720b8c14a40ab8da638fc0558ddf00a2228470e86d11cb615949af8e5d0192202c4078e8d0f5202f49568e2f05862bce0198f9481934d7c72e80ab1bbe1b4472d85650da6228403a81071c3a014435c80c91c5e012495680bd269a3a344328af281934d7c72e88a11c3a03246fd86d31c7e1ae416192b906461a0c9b18e4d062e4bfa9b1c30525f94ae636980ab1bbe1b4472d8565114201d40838e1d019237ec02880bd269a4ae472681bf244e02d29afc6d30156228403a86d1020e396c70e8ddf00a238fc35c905f06521f143e08e8d10221ea4432934d15e600b40248e2f02ba0b0c03d4af38166185457952ad86463e7a450c0c91bf61b4c71f80ab1bbe1ae40dd92ad0ab203cc92180b500920c0c71782c3114239749a7d05f065246ea956d2ad1cb54ae63698e3f060a4ae2956c0ab1bbe1b4c71f86b926162194746905f25594cf67468865261542c68588fc18ade3f0295cc7c510221b4c71f86b905860dbc19492ad8d8a39728ddd1bb06dd4aae18b80b4a32f01248cb4f97862e02da064c0ab1bbe03240288f970156)))) (q (q (ReplayFast.packedGroup 6 0x210483d5317863e4c5aa53c8672789529600b8f3aa947010c77f549582f65214298852b29295286802816501294d1606f816d2689525665c8cb51a8636ec06f816d012a39a490282ed2929527e1a686b0a68b4d1487b549d8af61492a4dce7f1ef1526633c8824a92f1d5c3c7549583da3fc2a46c71d07890236907900b02ca02327d5c0df00c205b4046417b82f65234a4a417d82fa0bfa0ccc19902ba0ed47d55495a3363892a49cf8d1c01085e0e8821722b952460d48130a91f51ec280533b8cee4cea0bec41b02f9234e0e688d2a32b00d40ae907b0b7206ac8ca50898a3a15f43258683069a4222a46c17b2909522e43493c4a9130b9c72254838c960aeca41548787da05caa42d24d2789520e362866ca85715f41a6885b28560352a40c2c303f551fe2a38f9aa8fb20fc727547b8c5a3d1e02483151e8d51e60908796a1a71884869864e8773097c18983b905394d2e2be872b0e5a0d349a554778eca1ada75ec0451d7951d60e6943ea8e70b947df547188a207eaa37cee7059951b6144840f08f60f02a35c6bb12353d8e7b1836ea8d33b9c39a45c98b8a177a0acd15d1b25050e25b81d9043a049c10f405f821a017c0ac85c90285519e3b2878ca8cb051c1f9546386263dbaa30d0b70601517e4329308a89713cca23944aa8bb325c79484a509661e3a64bc4b109461e3a0bdc17b28ba14a4647cc8f192e14b468f4c8f8a6214ac64745298af614a2a2ec17b1a561cbc39680610a4e14ac69150e98c2218127b6c6bb261105ee0bd8d270a6214ac64d8d2100c213cc7a18043196905ee0bd90e91eda516a86fc29f21bd516e72f852d1aed49560088134a193066c2f94f6da1d20184a2d80d700863efc7b6808f05ca055c0c992551c4a38d47008041021e45743f287cd21913c361318f0ca8b743a46df545985b2515e32d8672a0d718440d585b920d5514617c80c300550a7e169829ea89321b41144117822e0642874c52b0a6205ec8748d72a81f16bc0ab85dea1d305ec8748fc30afa157429592551c8a14ac7118e631bfe184c35d940f22b94956021914381ae45aa874c52b02f636ea83ec65b17ad3dce0b8916f200e450a0bdcf7328a205ec6df50458092097c83e417b8af601b429286570a46171417384e91c8e34947328d771c4a34a42b685cf0b9a512471a82c324aa380404e81d10c22066c87486050cf219ec444888f10fa1f8c3f985f302f64c5410e85b10b6e123c82254558fc645723f0c15d22ba065408787e0a4ab39942b68e251c8e3e3472884b9060a18440d89455101a22241ba925506d5515643e94538b7217ca932c1d10c09489e04e88630fd645727c6c317085206fc91392651f1a02da8b8c1ab22e143a630890e8a8a33dcc2bd8fc31b7d513e04e87f69ee714c47b98d4328a2359aa24c06d09e60c54024825f289200ac7f882e30532190c37f811d0d0e513aa28c5310af601b429286570c96148c2e282e71aba35ec2e785cd0ac61aec309930910da219440888a710ba51446b08605039a074406a8d5306463fc47f48d6d062e3d3426a81bf08521222a28cd5d28920c8c7f886a10cee1814a2781d11aa5512603684f3062a012412f94490055513e18a804904be3f8c17184330532190c37f544d895607e27b9c57b1f8636b42bd8fc300da149432e86570a4617141738da11b82173c2e6944b0ac61aec6d286132612219c43688650fc6204442e944d1ee60c8c1a48ff11fd245bc8028db10126135400c915d0832364c1dd84290dfe179c0c8544d839a1812a25c06d0af6148c2e685cf1f86149432e804505ca2354049811d02e2401c7f88f72a8933ca417c84ab030a07e27e1c06101ae010c7e1544780c201147a15445867e034c2528398a2970a4c8a550df8032437a294c72d0e5e01b4294544383d20632440c5b9110241eaa20c0e5067e07bc066543fa0f63f3c84d44dd89ba0ba41ce543da37a1622a1dc72d0a5149562bd83230d2a4952a1cc1af22ad4956036852324aa3ca2a1bc569244150d68ae8d50a86715843fb408182ae0aec040543183a205eaa17c3ad0752063a815c0cf03e240aaa16c6bb261550ae0e687650c0d20be053882f08b550a630b8594a84f1c7479550d78bce435aa12c19d0141429e17f90a705f54c263099308a84700940c45421a4560282a0fc01d00520a52a0ec71d078542d679a90b4a8371cbc0a883f2891712140bf848aa8331cb433654178aee4552a05c03b0a56502c9365415a76e2192792c5011e4a4f12781cf1f045114ee29d8f02a4fb0ffc93e50978336425a847c03f211d44e60cd9138a7431c2c9d0539186d24e42780c5651e014c062b79300a453157c9145289833a4a228fac70323e945a60cd9168822313ac08852358ad648d29d3c559274d4e6e385939aa4271c1439941ad805e06b278ac0311e2922be07288aea3db155c8f64821895e484a12dc3a304b51e661d1879889db13b441045a3807e168a0fdc39f03f5504e2ab93bca70b0ff49c24f8f81b23e3a98ec0f12639491e2b59246a5df0c4c97752f781de4bda949c685252540be186902ea413126c904520f8afa483aa08c1a120914b6e2388ee4a50f012c96d450f8ab6143a87fc68521fd47e620892869fdf1c648fc467f8cfe3fbaa07d2910b1550362c4940b9e4a1402a04c4ab028e07f2a03d0f1033a) (ReplayFast.packedGroup 6 0x202412c06101c610d234bc3011f523f9a318c2e51e9113b61618ff922010db60d781ef8c2217da046c06101be02320bdc1ef02f6391a12dc61b0f2505f626d81bd049905ee0f7920f02f60db41838e35061239449e18e0104be0c0c12d82e71cca00ec274819d021e02843d88e8b267619dc0be436d82f600ec05187b9102207bc1b6825b241e0b9c6bb85290af601b427c84ed293a197429185cf0b9a349c1a48ff123aa18c435c861b09a242e47d8463186460dbc1b882bb058612d420c8e35077a186c2e185e289db3ca40e681e911723802153d47900f9096e1b681ef02f6516c6bb8e5f219e38d42768e650c621a5c1848e512786380402b803b013213a40ce810f21ea028446287110f62212c3cb9337054e189412d88930c691a5e01d8569219e34a4692809909d23d9493787b10f6a16d42de884b108a4cdc2808621104a1fda318cd7700ae444471244ed9cbe433c71a803b0d124d842b390d486db07bc0bd920f01be0db47348fab039a07a471a8e01060e22e21b6d20f02da037c100806100ea07bc0bd803b013213a46928d291a4e34ac72f8567086a3bfc04a8e3500320aec16c82ed060e3cd487b8f69019a39942a583231fe204e492b85c51e16029c3dc87b10f6a20443ff884b228a13b41b68e0103ce06440de90b705e2459472883c10d2e0ed45fe436d90ba513c345869706da180c25a932c89db1f342b385190a3e002c004827d04f218c431784fb076604c40b187d709da1e8a785c193033a062c7004581832e3c2c2c0526d8ba2177a907c1ef02f63894469c8d31e6d451633d87f691a71edc305ceb322e116060cb914483df483c29885811ace160403088d30af614a429185cf0c16037c0b68f69012a07bc67c90048c1705ec2c0860b11a613a401d926ca63f0ed45fd526d8af6018429185c50132392470885630c26069c05087b10f66217443391732611234e2c0920f0a563912305d20f0a5652242c0d20f0a5614c493686bb0b0252cc6bd4581a4da483c2c0858302f60184305857b0a52148c2e788d31f56037c0b68f69012a07bc9a491011e4f51d43d848d38c1649b435d817b1e4e234c3db8eb322e2389a7b9c7150c913cfe2d7943891a744044698e369e4f15ec0308f3e8c1749b435d920f0a56398c2be860b02da186c98f8f688c1705ec01d920f0a5649b435d8e630c161edc75987f10f62217435c94590afa16042c1809f1ee63c9a9e3c73521fb23743b54f739c4607347b9943921fa18127b9ce230afa348c690809f02ae3dcc10c81971bfd4c7e2f085e302a24ce2936c17b241e49b4295931f0a6200ec9e38d61292b4fc488053c7a7e24f1a98fc0611f56037c0b6809505764c7c2bd85290a4639a490285cf03de0c8c760934999d2401298fc2bb01be01847198d211a463b0416c82ed06464c7a936c17b241e14ac298809f24da4d240848d731aba35ec2b1861326122194a3ac85d26b94d260bd920f0a5651d4183949511a6382c9a49308a92b0c1c184830300c2388c6908d231c9e38cc0228ebd05ca097c14a817102d20a647f88f9517ae0be40d3866308ce2d741ab8b32a8eb05ec01d93f10145512e1d7829aa4db483c295817b007649b4181830705ce3dbc719526d81461ecc43382e72612388a040c5e3010219d2749ce930b1146f68de926ca86f0c1c71953c7814602841848d6d033a354c9e1c1e91ea94d7e05193198f66529a98bc40d07e5483e865817aa1574f0c2f150458c5a19d2749d24910cd234e294944a907b0b9433a47e985ca4a5a305d10101464d7c7194435808a3a4a0f6c7b310ce4f020bdc1ed1c8e05ec8558f8f03da10d4700453f80924c5a21ac09d086a05ec46990ab29463e3c06c81ed040213a46938d2b1cca516c6bb84f300da15eca4e85231cd2481401a865d0b8a173c2e681cd1e6a0c8c2b683f5208a38d408785b92136068484787e90fca1f9c74587e30c6220443e6853f10f6222409a85f90c160ed413b868d107a0dc221ac17b21560364a52817b21560364805920f0afa3e3c27c934b069a3cec98c80d3240a00840348f67075210d48ea86f50dce17442e185de9f1f4f1c7c7533b8ada513a7abc61b1ead234e0bd90ab01b207b499d801700864f1c6bb8e01286e0734067857d11a63992a1bc1ed02f642ac99d93c7287e380299dc1ed02f642ac06c8f8f1c0251d47348e5f292a3994a1b8d77006a15a408781a120f616e499d88471c6a1f3c09a83b52632394299dc09d09d241ec4208e8b0fee4ceca0848d381b239a44698e5ea92b3e3c700834d01b239a472f80cd01a601842be8d771cca234ea56943f20f617f4469547583da05ec8558f8f28ea3802a1bd4a302f542ae0f68dbe9eab4bbc2148d4f837a154c0c648d3a15650da0f6c17b292a521429881ed11a6010c6b348d39dfe359a0f6c1ed00864f1c29880d90a56354c6b98e69039a183c451d4ab245a426a0f6c53111a63bfc2b08f8f0a5603646bd8d531ae6326c64f86bb00da15ec7349205293a148c0e681ed0646192c32e85c50c1e228c30293190eca22246b6887d034a186c26894970bed234e298852b01b2529477f8f8f01b23d546a7860f295621ec745909b11a65042a59c2e71ae552c62d792f4a95b52b483d53c7802e006406c81e903764f1aa57c1c11da152b64238eb3295716e40d085f2a953)) (q (ReplayFast.packedGroup 6 0x18b432582bb0cd91d6e053868b8a5615a483d884510d2409a134c52b2195029e0538e3501c23584297805704d254dc6ca4269a386382a053c75b014e54ec3458da106160c0c70b83370a5e015c91287b50f5209a47ac468baa76368429780330ad213ac04c80a3287a1ec47c0884b27ba1a2c431553b8a5e015ca9bcff50a5e15a4aa240a79c4a029c6df46478a0e14342a38646aa5f0cdc187842905f12bd64619216835b0744a97915c814f55043ad8569035a05740198057014e0c0c19b91db0f6a1ea403d826985765382053c15d034e026401980570ad213ac34480a70f621ed442587a90f9a01ec15d8269021613c428880e10da653fc33a86731ffa192c1f683db00d60ac428f81730056171428285de835b05740d380331ca2072ca9d830b076a2bd41bb81ad0f721ec43da87b70ffe212c3d487cd0fe2411c09b80110b5e09fc31685070a1a150400b80d5039a086430695368eb755043ad953caa6b184ca0b475b81c21d6c6a14f8585f23dfe2a386870036421279fc42925fe0be42a68f7e8eb7038401c875b1aba3cdc3d887b71d663cfc04c8f850a8e185407094172a6a354a7c2c50900363e12a7ccf4d0f293e169db86771f091d6e2b480e1039653e46ae8d6d1e6e18543d887b71f024c4475980e11932327404c856909d64edc0f79145022219e4347875b10e20cdc460873116bd55163d48869238d550e2979319a6324892aa0ce1d01c235c472d8db5238714bc8e151119ebe396ca9e852d00ae4442a9fd4c520f554f60708d76a22338948888dbeaa7739440e59539876a29dc9a88a60aa6f015c36985db0bc617140ab851f00f6192c15d8672aa6b0cdca99c30f25fd2bd657a93511679534620382ca86770c34a68421b808e3bfa070c0e10676086c68c48a5914a3962a7ecf81111d0386070806120e10cee19d806129fa54a627880471e8553f610d8d14a867152c0c8541783a2065c04c856d0b02028400987b10f662174a1988670c0e1a3498452a980724aa23f5c7eb111d4b068b7808ea2ab268c13a89b086773d7c19d5047807a06a41da812e9f0b0cdca904bfd84ea07ea19dd01101c2018483882eb04363e1472d8e1d1b6a02ac0d395291e6e1edc3f8809502ae45bc19d839b0c262ff25b2c3b504fd1fee0d983b50ff6029a10dcf5f16ca086c6d28cb51972411ca7e806101c203442a6903896cb3d7c808941705d603845b2821b114a36ec2958dbe96cb099c10d806101c20254750816922aa0cdc2a680cd2a420c049a884ab03f205fc6d08db125822d92652cca519460fcaa98c0452a0954be3f188890c0d54b62ec8094aa574d4404a552980c2038419f80cd094a0e6aa5cc3372971549e6988d3507e5549666e8ce107e53c7e78f9228a753051c0fc421b8436432a8acc87107661f5210dd41704353e167c2833b01c215dc8ac93a905d61b5404a94c30b3a3ff42eb8ff8aa47004413f54c38e5a1b9437894c2aa430c3c17d421b81c2229410d4397a456028a10dc0e12022456403093a9066e0344066854d0da606d40e682eb012a055c750803b09f20e5c1cd8303096a0c0485b945b0f16183405387b70fe2086c712852b1c4540c616e804504be40c481a551fa84e0a529a1c3352685547612a8796a79b019c9e64b65876a2d92a8dc55f2419546608d818e80ef09e40048077025d53e60d394f8a34715cc8d15517834639d2a8ac5730b29544ea7f80651ff937160d781b91b8954463258672aa1f0e1c1be82faaa1b3a34425950caa17098c18051afa4d6542a108c2070422474a467d1af119d46ce93c86b924ce46cc7bd550da55e17f48d5550b87e60cf41cd9509894e1acaa7ec33b067e45ba19ec33d29f9541e263901aaa0b0e9c1d58294aa071b5c9755501866a131c1c94eb98d063ae2a7fc72d0ce553f61a083f29e3f3c7c91e54fb9d2a1a4c92354f983663552a7bc0e91fcd53d67358396a65f10a497f82f90aa64cbaa79ce6b0ce94c5e1d39316a9e30ce47b354ef8daa16627bbc3391eed53b618794e0a9d7212c3d854e18da65382a74c6d30cd9539e19b8f28a0fb01ac83e54e58da619d2a71c19d2085538626c839483db07b479b50eb908643aaa6fc56510ce219443487b31d1a1ea4821901704064452a6ec6d309b20e62a6dc3a907560c02a6cc2df0da60e72a6bcd1d0a5a324a965c407259553567ae802106864d2c7e383a91ecd534e1f38660a9a3039445784d7066e0e4aa67c4891df6120aa66c56f0fed532e18c8394a9930ce41878394a98f0c3c8074d47a41e351aa62c8470f9e04daa61c6490ce15306010801b011d52fe0338526a97b195c87f503585ba40d2168c2d106660e4a8e9c05123a552ee39586ae919f1e9c3df88cea9730c3c1c953c389ae4f0aa4bc4d7292d52de07b82dd20d952d63958792a96718b478353618eca1e42931c6d30af21964a59926326c239aaa59c6d3251952ae8ea905aa94b435c0c8504585be1b4c8228f06a43f487c2c4549786320e72a44c7b1244951e62d285c2a8b74d2438a8674a7870c3c1cc536186821dc435753498cea19cc3148648a6770c8c1868394a66f138c996c7930f2a495e3a284b10ee9483e2bc8659277543de36990d58c3a4b7a85cc5490a86166a7fcc06d0a453f9e36892ea9f531b4433a4f0b8eae17a43ca8bfd896a0882449c6d10c2e) (q (ReplayFast.packedGroup 6 0x449402e8d2098ff32f42b28c7f1946014464d4ca39d1a0eac1d483ad017602f40e683231f16064263fcca3196a333c65e8e8d0aca0eac1d48c7f00a202f419181c7063a0be265eccb5194621ec65e8ccb199f2edc6684ccb8c2a064c6658ccda0964a1a665cd150fa6326a65ec865196a010c57291791a4248a468a4b65807a2d92654cec51d920c740e34ca3994632d2652c04315c9328e2b2810f1946425c64d805d00862b946904ca3a2fa3c5429885af250e3452645c3ab075253c2643ce8d28bd2ede1f083e507520eb4583c1fd03112be6298948495ef0c343ee4a65805e15943d887b50f663a343d4886723651f7616e9530822b045466e4743a44a1edc3f895490299160620e8c8b0a5e342a20ec5310fb904560448bb70839044e0e886130ac200bca0b8581032e004c08a811320861ec43db87b31d162174a2787f110ce50c493286070e8608749e0848f0ed614bc47188790b9510761f083e503f203841eb8173083a31fc0e8810f117a45a463d85af01b639a4583441d81c20f941eb817307c207e420e80db14ca39a49e2886710d21f8c3d48ff522ba015c667441d81c20f941eb81730c260ea41d381c5190e1fbc0a681d1194606d420e815d199a088457b843915f1321e1f183e107ae0f943d987e31e6e45746524bb7976e02225f5d04522ad2ede7af8bb694cb036c3098561074e14bc2988beb1a1605749f58ec514ca339c18e83b51a012fae9ae8e69111e073474b4bb7996a03841f283d702e6184c2b083a9075a06bc20e81cb031250bc0e6854f176e3cdc3db8eb3287216bc5834bb787560eb495f806d0b8a00ac302802d214a222220ec1af01c20f941eb81730c26158479b92510f621edc2d7885d1d6607bc3ab8b07257e4d6c20e4b078dfa0f94936441d87520e9c7348f2906ee0dfc24241ed806e3c82044ccd50ac207b4643808919523cdc3d887b71d163acc8ae8ccb083a0184a94917119e110767468cd507c20f941d483ad197a07f40eb81912356152c8d28cf6811302240f68c870afe5552044ccd503da321c0218ae519ee1074044860d07c20f9465e81fd03ae01748d587bf10fa2c1c89781290be52c1e1d483ad032606540c48cca95cb0eac1d684f320fd07b666a83ab075a05740f6852f0a6233dc67884f315ca012c015804f00da06ac8c48cbc95cb3354044860d03da14bc67b815d00ea15fc65481091e6e069c3db87f1043207340eb8e69197907b68cd8cf115ca07b46544ae589e2057401883ab075a012c015804f00fa2b263d4948a95170184a94441d811233542bf841d1516041c6438ae50ba64afc67b852f0bb20e9c5644ae5951610742bf8109190e33541eb83e5074e4a1c678853102e62b260ae8b069517107466a857f15162b245728cf1176e3d0c02188d319512ede66a83e107ca0e9c0308067197a07f467b81d70a562eda572d529250e01840824ac9874e13cc27889d919ee14ac6784a8b883a16bc044860d19aa15fc564819303362a2c6654ac999aa0f841d583e5074e0eb42f988851f022b2465e810503fa075c8c0804312da013c0154ac981ae01846549529247a33c2545c3e107ca0ea41d6942f0312154c0fe80c529b510760448cd50dda1bf40d58a8b02ba321c20e85af0b8654a40278061230232f220ec41d07c20f941d483a7075a2aec2dc8cf12a52011c030850903fa15140c84a8b99aa06ac30683d707ca0e9c53285d902e62aec2dc8cf12a52013c030912f1979107666a83e107ca0e9c66581f903a22a2a044ccd501122fac20e861307c20f5c2728437195233541d483a715922af46718ae70e7a1c3c3ae88d711860e9c55e919d15c9338e23c81af14fd107666a8beb195202241d483a719c633b430a81af15922af453f848f110e20d4413841d1e3f05d40e24ced8c262b325f5cbeb19da0f841eb84e519c7022466a83a9074e18545648abd08722b325f5ccd50c2a022437686fd17d6338c67885c30b722b62671ccd507560eb42788ec9009600ac0df804f1996043c0308cbd0aca425a5f5c08919aa0f5c1f28c8702e60574535408999aa15fc1eb83ab07ca0ea41d6861501122fac0838c8702e606ac3e9815d19e22bec49c804b015251425f5c0d7197a1594021861503562fac027806719ee493c678855b230530be087909697d71bb437e95291e8633c42e185b9144d022666a86150afe1bb41d586fd074e0eb40828ca902120184a948cf11e3e33dc27994470056338c04485c30b723c1c617827517d5555e05481caaaab0184a94817b19e1554e29890caaaa355447344f039e06476aaa8c3811e51463e79b87b70fe2069c8c7554f8e3a1bfaaa6c2190c0a552e42e87ecaa930734a73554790ce519e43e91709ff33d34a338602877b15ec2e68ff8852f0ef43218296a94f2074a5354e98c5a192c15d94e8aa8b0b7ca82553b8a5e355a822c5af250d029e7af80a68d171d5c3c540a78d1641140708d411b3e029c8518db2814f40bc0535045814e4114053868b205e396aa9bc757204f1d943c5468b8d16409c053953701c240bc69f5537aa7654daaa0d5451fe954de81380a7205e366a813c0a7204e470ca9b553d8c2a4c42a9bc0e1205e35c2888c6d30eb5409e053902f1c391d6e3228674814f029c27c875b2221365602b852b10ce2194434884310961ea428093dd00fe) (ReplayFast.packedGroup 6 0x1eec33b8fe319d20ed401e81350b5e4be2671c4ed090633e456b85650112014405e87bf0f6621f49128cb50ab614242d791e3032606dc05b83171a0932261818bb695af0c8c671448395ae120c66884ed011206846448cb519ab4b5c9124c898ab645d256bc48319a213b404180f1196a068c07b8c9b25ae410a241c48309da159404484f101060eac1d483ad0056013c644818915ae073407880bb264632d2644c08915ca326c27883ab075a00ac02784ed0aca020c1d48193037632d482187b11d1a02ec0e681910a8a41a42824ad7811213c41d583ad0056013c276856507523b240c48cb5039a4c92531c55b03764062241c3e307ca13b405c808909e20eac1d6802b00e6120c8bc8cb489070f8c1f284ed0172022427883ab075a00ac0398af719d2348402e84eb0aca020c01c8ad70f62028c181848314c52b5e04d8e8d017a0c8c3fb867729b5120e01c805d07520e9c26b8483032602843d88e8d15ae02f2276c4ed198e022427883ab075a00ac036804f1516020c1f183d7074e326c6908cf90a5e322467482ef00660b0c03f87a70f66440465a80d91d922a540e083b51a09322604484f107560eb4015806d1a422a2c64d804f19aa0c0c6448315196932260178c8899ab0eac1d38cec89db0224278808307560e9c1d68cc701c20394015804f00da326c69084ed19d24fac65a802f19120c0c16f829489db022427883ab075a00ac0368d2101c2326c027803309da0c0c6448f5f196932262af852f0106028c569c7b10f6a212c3d4851b00fa2a9e2e288b982ae416a276c0e10112326c27883ab075a00ac0368d210a5e020c07284ed154d02260448cc711720134023808307520e9c2b28ad3193633a456b8f7b0f7e1ecc8808f09208633e4181819309ae120a56bc3ab07520c8c66a82f906520c3c67c4ad3809632d245cc04b196a013467480891172331a03bc00b00ed22e645c8a638616341245ccd051172159401680a30f623a347bd83230f6a1f343dc87ff07560ea41da81b314c609e414080110c5a04d42d7923f0a0d298e0d983b5005a028c3da87cd14c6004409a812f0b5e055c84e808294c722e416182bb005a1fec31694e519f122e60238c9a8113011c0448c9a8df716bc282c60f24a10226025802d002e020c37d86f707c60f841eb83e5196a022467c8f5d01ca549c3ba903b1a42198429784ed237a2b4c3488ad689db0eac1d48303066e0be2044c04b196a01346748017060e440416187b90f66204443380890a0a1aec0ab8d3109da20fc2978d208a0b0134674804b196a44043d988670f7220441eb804707c60d5417782c3060e020c04486b90c3619d428285e28113020c45a836f1a420c8c79481cd03d222e466840838afe0f8c1eb83e501120d540418c8902f6337468a84f11516042464d8cf71e86013467482ef02e60b0c5314cf7991202241aa857f02f634545458c9b19ba33dc03691c31a4133de0418cb499db191414e4ce787560ea48764c89998e3224191808919c70ca466ac3ab07523d9c6984c89810602241aa8bb7060632d466e8cc70aca322435d8d31199e1efc3d990be999f331c92d8f7b20ae326a665c56527ea328e43388650f663a347804c898aca322478080bf0f721ecc408886706e208342c54c898f7e1f1474687b31022219405283710426162a642c8c10e6532063ba878a959f04a41104a659cf219ca108c0351b29020e5328d1501120d542bf817b198e1bec3768a65011208446528cdd159e099c32483550afe05ec1d583a9176e0c0c18b8d210a56341425c80831ece0c8c74a87c50f822044427836b2906491a567c3550afe05ec65e8ce88887157c927421184220c5c22142118422110e0448355199e2eda108c08914ca332c66a821106aa0f841eb84e507c60bbc1818d0519460ea41d38a95152e10e4221421186aa0f841eb84e507c60bbc37d86ed074e32046428c89097208443248ace99ab02241aa857f020e333e044835514ca15fc0bd8d149997299468a808906aa15fc0bd8cbd862a2eda63fc0b31533151c7f14a658afe02241aa8a9914ca0c5c63f8061176f0f8c1f083ab07520be417f868306a52a660448cdd06aa0f841eb84e514ca0f8c1d583a915321a0c6828bb7194a01841a982f9062a020e1f183e107ae0f946749527198e1aec1948082976f022425c83550afe0f8c1eb8c7f06060c545db4ca3858633a263fca6507560ea476282f90186041a54cc08919ba0d541f083d709ca2a646824bcb9d1a21941144a9987560ea417f83031fc60d541f183d709722a645dbc2ef088633a41618c9a95332994030804f250e16bc66381b12301020e7f4808310225122221c3a9074e2f2c22180a91531084654c8275156d04560838fe48113022408a821119b92996278804b1e8508461088cc691bf0c6c0249544842331fc1088f368fbb3a3c90e4211842231fc0cb92d684230844651805d18fe159488d8cd1014a064c5db42119946017463f856507560ea4181821119a2326c5db87dd032633a417c80390646237c0504211813e15942bf8075005e14bc08094df14ca161c10890429947328c63f8f370f623a348c98c9a994731fc65187b119a22edc0c980a1014a00b401c830315ca1f746734ca39d1a446463f804f000206bc05095290f6e182c68a4c7f996a32f463f804315ca))))) (q (q (q (ReplayFast.packedGroup 6 0x9ae70b8f370f623a3413591211bb109ae79b87b10f6e3acc00a8e4d0abe54f435c8f81008e02646848d071a06341407080611c721aec7299459276e07bc28281110cee1c3439d85af112e1d7479793d111ae18b432282bb106638b494282591d09076e0da8e4f002a39340ed8d6d013e3424682821b02da376402e90111c7248943d88e8d1d164a6475783231ca63de4949841b282237d421981df82d642720edc55f0a5e00bc02b8ad3208500566658d6d0a6200548658db0802b0a9c6fa809d199635b4298803509d2341c681860f2042219c432886910863a3442887a90a02376488a926700a2473c94c84050546077c0ed810f0faa0054312826b0f3121462bf8ccb1ada3d7c4285109821e0052810cccb1ada158495942a7999635b41538e170afe2144298803522110a9e2bf8ccb1ada2144298803509d203c47c781bb1bb2428404d856500a238b4810860d0b0e219c432886910861ea497a850100fe09ac1535021999635b47c78dd900a215940dd857f10a203c429880352042210c2dc92f4999748344338843199641ea906d3c5199715fc2418dd90aca14ac72790571ca6332c71c920d1c2e184c0eb92a30f7e219c44480bf27fe162a951cccb1c724834a338e16999714ac72790571ca615fc2418dd90aca1aec6658e1703ae4c248e691a0999715fc2418dd90a56393c82b8e5306521aec1aa806702da3af49298db1250a332a8e7c56500a2473c959520d8a6240446b65109a21235b40708dd90aca4f7a884c15d1ebe37642b281d723a543ae8bb8d6c9e0b1acc35683230c963c12428ce391ca205ec6ec90eb10a2393a875ce391ca205ec6ec8531006a43ac9588e530aca162435c8051241a1efc3e088430f52140403f862d05764422906d29906464102875c05110ce219443487b31d1a1ea494c905f00fe0c8c1ab8e530586028c3418e2d1f3636c2428c0510a6200d442893dd21d6219c432886910863a343d4850109fe4a6474e8ea90e220c9486950eb806a14c442893dd0c961594910920d116a17f435c901725461efc15d90eb0cd921460288851109e1ebc3e3886900fe4a641af88b4a9eb03d47f354f18daa53dc6ec805129ea03f4a7854f580a23fcca78ce1729bf446474791daa26f15bc04d8e8d0fee003488c50dba2ba184c0ca815d226d3c9e27090da95c3476c3088f2681bf037c57054cf80ce0b943228f4f20f33eb4797854120f152760ab8ebca91f019c21a548b81d605b4a015483a2de407626f901ca8bf073c58f545181b605ea934c2c324d1513e30a803102ba475aa24c6451e8d511e15d8843291d51163409084a8631d5ca0bc4e30da643029fcd0ef29514fae7ad806906861b24a2294f4a15300d43d488452152499a0c3c57d030d47867ad900b23c1475e2af852f23ad4eb60778598852f0c5414b86fea6bf13ac01a852d09fe140475485b10b6e526443153578aea2252992c57311294b5e2df8508a55716bc283529d80963a9279dc55726ad061e79d8683069a0084011855501a6061c7b352798ae2468292dc5d10bc1493e18793f8a497011c047523f81f2478e3688ff29fc30c4c7f051c18b7206d475a4d8f836a363a8dec1b9255146ee3b28602a367118c17f4def9bde07846e8518387f20b328bec021003602428bac4a3095e0942897c4af06a54496257941aa237215c46444c987b2132425494cea1db46ec05e50bf83564622852c1e121363a248d55097a87206bc8c08885000241fe7c091d8a0d30c5c79948b3834e22cc79b486b83ae183c2f9887b110a3acc74687f310d602fc10e8361261541960dd910a9fff043c8b44ff59ebe05ea7f4c15d225d3f960bd81029ebb03940534bcb8d762f2a7a1c0670a4a19940484f098f7e21344338f089e431ec4a124f09a9f649e2780c1c125553ade01787b328493a5e35d85630b1536560e791aa9b1f3adc0524d0b81d63b22680c20923f90b361db8819059905260a38149019d33de0d08d8e8b1b1aec75791cd0b1933b606884af019d33a63a0841e8b570d8c25e414f8b56053c08e4ce380a24eb2668c0831a1d333e8e093dc87570eac1d4830d05f1329601c935e994701b4a4e4c898aca3dea56bc5312562473482f480b87560eb4279880a91bf05b482d44ed8ba2416a090c16d21390226044857f1a2a048464d8483198e13b465a8ca51a4214ac46f8cf915ae496c572d24b0f7d237e0908c9b2022020a276c1211936020c80880891a2a00ec2bf81211936120c663856507c60f841eb83e519f22b5c64480a319461ee43d888a71d1a02fc667952706a61aec2c594db0cee17fc351448381c205ea090c0891a2a0484aa98cb48243120c67c81211ebe331a090c083090633e407880891a2a15940288121108221244228e8d0f5e21a405d929d256607340ab860d20c904860288565090633e404188df19d2022468a80350a624bd428081210176073427681e119a113b61d483ad03760622090c051013600d429884e90f821ea494e926704d604843cd44838112345401a85310afe0eac1d3835502f6331c2b2805115ae02f43df87c110861ea428092670c5a0aec1618fff19d10226276848319f22b5c2b2809b017202240418ce3193633b465a92250f623a34572925a99db0ea4075855b2032329453181930382348492d8cd11a0a13ac3df810f103a) (ReplayFast.packedGroup 6 0x642875c0950122436e032916e86a3151ca22428f86a20a3a83ec5e70bca40a283bd2730d81419e39e875d24e23c72810c27528e13b5615183571da9406637986f50ba20fb43304fb9881e4e0a766c2ad2249131639383ff054a3b32260c4c5079613027b3c24709c93c9e0ae94908d2f10cc34b4f0d8a9615343aa4f0380ce011c84f80910baa1994a5f4ea7a782473488c4e9982f634247634e83990e4462729c03305863a9a727c0471c9b019c0494e3983a2436a70bc61b1e4d37d62ac93ac9a03100468048cd901623326ecc2d320f936c6187950085a30c341684d6d868e3c3202fc1d500bd1f8601887e09a4f123c9c34d0981ba5142531c0eb14c5341e24d8ce89a072a2c9194cd98d06493a49ac407271520860a38820918b020c66c45998112349a07cc09d20ed03062b6930e802b030407c8e3901c235b400a8e5101d215dc46285990ab253c46d848c5802a224e72880f90daa38e207cc0151ca2030407c859781ce3f9a07cc0f9002a394406081db8aee156406e92e481f3385c06080151ca236c404c92d303b6038c6b691db0f621ed43db8f8110ba1ea44228eb301f2394c00a8e51018215dc6838d030c2e3f643688e4d0b2e393c2b4935e8b2f185c95f85c50ada18440f795370c05076e00a8fe71ca103e606080151ca203e47418d6c81f3005472880c105ce1b1c72784eb126a3f442ce85570ab2039c7268db11c2e14b496991db21ea23143da862d0b5e1ea444940c19bb215bc2cb8e4f03b6005472880c10ab236c46ec80f91ada3424a788e389a13151c00a8e510ab236c407c8d6d00a2005472892250f623a3405e8eaf0646394c368903e81f30054728861901f205b499a80950cce16722cbc0151ca2076c06085591b62155c72690cb002a3944296923f1ad9076e00a8e51018215646d885571c9a15046ec8e1725a648743d88e8d0ade075c8d291ab1c9d03066ec80151ca203046d881db1c7215bc2cb8e1703ae48943d88e8d23424d5c72945979b6238e400a8e510c3248943d88e8d1a1235b407c93310b2e393c2ba8e9d1ca534263d88e8d002a394482f8fd11ca5076e0608db11bb2005472881db1a1243dc70b4d099ada00bc028820122321efc3d992d301412b8630b933083b700547288617002a394407d93aa818300547288dd903b6393c5708d6d01de40640c9805d1a1238e40608e1703ae184499985c5235646243df815710fa02548b88e4d1cfa185c3328adc818300547288ae11ada03bc80c81930c3241942cb8df50aea043c0608e529a1343ac570c56b15c2393401a852d1a12385c6cac1d702ba474a684c0151ca234160798fe695c30054728804b00ba42946fa8ae11c2e2bee0ae90be95c306ec92141db9bb200547288573126a165c0798e1725c635b40ed8e4d00a2446449bd4670f7d24d600a82238c2e39420edce7d250e088c72981db002a39446848d050c5205ac49a94f51c7124d600a8e510ae6342468283290c4a37d42f38fca8c4b043c0d090ae844719640edc0151ca24a1c9718d6d00a215cc29093b90b8a165c99980f31c2d037e161802f22023a143da800b26d5005606f8e1703b6005472682231ada019c2888561126a36c496989370a4617145478dd901c238e457087b310ce18941144ae181be3cdc70b4a8fa34a4ccc3d891e8926f15042bd93af1bb216bc84b493583b6088c6b68561002a393402380df1c2e4a1c2d781ab22ae21ec74689350af215ec7298dd903ae44dc29d80be926b385c6848d0525e646946ec422381be385c0ed80151c9a13c46848d05044637642bd92bf194615843098a8f0ab639f494386290b5e17542e9816b035605748ab8afb126a24dc43d81c70fee179c89f4a8f83b6088c6ec80df1c2e184c2b092bf0b9e171465180750afe34246828db11e064b4c8ed8ae10d721ec43db810910ba3acc32e86030bee1d943ab936c8447037c70b861500a2075c88c87c30fe2053206fc2231b6200547268d951bea06ec76480f11c72037c6b68a8f1bb201442ad804b03b634246828fb910ca3a3494c905f0646394c8428e9908663d9a7dcc0151c9a088c6d881db250e16fc2e08d951bea06ec76480f11c72156c0258d091a0a4c2c35c86bb1ca6196484285791f7238b63b686ac9b2b2a3c6ec80df1ada332e8338fc0951f088c6d8860f0ac2076c7c780d91bea39a40e6909b0fc622249ae485183d203947344223844638e406f8d6d0473183c0da90430f6e1ecc75988670bee4c2c3ab86b909c64302111c0df1ada183c0ed8d091a0a06d482187b70f663acc43385f726161d5c35c86bb1ca620fc30d807100de3ec206fc60f0ac2076c28880151c9a019c06f8db102da492c07b8e390c4a4c4206fc0670ab6419468580eb24a6037c6fa8223047237640f08a8e8c4b51f435d8e52880b03dc83841db802a39340ed8db10096393c6848d05080a4be42d786251c2e18544288ccb22863762665c0151c9a393c0ed8db1080a4be42d786251c2e06ac02e91809797157c5e58e9c90a3385c0d58df5038e3b242f980d710f637647468d948c4b156c832821b1bea42946ec44059c9e35b402b852f002a39340ed8db11ed638b401884051c720b0c564807e880b005472681db1b6210148318e16880b393c6b682a780ae513a135c55f2a81076e72781b503b6385c13591c31ad9)) (q (ReplayFast.packedGroup 6 0x70c0c49579094a55ecab19569171209143c483a116322d8c30085d716b10e8620893a5091a469c58b83a1173e2e045cc8b9b1e5a3e2c46e43a1882212348d38b170e1623945d28b6f16462ea40ee8b33051247a40458a8283bb1cf41d081dc91cb104424691a7162e2a244728b7495131c2c24683a111ca2eb4593872315122ce41518407273a22fc40d81410bae2e2a544c28923d2022c54448e58d2a3cb447188e5118622b435e86bf0afe0d7c90b8a85166a022c0844b1796e62ebc5b08b9d174e2eac3a0869528de1daa54ccd8b050a070c0c49579094a55ecab195691712005459d8b1715321e245a38b49169d2d1e5a38b499f324a825a3cb5116961a547968b3fa41a1afa54cd3a52ad62a642f48b24962f2e24abd81891b160a140e19569002a2cec9d2956b162e0d6c1ab8b3f0f122a642f48b37150e090404586d102112cfe5d3844916dd2c5e59f8b890312362c14281c32ac655ec00a8b3b2af212945a78b1716a22d4c5a48b470f122d2c796946f95ea238a5a4c5ff16a12cfe5a4801496532d3c5a28b51167e2d34594870d21e222fc9ce4b499b160a140e181892af62e24208956d16912d4e5b88bab08922d3259dcb5316c2112459d4f8b8e0e1c345d548dd91ba1cc20e1c2370385392e2038ed49ad7101c95241dd85461c94203939d117e209c40d81dd08452db67288d6b0a5e392a592cb95164a17fc5d74a9996d655c45ca42859b160e9cabc83eb09a2071c5b681892af62e249a88a99082205cc03a83c50e024d4402482671f1602dc0588285010a55dc4a58961128e0a8c398840728dd362eabc84a51712362c2a38553031a064411b8f2b00321c749a881cb1f163d1a88dc0250601383e308860f1c1d3e2e14492d90165384e88d853494e329fc53885ff1511362eabd8b891ea24d420c4d579094a55ec5c48193031206349a885531ea106260c4824503262db46c58f8b0aa2151c70980b7002e006cabb4f8b971255ec17e8e13a6a210448d381890f120a2433a4df3802a06c40d28dea9bd337a46f9819b1c2537a60d881a51bd10626ab48f8b2af21294abd8b8908220f1438e86eb274a062496c85db11763ca4abf8fa9020955fe20883c50e3a3d1c9a84189a6a210440b9804503260f1437593a5031202c405785430a8a0a140c68b6d2aee019c96741898326062467b4f8b832655e4252957b17120904abf8189831206340128f8aaaff4d4467b90df809231fa773c1931dce437aabec1b71ca155e62089578aaf710442519579a62e1b941e25577882200ac9a8804502e555d61169573894a07e25b6c41116d955961169564aae311245a3556f92960a8c4a3556d9f32507212ec25d053133de0da81b719ed4b2e15192caa5930a8ca6884070e0e4b226acc0a71ab155a63699568aad72d145b48449170955a6795871d0dca0e9c33a84cf1cd5559e395878aaacb1294aae55638e56129c98b42c9880e4b24164556189461cb415a9316aabf29548a5555d960e07d2aadcf2f02e52db61e286eb02392d265ce8b6d08922d225c4cb8926a14dfe2f785ed144d3b9e2f785ed15b12f5ea6887031dce1cc25c4c41109422f5c272825f061a4dfa58ecb1d2ab62e243008b96aab717fc2fe8b8a963b2c7c58e85fb164d481e86f8a7f0bd229f286fca8715b617ac573406b80d603322c6c60f0b192f5e9d28411078a1b9437584a121be0bc41449317048a2f5c32e920697af2f5c03892078ba2176a86fc4a108220f14372871d074e437c90355598d26434a903c22d046e10441e284a10dca4c5c37392070dd609149d2818b0a96154c5ed82b50566176caaac5250ba14dfe20883c502e61c749bf5553855a03148975549882e4b640459354aa8b035c6815115834644528b3c60f270d2236446860f22cd55060b6806724a541fe83f8884aa6f40148754fe980a23fa28c3d18727ff075c2b286150f7e219c44480bf27fe08a282ec7b10f6621743fb88670b161a3482e8602aa6316bc0d59156aa4f1a5c21980252949548e0b686fb213954760d59180aa033e9c43354f18aae2252a48c52b228551f62bb8894a8a30174893d1271e6d08662748218a89f4ec43d8544580a24ccaa12c55911294f7e3e391929b2b15bc6ca53c1a49a546a782c05d0ad63c127ead1db035e3f52957c04301ae02ca90cc1d724f1402e2be80612016023c0488ced02924862930c56510822114746884b10d246ac93092aea75b54741804fdf86723f7a7dcc2891f714e2e21b875c98ff0c5463f53878b7249429b6c3b5007a548c09a536b855a0d4a9afc5571d554c3e8028092a6131c248ce8281a322230213dc03300f50016140800504f54b960eb8dc297931b9c3798648976b2f1c5da86951791493e279924ea0ef41dc39952a38cd60b5c33052718e821daa927c5730aa948ce3448e76a44f1a543b586c1241b22b447251e987ce0f6417751158abe00ec88a9424a3a746ac8e6951aa34b17140279332919b035c4664f6983d23da2547c5c50ade06bc54751a1a7621ec48ed514380ba3a9a878c8271a0d41468788e891f8107b60da81ec8fd7426c3f586048e7f41440984219839e159408781950c26457473a9227035a42bc3f387ed0e7e127c34d87c30432484488c815f26e2238a89fc565007e028488ad11503d94496228938ea22b54343d850f5804a) (q (ReplayFast.packedGroup 6 0x1364237845f051a191421a8f992ac219cc3688b270155091620881890a06132c122847108be0e9c00f806500c2406cab19565160e1cbc59a8b1c8ca713c427b86488a0702142088edb031211bc2388043016e151c22f8fe0892f00ec7898502852713d427885c2850f0a4c143871d074e452c8e58a8708e71d547d0432f88223b6c04242c989e21922122c2450bb20624237845f09b21e0424b8653059217bc5a4832f0e5a11cc5e78c0b18122ffc603893509361a449be88be88e717bc22f84370d6a06ac66b432f9692125c16485ef0ca61e040c484cb0bb211bc22f8437262e0a84239807511ce1ad40d0832f17be30ec414c935080e3bc2197caef0e0631a4197920918ba20a4ab088e11e5a307a577c73d0eba419c46b849b118631a449a8bf08d6b0d941ad8bf117be2f4cab086b50d222fb2473cbcf1816302449a87390e060a02239c24516310cbe24d86912412239c90142c98ca61e040c484cb0bb2117c239843708220e9c1648c3d18d60cbc5f78e8118be1a4435a432f831210dc23985d9092e0b2422f8c3d0f022d1a164c6530f020624237845f08e60b246008c43188a2d241978be08593194c3c08189099609142398aef18f21c1c58b93170e5a31cc0c4847318f211bc607808508223b6c9b9817304ce2fdc03a8365054a0b2258bc18908e631e42378c0f010a1044150937302e62fdc03a83651dd12bbe32984970f021e240c484cb09b210dc58b88bf0d6a062423986950d222bbc6b58c252ac231c2577c085031211cc2088b3718462fd414682ad05de022c5774b37874e55847408bd4962f209c78c8b4a8ca7125c3c087890bb2062422f8473086e2c5c32988bf104e3c6459b85ef18ee2d2c6204b3798ca30e43a09209084205d4aba8bbe962f31d42f78c608ca706242ec84730f12194c39846c18d3a1ad2329c7070e06318a24bc189086e11c43c4847308be17643c086c1092e2e945d48ba721e222fc58b44978ca6062421b847308be11c42ec87810d822cdc5d58b85175e3e2c80187410936209c78c84970ed62d84348956117452cde39e875d1f161c0c5c14653831210dc239845f08e211bc2ec87810d82235c46888d91186209c4568653166e2d3439e8935092e2d7cab08b38969b06242ec847108e62eac6b58b8496730d9449a8ba1175a1a4435f4b37969a24d45a7465391a23c641d38411031210dc239845f08e2176426587810d82194c59b8baf1d02126c3a0876b0d222e8a329c8d1104e062421b847308be11c42ec87810d82194c4688f19074e10440c4843708e6117c23885d909961e043608e8116722e845d6849b0d22480a59cc8d711862c5e38187308d832dcc5ba8b6916e21ce47c58b170eb9194e6838b38892f125c20f432f86ca101c6b588bf118e22644048805115a0cbc60a9561187e0a943488653059e1b042978c36865f0d9434a82a3093e0cba5a5c18908e610dc24d8741084248243b581752aea2ed45e395610d222f125a3cc6b18ce2d1c45f9394968f1d04413842124122d1c5e04b49a6e602125a3c1752ae92d163838730967700fc2d185b9298917ae0da85ea966b06d424648e583423642043c72d0ce102160c48411166a06242378085010e1c7c4724b3589b605ca598ce8d0f91021e04291f90312104412092d902e6021c7a44b298336517a590c1ab1ded1c460718482891b06ac770425d83423632042c08503120974122871084bb0214246818908de11c422f8473082205ccaad8b231b4236d412e8b209647010c0574b219b4236d42dc81ab168909762dc81ab16422e02042c411048205cc042808725b2062433a87890bb619c4396846f074e132c9e8825d0cba0f1c37588ba891b0624237847108be11cc21b8b230482123496c86750efe06d45944b278212120c082448d964609040c4841102ae0ebc96c81732ab6021c95b8f49006e2c9c183848d1c7d2c9e01b8e2f091b16e42464b25806e1232591c411164609140b9818908e22c8c122860d096a055c7978037036a4a9c05087b71fa638720eec4a509460772591c71103112c865c28b691706379c9bb921696370b7446e48e5882223941e34b19882205ca58bc8d711861cc2573c07502e52b6e2ac80b695b3136c0c44a9982f638fa388c47108e61c42544ca8904c60acc17c4a8984c6472c17f4a878a9e00aa541c6751d0219aa53ec105010a0352538c1e11145239617288dd9f6610d2388cee7240d17ae0d58d9a891b06d49129107026d062677a81888743246c47f835f11f5062624683a10bde0622210c49908410626208956903120f9c2728241048a2b9c1d085eb091b1044ab4818907ce139412093a515b61044ab4818907ce139412293a504822b642f683a1882255a40c483e709ca08dc12093a514fa1044ab4818907ce139411b8245074209042f48a7e874355a40c4841107ce1394120822d046e0914543877b14e10a164a9802a83133bd40c441dd80c203320e1c69524210626ab19579094a06246c582850386104454c91a7074207745908b9f0bfe2e320eed3a51712558cabc848d094a06246c5828503860e84abd88dd03ba4e9459287110bfe17a45c34711a74a17a458d41dd96fe2e4c5b58b95172e1c4439888bf1e323cb49018b910d3a2e3c3338b1f17262cc40ee8b9691bb2c645b185ff16b50e8654c8d8b050a) (ReplayFast.packedGroup 6 0x60e1dc8e1d007e0c0c08c8da1033a00541828e0b04da41ec18181191b42067400a83051c16060c71283550772387474c8dcd0aca09b44208849108a3a343d7886925621624713836506b6499c74a8d5d20ae388a1dcc19d002a0c14705825f0232368402483030c8a3d1c287829d05c6430a0c1cbbf1d0e357476380dd1b9a09b40c18e2715ca417a0c1cec701ba012456d85590d061b1c2ba8fe30772388c8168183038d0ee634193f91b990b4e2a6889484db0d541368e870ab235748d8842b1c3909b61368f6b1c3909b671280491d3214ac1368e2305ca019c7a38f750126190c795426d9aba389408385311d8a38720cec1191b420674705830305a637341dc8e1d077a35741df8e250ab209b4215c52d264a388a136c1191b42067470583031f1a37ac1698dcd077238741de8d5d00a20b0c02084e9013a499c3d388430a0209b488443bf858601042988ba906b64caa1dec19d1c160c0c08c8da1077238741698dcd1f1a37ac7438e25021e06842dc888c87733e346f58e0b05a64a1c025855b1b9a337467090850d0e0be4191862485a73e346f5835505a605ec70e855b255e35741618f8d1bd60d54169817b1c3a38942ad92af1aba00c47628cdd19c239f494383bd1f960ee42a980c305f10ef62a680c705f10ee666e8ce11f96154c17c834d1c4e1aec9948e230a46328c2e986650cc62e9a17cc2fb05fa0994215816a85a715642bb80dd01663b1400b8e1d019e073491c88a2833b04646d0830304be01240ce80c905a5067612f80491f1a37ac0ce82ff05f22a242a38323068a042c05b8dcd032642ba0cec25f00923e346f583bd033a0a72169c3b905a60ef620d862d1f1a37ac3228e1d28223f3c2d142d38772097c0248f8d1bd60bfc17c8547064602dc0c9810f05a642bc6e642d384be0bfc2a882f9009231fc5da8cdd19c23424169863f1c390ee65da825f00923e346f58cdd19c20d547a3829d075e0efc08781a11f42067417f8c7f0d061a1471386ff05f20b946ae803105a63734083905f23621efc70e87bb27d10b4e7ca80c3175d06760d0810f075e106c23394111e661f9470e87cd0b7200fc09a4119860e0c2400a8e0b119e0464022863082330c2400a83071c16233c1818d5d0232388c0ce90d11c3906766ae8303061200541838e0b119e04647118057009a46c47a48e25057614bc993900d06b61aec3d28e271d1a3dbc94c8dcc8233097c66e8ce109e604647f092ef083610946f5819d05a638740268ff707723d242a09129053e054c29142d3a43a1ec47459048823335742a685470aa61a0c7138ff71c3a046400c82d3243a064c0ce921b1bd50b4e1aa87b11d1a417c6e6889502f504662a38ff71c3a1a0c7138553297a35745da825f19ba33841dc8f49053a0b4c1df86ff16b648743d88e8d20be37341de8f9502322d6c87393f2919f0c1c70588cf29662efe8d88e1c96b7064c0ce8deb085254621dec52d077a388a467c62d060e382c66d8cdf06aa38943228e1d02f62d6c6e688cf1ab92d6e1838e0b008a3894316809f06aa00ec0bd8b271b9a0b948268e230a56502c02e850106b62d6a467c56500760c1c29888ce976b1a1c2158fe0975f04640154bad94ee07ec5424bab8e320f125d4c53100a242a43e09298974f183c5f941f999da07e25d2c03520ea499a5d1c2551d09197e038865f0a492e8635c875a904b20940bd4b9f81fe3f9a5cec28b0cd5238635d88e09737014493387bd1d5d2e6607785591d552e5e2ab9356972b1ecc43393f4972744043d9886728592e3e0768ca8971b019c74d4b8b8afa4faa5c4c68321dd2e1e2ab850a970b48ec0674b83813653325c0c20523f929f653e810896ff100c10991f1254912be257946496eb1c3c22883b696e70f341e78b71842a12fa5b7d54904ce07ea5b5c47b16d308f4aab4b6382fe03140fb415382a64a2a5b0d29f01092d7e23691b496b73c4494c4b5985d641320b2c16500ca018ca504165811e024416c816496970f8c1d68d1487c70f8c2cc4b498a5a147258ec10f22710f8e67c8b3721aa0f8a546c0f524810f8e67c94f7163a33e41f183e107ae0f945a4857303fa348466395250a5a075c8658a8d01ea32d25a4cb1d19f22d241f183e107ae0f9469090a32a492d2659b83e307c20f5c1f28cc72a4a2d248d08cb4969303d42ac93bc963b326c57bcb1d15ee33e258ec3ad0dda33e459b82eb26912c5e07d8e90918b16bc79746fd9692038437e901101062314662803723b21ec47468b1722311bf60238ffb166e03ec2ce82eb2a590eb62cc8cf916962d2404f8b3707c20f9486a81b503fa185c59b85570dee0f8437e83e507520eb42ca8fd10a964b543ba8191038a2c725a5c557166e2d2a5a9c1b516a350c45a7c60f21592d3602894de969703a47564b4981122d246588b4b01f603a407e8ca7194231ec57dc05115f52d2e0448b4919622cdc9754b4980963a942cc4b47a08a3c521d5c33707552ce60788ec4966f1b442cc4b19865215c48764b17809e54a2583c4db090d2bbe307931095b312fc543c83911861cd2473c7750f1d238602e856b065243b235acce7176d1a060e08ec88a070c8c94c432f907e005c84385470d02142428585a52051091624e813b10350216042841115b205ca0c4c5470d0e4212042c16d048a062419780850a06)))) (q (q (ReplayFast.packedGroup 6 0x4584481512f855a44ba8d6c90905ae46cc4828667122a0b5c89286c50cd2145448f891d122624348a08403235a2fb439991e911f222fc465936b11321e8447f8b5b1cf624843be8910a36b100c261883911861ccc3818705149946ce2798e449ba737442958dd297db13d42798beca35b199c00e84f50046152458d808ea2c310fc683512584ce19a43338621923e245448e8913120a1c0c20186210e664ad431a4a658922100c89242d794ca0d5448f916105ae24743818731118e22b48d08665122a0b7c48d84f70d7e1a24773869311fe12c43ba86e70591468648d84f709e619ac330917d8d121afa8b0c5510052543a8a2c4f709e60f3c15182a5229623fc48a89211cee1a249014ee980ea3ba2532c91f11f60d5427b84f30da6246c48e8935117e231c78c88ad228a29944908f2d11fe1afc3448e771dcd299636984f709e61e04532839aa2ab17a4485514b89ee13cc15182a511fe39e448a5145923e1b4c0148027003a008c9b488fb123624744848583126a231c45683550d85450627b84f10e021c2c3818649149544fe0b981c7028e045a572c14715c922a645588a911863c6449a89d11e5a297289cc8cb0f42318a89ac451087e2752631c3ff091e10fc631512d891e10fc25e511b931211444c651098c2e42e224fc49f244d3c9e0188f26a02b1c2c3ae47fb807a1fea5efc099202911ce253847296c7105c5ef4825844a2d8a31ec0e11049098631e82609fef19147fb4dd98ae614921dcc44b077133c61bd9552869f0d3c6ec4c8b80e24d3232fc5790cbd1ad664586b48d530f8c678437d86fa1aa203bc00100ed441e308954ca1f300fca9f47fb86161fea877d4ff1ff940562af9014a1db00c49f25031861a40c210bc56d228906660198198832b065410b50e782f6041a4cbc55100520e2417d427384e6265c4c48277130920664c889c5135620644ed501fa03e289a40cc3f91031273615182a5139943560f08deaa19b0aa447f423fa19a08fc12388f6a19b00a400e8023004e256c11d9368a187117c14344738aa2153c1f584a108e542be51784fb149942a65128a4f09f628c283ac9cb09f62712824c97909f625d2816ca1d0cce263a117c4b3045e4ea2811d00d13ca1764092893ea03f13ec51d4a49949213ec515500d89e213d4801c71f0b853f4e4ee812d144d24ae49589db024a24ca7e7c0270326153c0c789fd148605dc4c04fb98a9e009c90d4fb592da04b44ba46a989621aa49b54ee1890200a47704fb386ce38fa7ccc5510a92128ca844f9784ee38ba7cac01d0046024412080929f1715449e54f758a8600747ba4cf799ee23da472c1b511c93dd605b823b01653dbe38b85c28d4f13dc27986a71ced09ce8aa827104e6277a7aec01d00463232792c4a106013c5639587451f412dd61fb8b749e274e4c1db4f11803a008c89a4ca98a9e32a277bce8d109653ea77ac1b101753bc615786609dcf245434889209dc311b417f4ed78c863e82763c9d7088a27aa756d16114053aae755843b087e26e2755c9a70892284274dc43b0872268a658c5511961110622089a508ae27f2220c441088a26e274cd35112013a462a1801d016611d40584e818a8600747cb4dcb920210e44814dc9920a247c22889009b33004413c4d918a5644fa6c5d1d5083135b60b69252977f067c01f8bbe9ad725444f5844b1421335e0338522998b12b42588300996300a417f4ca9804e062c2348190994f1db43aa40bb8ace01740eb80bb194344b47da4c7f806a14c47924c7b836a42b263cd3d50bf131de88d818e98eb15f41a68c2498e7011c87544af882e12ba12ec1b504b931c6201921318d73bbc6204c6989460dfc614c2411f210c4e22a844f18510b8612f831305c131960db8c6498cf1d2c3b1419d833a38421e8c70323e61ccc1e88eec98cb06ac0da8d98987303a47ae48198e1e09c41db881918710de6154955884db0de41364c6386d212f2630ced7117d317e201873496bf05fc2558b5e98bb11f47dc4c4585124c6a11bc2371f210e0e209838309c9310e13b81fa9883124425e4c3f881a11bc2724c3d8806130c777921298770a941674c3986ae4e2261bc409242530968a080d49847542c1f9492b825a049c495417782ee081c6f54b21928e253413a895c8e272cd46848b20859b1c4c13a82cc983f1c9c1548244982b230c8ce4c0f917e4672605d1ad233930266278c59087e30d2603c565013618549ff92490d1e1a3405f8c01a68e181a5edcd6d27a11b6e1458bda8c6f18dc36d863897ff1cf49844bf7808e3fea5fac72f0bc12fce87c930a895f0ab425743978aca0e5a5f8c24301252fbe915910097db05442e84be18e5e1cb429040df860e037a5efc14709663a025eac4170bc12f4e8d980b6979f12842518300978b13c46e384f31b92150c2a4852b17892f1e81186fe978b22546e54bc1858600cc5cd4bbf821e16e483d8841108e3a2c3e78eb324612ebe2af852f238d2ea60df831d1e652e9e151835f29a12d6e154869d1ccd2c6e0a5955495cb12940fe4adb892247ca544d26120f5233e30792c48fcb015c019815d0c2a475a3a9cb1b22fa547c04a46858d920bac07b901f02c918fe2d793b48c6314bc86645ab80a2159401a85310ea5108643293c4877f1ae498843bd87fe16aa1dcc73d084109b620982ad05dd) (ReplayFast.packedGroup 6 0x26da88dc8f3233a1ccc38389daa22b27fc21d89baa173125424789fe9fa726ec4b4860113593b8611b877712113a4617889c89b9323f41b3891a99ef005447e843b120531864858237039615447704911846e1c644804909921224425ebc3a11209242e5eb890b166e42e42cc490b8052009c00e802326d231841d0890511ee10dc11b8f151242247424a8b7f0526242a630c761046d2f5e11b854f19ee50bc47b8c6112022f5c38b812d12152f5e0148027003a008c9b48bd7046d31860148027003a008c9b482370e322f5e78a8908923f232c39a490d8e2e3c52479c71705250f367e9895a874308dc014801d0046009c3bd878707410b5e25281472ab908de1e688fb05ae08dc48f890d11fe23cc482836311fa0bc448e870318c123ce11b8029003a008c01388f2921b00a400e8023004e0d7448288f38efe1e241d0c92111e64da216bc2370da2247c1e688fb046e00a400e8023004e24742038735117e231c46588991e3220143d09145059e2f5c1d0936905ae1dfc484c92111e717fc47c85fb17da2432310c40d07810b5e0148027003a008c9b48267079a23ec48e8407123e0b5c482878f1cf623e4896890311e63724229862111f923ce00a84c11882084c47f88f705e2119c47e8271120118862a1801d0ea211948fb80b106410e86133891f046e1ae416b87890efa24144908495097a3724229843f0ca623f448189131c8e46cc17888ff16b6333a11bc3cd074208dc47d891f123624141ff878d123a1cd446388cb115a1e84631890322fa42da225c2910ca508de11b844b08be009c2a78471031e3a441d082d709b623dc7088dad032e37c2225c2370c4210341d083c1078a112c133870111fe4b2c48e4621846e103416b84a309ca0e8411b83cd09ee13cc47d891f0c361e2c48e914b1cf22f5c33682672839112e1e688fa87430f3447d891f046e0f345e282d712360e841b284a311fa30fc23782f1002a240c22588f7047e4b6c8aa4237879a23ec48e8237123e2404479891b06ca23f41d082f10c4123ce11b83cd11f6246c1b288fd0742240448f844505e2240a11bc2d7123e24744808b85121223cc88d8437222a372422282370942240a88dd11b123a247c1e688fb120209c449a88cb0f4223f420382d709ee13cc00a867322821e344828e79188223fa8a0c54f004e3a4423a846111ee063c12e4909879a23ec48f8935117e3c648a292151211446e1e688fb123e2474480919d117e3c648a28bd6a22b247c480845911ed442688d899ca1a729344ef84511411415647d890104ea244a5e2c8fb12360da448249b5936a115c4f144b1891e415420f448d89ee13d41d3954e879b12c48848bc5091a0b5c2a8854309e200a400e84f3079a02cc48d890511fa0d9c17f84291c8a38fc6d68e471be205ec29591151ba90f362588437091a0f3448f91a105e22414481873d083e20b446d91410eb912c62588015091a0f3448f91a105ae150c00e840f1ce60bc405984af1d8f269c22889a2896344242cc84b09ce744d476344b18046468415682d7079a0bbc5e2848d186e00743c684b1258131866308904891b468416b83cd091a247a310d3090e7a240a246c41304da128c011848d1d2235b4272448d891a0c8421b846f08c22404481873d26122472246c551005223f417f84af08be123448044af802a4a1494092a0891b115c00a84db033a118c21488f7035e12321e6c91f04ce0f34145828d123a23f4480845703f50f3648f91a1178a13dc27984af079a188473c878c986f1cac3c6462184ce23cc4828913122a10043858e7310be2304909891c879b2f1488491a1055a0b5c27883cd280a05ec71f8e5d28d6396a1e6d1a10946104c2578267123e2f1416b84f709e623cc489870b079a39e43c5891d12421ce461b861b11821394430938a895f44242a88bc50b32099c48f91a1055a0b5c27b80230a9213cc20b8621095e033ca02926b252a244c47c814b121a0f3473c860112410f363858689122a39cc48e90d310be0f344608734895f16642a88549095e1cb4395926b1a6a3b9c48d4621978a1e3427b91a109e639e41338620a2132f1488451cb8e8243f687e919ca3432f142a4855123421acc778891f124223fc48d89151e5a238c44e88c32746244c48e919d12020a34329c71d0ca546865e2891f23421e040118029003a009c47f891b26d224748eb870312361a248e551d78e063bc448a869323971cc446388ad121246b62c186bc9de313dc2798ef0a343247c5e2890511fe246c1b084910aa2152448e8703080646b435882af0cca1ccc93991a0a35b100c38190b7120610fc8ef516188121cca892c4090802283a5c2c70f0e062792068cb8501a11a7634e92109d9b0ab4a024bc58cd22f1420987890efe24843338b37005200740118027122a24744899369242e22fc44c8b5b0bfe23fc2fd88f91d9a24325e2c2d70da21b145e28e998aa213c401480ab02f6443a5e2d125004615244828bc501a20bc448f914118c1107e39e848f087e107a630c91d1206100c399848f087e31825e2c905224a1b14334866705ae00a400e8023004e46b448f891512122474489914108061ccc45f8899104e458447f82a909222d6c733930312420ca428a877d121a4da45f688f9041a47cc5e2843708a23a641285161855a0df41a984a91242)) (q (ReplayFast.packedGroup 6 0xa140c583b91cfe27b2480c4f509e60f742e8419d87d61dfc50f85490466150c2ca84a71432136c4888931120226a40ce835b0c2a391a488c5fb144608cc50c85d50bd228522fdca2307d628843bf8a1f0a9208cc2a18595016213dc27985fb143a39e44e185e104821a744c7835f054620a403a90e71207265c05845fb87d608cc3bf85490a8616542fd869d0bc12406014801d0046009c61f847513b2238e09282848d3b02c41c6808b0482439a2fdc64b07d61dfc33943eb84662864512838b144a28642ff8bed12e50e2e2fd8a1684670e2c34e8a21046628941f5840308120ff4500893113b202140a58147142e18044b943eb9442287c51280b107d628041c682470f0e104c51187030e721ccc45f88c11e32218479689c309464e2c27243eb9442287c51284b50f1a1cd445f88cb1132209c3d088e3086e24044f683a90e96240c1f589d8920724044f6874b086e28942a88549089a26a417890090d66270c50d8ef116b628721f5c4f709ea1c6420793830dfe0a341f883eb1505240621c843b13b231744d448e3892a12f41b08367138626a41788ce913d908ce34e8a210ef21e045118a010e06100c39988cb0f42240447180b1005200740118027047a08cc142897308aa2e02480c0b106aa0e141bd89a91386114c62048e392020e2c50f869d14421de4511878114021c0c201873311c6232c3d088c7115a02c404584f3120626a42298367098239143618d67042248a2481c0b105165522471ca210e06100c39988c7115a238a480ca2107161a743c08a0108061de451187031262240450a8733118e22b44718a210ef2288c38187811402100c39988cb0f4222fc413860d09ee13d438d8ed913da1cf421f848f1e3a34044514901926228045109397118e22b409489d926e6238e50f84f709e619ac73c8ef113861a241b086be8d3b28841c586750716287c4c7869d14021e1c3c08a23144a1c0c49a8739117e230478c88611e5a270c30b84a301620dfc51188e30eb923ee27883152691238e0588247003a008c21b8c290126439a34ec98f080e0e2c50f83690b26288c3bc8a25092a1cd446587a1097a10dc38a869d13b2112c63389a9087627b234ec4370e2a10e463389ec8b2712d450f84f70052007427a8023004e1d5c49a8c370f1a232c3d08c6313da1d4476c848d0e36276450a845127223b8c096849313520a144b9846923ed0e2e05885930d3a263c51084070f121e0c3be8a011446289424a87030e6622fc46388cb1e3220143d092030716286c47d88e2871728844c784070c5a0e2c338856d0d7223bc27386a713860d7434d8e931c8d23f6510898f143626a472589c30d4e19c21c5c0b107020e2c4e18ed513511a7651082bb205a02c43c487830efa28045118a2508061c0c39c84950e6622fc4658f190f421dac34e8689138633c44b98601142e175c2e98931142a3404094843708a6276462289a891f71e0c51187890efa280451283630e7226a422589d908a24c22471c4bd08a611444d4844b13b119b651683a1944213ec5254237926213ec49d40b181620e8411b855109ee13d42a487830ef22f5c47d864b0d5a24742018901074e1c64488891b12423b9c24a8913097a10dc33686ff0e6e1d2c3b5890311c610ec46188fd242630f2336c3df19fe4e0c16f94d9052219b2489c83911862f5c62f891c922324045eb823701621e0c1d089f8920302c411b87791242247447d864b17ae02c411b87790f0612544898dc912221d0448d89011dce43f2489c91d1226240448a8c1511c524565eb8495123a100c47d864b016208dc3bc878312363b9c481876b233a4e3c36e88bf089a226447e864f05e24332489cbd7092a2474480890b880610e49c748fb91f6247247fc3a70e321bfa47dc8fb046e02c43c1891a91f72454396890b12262f5c05882370ef213dc27a8921120223ec24a919d2722231c2268dcb100a23f41d4874b05e21bfc47f871520aa2e9a489c90b13fe1cb45eb80b1046e1de43c1855109ee13d42a48ef10cca1acc5a58f4d178a240448988fd089a310a5e2cbd705e2372c00a49ff97ae02c411b87790f060e845e28dc91de2244449089010d12123c8e549f9978a31746e4490b816208dc3bc8bd70e5a1c6427b84f5074e1bfc3a590b90e6e13cc48588bf1e3224840e1876b246623fa485cc5f17ad241621c8d0691f327e44ff81c3137d23de48589e28d53293c93889f481631aa47708029004e00740119369074208dc0588901074e1c6478a879281630e8448288f7046e00742a180b30162120448489108d5323e43544c3d8896244a47cc029004e0074011936907420d5411b88f712020e9c38c8f15206523de1d08905123a100c11b919d11961e8473d888711f2240c5af88f70426113c260490b93d213dc27981c30ed626f434486911cee2782484c43900291aa61d08905121608dc3548481002a242c3548ee118c208044848911046e1204481874b16be402447c8913092630f448e49119206246c178836111fd242621c8911046e242c35484810ec61d1448446a987423b84a5a823709ee13c427a8dc90d523d3474d871918ce33da74dcee118c208044858dc909ea0e84a5a823709ee13c43548f4d002a3a6c014801d0f263c5438a829d228212bc4d89145092630f28a2c9a516be25a28a0c9e5089a) (q (ReplayFast.packedGroup 6 0x269c38284371ad64e94112946d125e25c44c68079224a1d221d4cb3709f6280c48683a889832cdc4868a11140e13dc27a871f1db227ac6f389a709821c1600a85ed08f62542260c0b1086e555c6b543a9942242dc1c5c9d713d639cc5ff4285833a13dc27a828504021ddc1d48a411486100c381838b14761ccc27d88c11196289c40a87a1225a27cc76c871f13ba11449cd8c411d2226ba1c5ca410eee290c3818403166e1cac058838b0e66289c46587a1225a27cc3a884ad091a27742288129097a31041e68939092627244bb80c502fe4e021d4c19d050a13cc10683a912fe2fb451b84c10cc6294428a86d30da2185472144c187520a14106897f042a24fc0a3821312c2080405892d90162154427b802909e61b4c3688671164e39e48cf43a9850a0854106820108061cd446587a10bf60ea438284c08e3302c400e80230da61b44334817b020e07f40a380928e0b12cc36986d102f607f40a385e08983100c3bb8981225a25bc36290b687532fb42ea892485131c648244285966e06741428a4108060a241c58a270e0e1ccc46587a107510fae38a8f148753130426187770922123c52189c913e6114c17889ae8717290420184f709ea243438d8a431db21c0c4f987331dde44b2144ca4108062cdc51d84fb0e0a289c48691b50e660f3c2498491117e25dc4e4889917da1a9c5198ed314790a163bb828507fe100c89283f71336296c49f89e5071627ec21f84c1106e21842f48a2d23f20a2414689b71bce292a1c5c72b09ee13d43a88ed9091a1c7c33642858eee0a142608e7b098610dc248848f0716274c4b589bf08aa1d448fb894a87171ddc14284c3091e39ec0588f3d216e25bc5f688210bc10a160ce8839113a230c4018735050a067452584f709e60e2c52886671cf2266c36986d113a23b7c2988e4687170ea4296930507150ea661d838b933602c41c786d102f60df44e882a9260614ac72342858eee20e4461873514b6200c279866314a20a141c58c3b0cd2266a1c5c5310a5a1b447104285816219a44cd82a5271a24fc11a82338bda25820cec2331432067450083a907162884201878507d61ddc5118805150e00a400e8023004e44b42608e7b13da10dc22a89730ea247dc142480594462804510840301621544014801d0046009c1008213041a0a144b984b3028e1cd446587a1225a27b43a881f582fe47dc0fa8469018a0bea3c2ca01143228842018029003a008c013878f0f0a084c1068215050a25cc4988fef16be276488d89ed1dde221a3c2ca25092a288420184c31072230c95288f314290e2e119819d07520e2c5008a191442100c3bb8a2307d617ec39a88bf1196209c3d088050f0a25cc8fe843708a24e944ec47858466067450083a9071628843bb8a2307d6100c39a88bf104e051c058822b0f0920160588201041a25cc0a38785a5b2263c1b1835d1352270c178841f13d91c665f685da8bf713d427992ce87d7178c5008777144613dc27a83eb08a210fc4ec89ed0e3e3b621f5ca19144228043bb8a230e0624c48b088cb0f42231c4028215080602c427b84f523ea2b6c25f89731386123c79e89ed19e23b64178871b11f90e2e5008a19144a1254510878f08060fac1c58931042a2b621c5ca19144a17ec50a85d5071517ee2018495005200740118027254a2dfc45f88cb050a1e848ff820d12e62d7c87889ec87d7289427a84f307d623cc2fd8fef13b210e44f68b5f12e622ec3008a168bf710dc014801d0046009c142844f087a27644f6871918cd0fae47985e287530674119879307520674119879487530ea40ce8a010466286450f8a21080652d427b8029003a13d401180271e2a3d3438a8719143627648ce88c1119620543d08e6d135224244f682f113860d846388e7b089e25cc5af8284875306745008a1f144213dc27884f3074e0ea437683e313b227b41b08439138639e40fd82670c9219aa0cec19d0ef606743c283eb033a08cc0588543005200740118549004e165423c85fb074e0f5c1f089d918521394498823b11c517ee0ce8a25143e28842a885490bf6240c4e186b30d2a0d7c1ad898f13523bc462e8a1d13b20aa48ce88bf11323c6432786dd0385240e0ce83eb0a9208cc2a18595143211e44888413120511e60588543003a11e423b84db123702dc5934911833a08cc50c85490a8616541f580b109ee007427a8023123517ee0ce8a250466286450f85490a8616541f580b109ee007427a80230bf62454488891ba9fe3d340bd8c691206024c2708106922b13dc27986890d2239dc50e49118826154427b84f50a92240c7a6926b19fd240e25180b109ca08c42ff89728bf706745128233143e15242a185950e4a0fac2a884f709e213d44e186b30d2a33fc67e8f4d02f6375c2fd82bb1de219ac3168715174a19241728d688bf7288450f80b109e213cc4c790ef28b60a8c20383db07ce099c2728c29174e08c44988801048a25ca1f5c3eb01610676058819d07d70dfc481419d8bf60fac119877f0e5613dc27a84f3033a270c73c89110eda22ec2e883e50dfe1c6c335491184660fac2a485430efe16540ce89c309e613dc73c891112270ab4339491182f650120cec5fb14460fac5108703094e02c40ce8c291262458445f88271222240427249118162153c014801d0046009c118823b12e6) (ReplayFast.packedGroup 6 0xaae11289fb13360ffc63188391076200c45682cf051314c436142258e06100c635873283eb047c39584f709e6295c52d89e7091a07d4508876d0806089421b82851cf23bc44e9899d06c231047779394844b0894142c71d09ee0b241468672844b1cac246876d0ea227f427b84f30cc20f6c8d38eab002907d6395848d0ea227f438e811f14ae296c27b84f3081a07d421b83c3234e099c14689b9133a19cc22383651cf2258c4e992db259228ba0fac11f14ae06740588543003a15243c08a430b2a160c728813f89b2136c23784711235047e3bf877d033a0a1409f811f08a210fc22a81f508a6089421b8777051244d44d186db0ea212b417888bf137a22641ae91090cce278415482ab1cce19a486942ab8d121dd2144c4f509e60aac144871f07510aae39584f1091a1d445e4829113490a260ce84f509e6407c27e875123ee412414484fb0bfa22ec51a428993560bc44e2835d28da26420fac72b09ee13d44a6894f0ea23b64246871f0981047e142813f05122e1408f83eb080607d44ad89dd05560df68c88c8485574dfc2018b370e5613dc27a87370e7a1bfc4f9871b14761ccca388277119606ac4d787a1097e0bc424889c883eb0a14144811f03ea09ce2f6894c83eb04fc11282850512047c1f584030e6a232c3d088c1102a0d540588b7504ce17b42f4895505261c6c4ae8b211cda2524984873d129e0bc44a5849115b60e8410095491245047e1428289170a04fc1128355016213dc27a838b023e29044f2839f07ee09cc4fd87511db212b438d8a4b055607d441c8835102e2dd47368275136e266c23482f10cce47dc4e88a511ce225fc60f893e855704fc3bb80b1092612444bf89d11e7a1a9c678867083eb02c42a88029097e0e84100820d127e25fc0a381f484e7123c39e826f14961d741fb80b111ae236c40b87a116ea12fc1d0826704ea080449f9549133509be27884f52121047e1428289170a04fc2018733071613c427a909111961e844608861118e21cc09f8403071616bc1428289170a06743bb822501621e1408f89df0eba1b7439e863513aa09bc13989a306b226f479e8cf10d3e25b2137c75108d20bc48fb89bd0e0a25b208fc8c110c220545ba811f1e0e168c42088f10162139c279875d0e761cf43fb89f5100a26c413983590cce272c523837d0a2634246dd411f918220545ba804110c222fc44c84e7204239b4137875d0dbe1cec39e82ab100a23ac4c5866713ee0f4c28a85130a2e27c443185d50f3a047c49643d391961e8445f887511324c0c1e98b730b9624b42ea89f0855718bc137804106aa1ae427982730cce26cc40f93030c9a0aac3688b1902f6378240fc8e909ce14542898517135a207c3cd85d5023e249a402c46900291e164308815032602c42798a3b13ba39b44d780a90eba1cf44f98eb508d236bc29588928e0b083456d46db98be27921c5c13f050a0a2411285b9170a2cdc3bb83550e5602c400e8023145a100c39988c110c20e2c33486d113220d8c4d580a9164e3f9411a809287172e1427b84f50e421bfc39b875c85130a140ce813f07160a24806901f0bd228b420187030e6622fc46588270f42107c27e875108ce47dc824869f841a47f227ec9ef09f627d21d0d12516e10a261c58289074240345164289827e0e2c14284030e061ccc46587a10806067480684c117020a22260c95509f625721f5c23314810e2e1c5900d0bc50e2e33184f50046152458d900d0bb50a160ce813f0eee08943958a5b1486100c39a88bf118e2304465882710aa20543d082850cc6294c1f584c113fa123c25f82010426083410a8963130225042598bed1472145427e89e7091a1cdc1c544fd86aa02c49c282672a9226741b182c3137214dc054857f164d13063bb83550e5602c427b84f50ea23b64246871b13ce28bc096812912c6250411a8b6f133a0d8c1ae89b905e2274a1f5c77706aa1cac0588551086e0fac4fe8751091a279c226844f1372258c17880a913a60c841ae86db13390fae21c8eab0896279a142c19d166e1ddc52d8a4308061cd446587a11182205445f88270e5613dc27a84f3149a13ec517828513ce1c7c76c86ff13fa1cdc3b7838b086e0ea69d283c507ba496a1c5c48f1e3a12fc0ba8201041a08544c093a912810a16201877706aa39b44dc8285270a09d44ce838b097e124424789d305e227f21c5c0b1040208545b78940850b0e7c44c84030162008c2a484370972113c21c896313fa1d4417891f713a6260406a835d133a199c52982a9183e399c4a08329046a373209fcb37033a04fc508890d07d63ab209fca07033a283c11282851412485c45f88c111962054430838b1132282427d8a030e0623b435c84f709ce13d43a88ed9095a1c7c4eb83fd2736269c17889c1027e4e1413a898d06ea1d74333880d0e76282c40e82a90d3e399a09fc9c113ae282427e84fb086e11647f5895102fe25c424e80b1134e254405489d707fa0e7c39183550d72007496382bb0cce0dd4505880d0552307c3dd8823027e04c2142ca070eae13dc27a83a8844b2cdc27b84f5050a281c507822507d628441d4c3a91db21c6c2f48a02875328441c5c38b0bd240345014225850a281c0ce8a0f166e02c427b84f5141213ec501890d14221b1490b88c1119221843cf83a90e3e130476c89eb1bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac05884f7003a13d401184f302aa185c2ec85d30c3605ec0838075012605fc09e866b05b239e4330876d0dfe1c7c112902312c10896385873111961e8411e895112be25344a58b0b08a2089211ec23d13ae0494497423d88aa2c2c0d58adb07a224a209eca5b1422258c51c8941242e100c09e820f1dd905fe5268a09149624ec4ae840308aa083c1e841558bb24034058823d0f02047c09f82230512008c01386170ba605ec59380a9150605540fb848b02fe0054739844113cd0a26376829284471de41118745027e047c395819d0a8613dc27a854909e6165414483f7059e24347a68a490cda407c8ce8583119639443d08439089a113c27e84c123ee412473d83610bfa22ec4d682f1138d0b3e2a4811f0a86165409f819d09e213d427983e50cea1744167808311be1602167c19d016213cc68e852d1926022c2f0428984461cac3a28273027e047c0ce84f709e6277c4f184fb13b624341f183610cd639e44de427389ee13d447f4223827e0674111890d0ef63ab2111c19d027e1bb43bd82931d5904fe09f871509ea13cc3bc81f585264b3a09fc4f109ea16e414485b909e213d409f9091145d04fe08f813f03ea1e0411184370b720b3c1fe84f709e246740fd88cb04ce1e841398649044a1c6c5154273a33a232c3d088bf104e07ec13383af016213dc27884f30c921c6c4e28e790ce60dec1398933125634044aa8975104a107c4f742cf89ee13c4501871b03f6099c32442ab81164d62139c24316dd08961b08c408447047c0ce813f03ea1e04316822504e6295c52d8a1107fa088c8ce8439089e22fc46589fd12c620243d0875105e247dc4e9898106c2124426181d7216e1a2419842738f0209cc151c4f109ea16e4144d091145909ce38783af0c5a02c401185490446114422c8e7312a21d4417891f7047a02a406a89c10c2e04140808355070a01d477c9108844713cc111823f8c3614ac70a85b90b4606ac8cc4225827e07d43c08225002a08ce1d784571d8d089650889b9089a00520fac13f023e0674058854f0a8613c42a480270b2a1e540fa8a571486160c11984db047e11d42308963044a063c7e7871305ad08fe52d84370f2a136c26c85490a861654058801d13722c9c77180b7133a118c34e82728467129c058855109ee00a427a8e510466110476c871b05f628bc6348129128108ce0588389185208c613785e283eb047c3ca84a70a92150c2ca813f033a02c400e802303ea290411982a3071230a449c823108b2256c11f828884630c0c1d7862d016213cc72881290a5608c424b80a91b5d0a8e4d78457002908ce1d784370462118c5ff89f2846309bc1e641f5827e1c3c08f823314aa0ff439a88c1102a07d421b83b704ce13dc164871b0bd228aa0fac11f0466295409f83fd0e6a23243cf8795075e07d411889b5002908c60ce8531023e129c0588389185224f43a4897d0462139448085e08467047c3ca84a70a92150c2ca813f0c5a0674058801d0046160c15182331ca21164222845712c227ec4db823b01521d441788389070604248fb8a7d012508ce2c1879509b2136c155847504650aae0588543003a05ec59380b7037e38947008de3039e423a151c19d0b06047c3ca85490a861654058801d03ea136426d82a308c2118c48d42a3827e1c3c08f819d233a230440a83fd0b0607d421b83b704ce1e542a485430b2a09cc34e82a308ea09bc2f485ed12a90a8e21b83af09ee13cc164871b0ce639e42f4881884e71e542a88029044a11d417f4225875e09bc49589550252248a0fac11f0f2a129c2a485430b2a04fc058801d0046394422c844508ae07d41c48c29044a0a8c4a7422589ee13d476c871b0bc507d6058855109ee00a427a84411db21c6c17d89ab18d204a4493413f823e06742a184f709ea15240fa8225094e1e042ca813f13c62e144ee89e50b061cc446388c1115a21841398e510556268c22486c313aa0c1476c86431c690aae058801d00460e2461485ed129a0a8e11d828981520e0c049810884e70a2423a82728513136c26c84370162150c00e8b27016e1d74231873d13a904fe2a4811f0a8608943c085950e5602c400e848d0eda04fc206871d09e60f0c146828521de40641f680850bc108960fa811f0e560674112828913ae12343a8876d13d60a8c1428eab05550a8e27982a2851308940fa82cf13ca07d41128289059f047c39584f3091a1db416782a38546469a167c72b091a1d4408f819d050a0aac229843f13490a8e1ed840f21dd0a260fa84030e061ccc46388ad044a047c0ce80b109ee13d44f182cf002a1154739894d1db20bc432189bd1cde0d844c482a3051220a2167c9a308a60052112c1f506fa275c08f89e3033a27945c284030e66232c3d088c7115a22fc44c843709ee13d4112866513c20b3c36e873d13aa3b6438d89db0bde253423489a306ce12f436183cf0a561942167c437059d08964f289e309ee13cc4c4867306d239e411289bc86fb10dc08f819d05560a12167c70308060df2155c72b091a1db427b84f31cf23bc41558a0d14aa273c4cc835d04490aae395848d0eda3bc427984f71cf21d4415589c113a226fc4c3913912690aae395848d0eda3bc4155836106be2632155c4f309ee1cac246876d0cc20a8477887510556283c4c689351052231c29888ad0d85) (ReplayFast.packedGroup 6 0x10dc05885510a920a2432186650d5a3e2c766871104d90a362a1854909e622541d442898aa213dc2a484f30592099c14682e50cca1ab416781fb14ba29541448a50859f15242a886ad09e627a44f189e105131a44731852d1af5088e08f80c90f161e3409c84f7003a53fc11186ed051254141644289874e02c4123854f08ea50bc14482ce8447047c064878d09b2132c3c580b1048e04e42a8854f09ee13d4013822308ea30fc230818f0eaa1bfc198c71b059f0b3c4b08e8116690b3e23a82cf05af276c4f385ef12990b3e23a80270a9e11840c780b109e2467445f8827059e04b4495871313de28bc16b83b91f690b3e2dc89548447047c064878d0f1602c412384370272150c27b801d0446194c164871b1962118c05b82cf1f722cd44b089471dc62532167c9ab134604b44a442cd9dd208da140c99d133e2624121c739261108de058861721cd088e01180272186507a064c13909ee13c4014801d09e61c54324823d04460d5416f831929c20f8c33994ff01920cf473b4223823e08dc3c981390e2a13dc27886490a86152444a8222847b13dc27a83e507e23d32111c61b02f602c42a18b27020e465c18f82e5044508de2a185490f0e13642ca8478844b02c400e8023164e2fc47f2422388fe507a09ec329007643ca09cc1390da2152409c8543285104e609e88f30446047c09e80b109ee13cc112878b0f1e0e44362817b047a08dc03a81390baa022c3388ae50cc20fb4150808504860b341408a350c0225e2166c9dd0bfe25b2140c281132a17fc4b3428187f20b32121ca5d149e27a45fe899e8273047c11182250f1e08f41be811f044a1e3c058878b0722088c362817b047a15440148ecd1e4a04e211ec4db002904e608f82250f1e02c43c583910d8a05ec76684130cce2cdc111813d0a86007411b8b2709ca01d411e80b7187e0a4c37287010bc240140a8813907160b3c121893f12c204944f242438e6222fc46488990f3e090c14042cf925226f4092894a847b01d43c586670f1e2cdc27884f508c6170c37287010bc240140a88139071608f439888bf119222643cf8281048627242ff896a850329144a183a11305090e5ad8a3d0bfe25ea11eca5114ba274436089fa844b02c42a885430052007430d82250f1208f433a817b164e090c140831717a5091623180b6844b04f42ec811f027a186c3c686d3046e02c4593817b0d8a088c1be82d9002a3a0480680a9078644342424223823e04f40ce80b1044a0914167878d06620df41c786c50c1a16bc2798e6102f613cc11183cb1bc6391c77a8e5e879713cc2958e451bc206c443543c381621544014919e875339942958e6286fb0074011809329ca08da198c2450bb204f2167c245044a10dc09e8789047a1764140423d8f1208f2140c0b1003a008c0bd81070126104c2728f99027d091608f82250f1602c43c78391046e10dc2a88029048a31a47928c28848b1e2c058878f0722007427a802309e6024c20984e507d2496a11bd0e70161089608f861b0f161e3c27984f50c3602c412085e10ba20fb411280b109c20e4427b84f30d8a3f943308f750ce20c541774225816209041c8843700463e5492986c51d7a0c8474c413d827a186c2fd413d833a047c854813d044a1b4c857866d0162007401182450da205ec5938107046e3ab43c4901f242e230443085ff2092129414084371f223bcc27242818e72405211bc19d09f61c0c39c80b10a9e009c20184950e66230446588610f424e844d580a9098211545c084bf2092083c0fb82372812063a122c5b91451089609e87830bf5088e711852b0da2389209ec11f215219b40ce85510a92292409e82231d5a100c24a813f0d1249ac359822509f6484c45f88c11e3220543b587370e8209cc27e89db05e239b44d54225892a100c5148b45117e3c643b586a90e6e0bc413989b113be0d9c226938e844704f408f87870a92150c2ca80b10aa204fc359837f08f231a42f1413f8cea3bc4335413d8cd619b40ce90af0e06047c85487390f161e34058867508260e3477886891f323d9c21b813d14521d7446b88d111863c6490983cb240504f685787030e720a045a2411f848a04fc09e866d033a047c52482230e5602c427b84f509e619d43358e791de21a2416790490f021db47568403092641d41b083e3236a1bfc1048701046e41dc045857f044908de11b89328487090c0458106859f091430b8bed016204fc08f866b0cea04f40ce84f30bbe022c5b1841d29ad091609e811f0446150c2a4859506fa1e5434e85e2827b04fc08f854304461cac0ce84f709ea1524279813d0b2a1e5416784a7066205ec1be84130d3a19ac5418e791de21a243b686ff0e021c7c0aa85e100ea05441d48a41147e27744e4897712721c8c398839f07fa22fc4638245115a1af435f852b064a37821d4c3a914aa27944bf893f235a0fec3a487d911550ea639888c7119222b43cf91ad127a25f41d0c4090e910e2e525893b147625e4204820b1dd50df609f811f0ce90cc608f82230f2a04fc11ed2bd016104f62a88029047a331409e423d8162185c2ec861b044a03840768f10844b0674279815582aa14b42958d7682ab35cc2988e5e827b0a243958155027905fe802867482ab0f74058801d0046185c2ec861b02f64c3c083413d8f02047c09f82230512)) (q (ReplayFast.packedGroup 6 0x230443988610c7218cc1da86dd0eb90b262a18549285109be13784f309e2032472b426f859209bc33a42c98a86152416485d90b2a02c4045838a859303242a184f10a920e3c2ca82c91ae214bc72d433d819213c427985811a1d0b26149833d019216bc05884f10dda141416480eb1b690cf62a18549071e165419e438f819213c430d861719a20e2c72d82c989e2032470e855f003a008c04984f1059216bc0648549035614141758db51c7e3f0c4358dde87170324278833d071314bc6b8433d819213c472d431390b6041a176c4e705af017474182cd83ae301a164c4f109ea1b942e142a5943e03242a884f10a921cb4395926b143a28943488d1a8547032427882a18112343a146c60f23a508462af82110b0d0a261ae89ce850f0174999428188ea555a138c94712be25944b1894b11521a5435f424587ba3f5a0cec96112a225340ce81fa84672684119899906ce263211fc95f128e0d7c4a5423798ce06741c5423386c60d5c4e0423189022da2112c4f7071d07d64eb898906ba26f20cec19d129a10f44ea419d889e10e44a7413994ae28441b4899c823f047c508823313ad047e08f89e7089a26e208fc4531d8d032606481390da6047c38a878309ea13cc0fa411f8a86152444a811f0272089411882370162150c00e8023164e439c049819d047e12846148461048908fe11b801d0046024c08f80b10f1e176411f80a904e2280c4eb812d12a109c613889e5145a04b44b04271846e091c08f813904620b5c08f878f046e1c2406481390cc60bc44e682cd06fa0d74096894a848f26244c8812d128d08fe11b801d0046024c08f878f0bae04e411880c9166e150c27b84f100520a5405b86492986198c3808247047e0e242558718847f01d411f8a51136e27948a082a504e2460a11fc0b1003a008c11f84a9104a4f447e982a106c60b32123ca11141e26344eb89a704e208cc0fd419d8162047c09c82250462439c11b801d0046024c593817b0aa200a4123819d05fd08fe4e682cd06c626820cec11f027208c4064862d033a02c42a780270152063c140878f0bae07dc1c4838b05460ffc39a88bf104e08fc4a68965120a253a11fc23f087a0c4a11fc4f3047e3942140c4f509e61e2413792ce846302c430d878f048208c2123c2250272047c6588f5701622c9c054831f0592121a112c237027218b408f819d0162150c00e8023004e13cc1d7844b0ca608941438c8f01263d740ab8b27016e064c59d42258272194c225871d046e032459b811f0162008c112878f08e6117c2068c2909ca3af47ba8fe4844b02c42a1801d0046186c11290e7016e024c2338f2a846f032433481388193047c058801d00460324140828d0ce60a243c6878b048e088c04982368597251c4a8836912bd0a2614480290aa20a34a7f81390e2a13dc27a801d059654145e342cb851a13c4a2d428d867a0bb4058808b0502032409c811f09ea13cc165828d06621c6c1f4926c859704e427b82cb071f13c47b9433d859604e414080c9023e02c427b84f123d23dcc198c78d0f16104c7b342cb85020a240648139023e190c17282e3051a0b2c3c9861b046d0b2e05885430a921e1c2ca817b1fca3dd4083428d81621e343c58f6707c211ca140c35507c60a2409c811f09ee13d4279833105020b2c38e865329fe19cc13386ff0e6e0a343c683950e9639dc344833d080e247c3d0880729a20e3c1e78a13137644541de438f880e53441e793c6867b297450789b713f642e421d876b1e360ef2146c13905020b2c38e835507c613dc27a811f066253fc37f87370ca6099c339819d0162154400e80230a92009c279837f0d6619841f682a1010a024c146955f14ba274449f8695093e01e42958d74851b101ca3494d08503047c09c833106aa0f8c144819d0162154427b84f50a920a044cd899f13321c74a7f86730dfe0cf43c6837f0d66261c34a828c867b1cdc4cc835501621d2c4c5833d0f0e0dfc4ca89870b06127a19ec49b130a0d5427b84f3072a263473b840308761a249bc84bc866302c427b84f1071a1e3438a82df0c910a062788029003a261414a899b1312516c4ce845705010b2e144811f016215442788029003a0aec14a945b25861e32144c13909e213d414487150b8604e4144871509ee13c408f8331067a13cc324828b0ce615242a880b106ee1acc33082a129fe13d41aa83e30dfe1d2c39b826708960324165898b131a24244c442cb8596283c50192c913810b2e85c83ff059620044018f19107223e444388f687172814509860112e10cf62a18549112a0cf21c4c993133e18044b3438386be0da44e0437d9322280c1ae89c4867b047c1988793027213dc144871509e2192414588fb04490cc609c84f705121c5427886490516032408f80b10aa2150c00e80230a9213cc3c383890b2a05ec19890ef0d6631a447d8f0e866302c41c483db07ce30a4272829321390a26064811f01621544014878d0f16091c1448bcf07050a2605880c9023e1e343c583890512091c2a1801d0046152427986730446024c877885b112a041a167c975128a17bc4c0428987b60f9c7b342238162154427b854909e631a47c886b329a5032609c811f033a03243c6878b04460a240588247051613642658c3f05931184013854f08ea063c27b84f106621922144c78d09b2) (q (ReplayFast.packedGroup 6 0x1dac77d8a5e823f1e1c3c08245086e047c4b1896502731ce43ae411f886e118c23889d524ea279a042c97d12be278c1048a0d08e2091200ec4f509e609cc01485d107da2fb42eb872f05920a0430d801d0046024c877833907d20f740588c75020d009e27a84f3019209cc0e180290ba20fb45f685d70592186c13780b109e20074011897f127e009c08f80931336021403c90ef1aae0d0c101820903a204244b08a0f1a9a06fc122411f927e28b4058837b0116080c1048961141e0914238812913c9022e06484f11c39009e13980290bae24fc0648bed12fe29542a884f10a9227440138209141e1e0452e86b30d2a3972013c1c305920324139861b00522fb44bf85d7127e152401180d5010a022c4e88a550162153c27880271b8e3c4417581e11c1a37ac1ad818b037e555c4db408b819202c427884f3020e0e3450782091c3254ec70d408584e6070c01485d7127e03245f6897f0c3613c400e80230126266c03c8d5703ae3512014c273010a1e043bc826f0bbe0b24140861b038602c42a8802900461524045811f02e6065433a8139031e02a408080d522be08ba0cec82b26f5063e1aa80c90f021de430d80b10a9e13dc27884f500461524013831102020354117818f1db21c742f5894d12c625444b08a65129504e60588109027e02a409c837d0bde0b2a0cac0b10aa2153c0118549004e0e140848107015203545b1822f0d6242dc0c74173823e021413785df016213dc2798e7905260ddc339866b05160aaa08fc1c3059209cc064808b010a1e043bc826f0bbe02c427b84f109ea13cc7c58e79052619cc3358285082e0dec08f82ef16da190c76c8484827f032427884f31ac638f42978e3a811709cc04287810e5609bc2ef82c9050202c427b801d004613cc04586731cf205cc09f94e104660654a2c877127a104fe058826f0bbe022c33a8171027e1c7414883c6827f05cc27984f7010a02c413785df011619cc73c807504e603243c087790c360b2427881f5195206740fe80ed0bd6071409f894683fb152401180d5019202c42788a7d1bde02a4167419d816215241aa819d14fa02a412341f582e610dc27984f7010a02c413785df011619cc73c816904e61e043bc872b05920a0430d84b322de07f4a2c80e10eea1cdc0ca813903ea0674984899a833b0e0c1448a0c832b09bc2ef80850e56055c06484f1054a39020b9c4f309ee0214058826f0bbe022c3398e79019219d40b4807504e61de430d854f09e2009ca138f8b16d2091c09f85eb1bd23efc0c7818b095a07f209fc23f12c62584ab78828810b09bc2ef80b1027e022ca7f826f0bbe04fc0b880b101160214164828104e6186c27b84f51e9a19d45d580c90f0e02c42a784f1004e1c541128c6704ce507c118818f1bd2067209fc2c904e6021413785df0502186c058854f005200740ca817307ba051c5d58223046244fc6338715027e19d414e900f2a91088e064854f09e2009c0c58de9128a255c300896482e7070c27984f105920324139861b050209bc2ef8085032a2db43c380b10aa200a400e854902e64b641ed84110cea43bc11287150d660a544108231046d065627b84f51e9a08f41ef8172810b09bc2ef82c9050209cc30d80b10aa2153c2a18029003a1e340428195071a042496c954907e2091418f919708c611c43aa8ed70539065627982c9010a09bc2ef878d082a09cc30d8195290e43ba0cac0b10aa21524359837f062502163c6826f0bbe0b2414080b1003a008c04594ff0ce6021432d8f9927a10216058808b01921e3425a815704e6186c30684f709e213cc73b82430446021470f8e41032a06ac6fe823f044206fc3f791131b6d090e064878d016213c41aa80ed09b2072c2f58270810b03243c68169010a02c404584b502ae09cc30d82c90c1a13c41118437054a090c70d8195035637e411f8221037e1fbc8898db284871aec52a89e314b2090c52b42a585920a0413980c90c3618340e184f1004615242798e3d1c1a38ec1768dd31f8603548c78da8854706bc88e429389ee13cc73c89128503070c13780c909e20cf40908cd084e709bc2fd41c384de13d427992cf04de28545108707143e09cc15282c90e620a8c45f8fa11e321cdc1408f150e9628944f681c30936270c48a876a850309bc50a8a210e0e032439888c710e60b2447784f109ce13cc1408a1b0c66395c72d86230abe529a140ca2304e60a9416482a31f421cdc1378a1514421c1c06487311182218430d860d09ee13c42798649050226a472b8e5b1c3a1d742af93c50bde115c229886510de2764500884b0fe60a143c0821d0c9628943008518850309bc50a8a2101620a2c148898f13b2164c0968a010502254a139ca210e021cc4152826f142a0a4c37386ed019202c427b84f10052007427a87151e9a09cc50d89d9025a04a44a989311ce226a414e8f968527231c439826f142a02c45118293086e0e3c4ec812d0252115c4a989311ce226a21c7c70101921c7450d863904ce4c6c33a429384de288c4608861142a17a42f78a1912a6186c149871d143600549cc846713d90a4e511826f142a17a450c88c7115a288450f80b10e422764094893126121cf439c89ed144a1e0485b8a010d12164c35f898f06aa2dba137c0c904de0a4c38087170e361c7c5118a21143627641fe8733118e) (ReplayFast.packedGroup 6 0x18b432085af076a0f2430785f3157a220c2ec87ff012a0aec00243a59d42024404a934321b50a262dc828884df09bc07682ec874721f4189437da00a2f6a146c52b29590a2690f828909fd09be137828d06fa0c5c7c68f331bd6064c0879287074316bc446439b86a24214216875f194d0e0e0c9837b25f10a367118f8d051a0df2137c26f1c210b2676885e284df0b24137857f020e010c041838f0ab60df400a8ce10306388c7b58fad0c761904943862d0b5e0e0c2df90850f7e46ac74a81cd0646549a1c8c60f0be10e3e1be8e231c3a0e362958a8887172194746918a87071fe43dd8e0b036e4db21bec26f1b990c7e0db9452859f14aca4242c984de388c6f590a51b990a3670e8deb03c20a32137cf5f059e0c7c2ad826f05923b121bdc5af119d0cf600e907d06a21552137c023059e0c7c06b826e867306dc467426f803a320c2ad857d010609ba18fc2cf0b3e008c2bf817b1aad0c4e30785f6859f0b3c01183131d8a0c5c18a8d5d1c220a747058061002a012c2ad8fad011e02443349427076a2b0a189c57f05da120c70e42ed80463572167c02301ae3572165c3430afa034c7ad802124fe01a43648e6b23c20e6a164c317030d0b162e083c8856f3a3442582c523550a169e281418066015c2758865046221940a0884b0e4e4f7211fc72d2975036e79c80170afa036c3648b8b0166151c9354023850a08fc0118e230a5e368466f8cdb0592389c15b8da100660b3c18182ca859f157c297860f1e450b2e2be83431b420c2c34193bb002a4bfc3258deb27ba53aca7142c98a5e15fc0538dcd1f4e3c22162c5fd24410ae604d855f09d62194746884b1d2a4f7434c87f6850b08fc0118e230a5e0a143448cdf19b63d7c15bcdcd05234f140a0c09b0066015c2af852f09d6219c43288691d1a212c3d48e9523564f74910807f055212740a082c51046227c327862724910a16142804b0ab6388c011823f05221ae401980570abe14bc041857f19c2389c0538dcd1dee1e94432807f00fa161c15d81570c1a421433985e121de1bd437386f31cee0ac409f8697029d0a16711852f278a14bc14242918066333c994864b05760a443648672852322d44328e8d10ce333c2758f5f1b9a0a44713428590ce210c142429181363a5434c9248850b41ec70e41ed8a5e183c0f6423f847e008c8178e0a847f387411f8e230a5e432c6d042118a5e084211fce1d1c46008c11f86b90a5e0a4211fc28505be3874297855f006a08fa142c52f1c120a1435c8290850b157c01a852f199e4ca4a74940c822b37ac0c990b08047388c01181151c2218c46d04115822a3842121c1b5116d045602b855f0a5e15fc6d08e0b030600bc86e943d1eca0aec1af86b90f623a3494c875b1b9a05ec70e40239c46008c1498e10804738447118031050a090c03a857f0046400408a40238a5e4a1c2d788cf036e06840118e06850b090c14e9329057651247054243848638442af852f0afe04e43d287a910d2161c70e817b2a1a3732121c52f0afe0adc70682430d720a12121c0351c0a157c297824326510ade297857f1c3a05ec6e682a58b5641ea14ec6bb1c4d0a5601780351b350a4e2978ac902710a46307821085133bdc42042859c1e0842140d0371d5109ce01a855f0a5e09c62dc921e848f007402583510ab60d0c2be824684df0d3434182478aaa156c02590851cfa1d3c89842458bc6080c2f04243857608fea3d940c847b03846ac8d5e846f06f4214944284671aac92b423187460e943cb422f8e3e103c1e34225893a04ec262422383c215bc0d1911e840b046494d42038e363f720fed3cd266a47ec5fb86650baa393a0fac3171d89070e06c8680826f10cc8424133876a49545b24003826e000c09941a7a39a48620cac1a70c2650820c7cf71020905ce413937a827f007415882b7005504e62978e52825331cc8b7905b0209047e2d792f08193019415c40b180ce404a045c429037a508c18040858602119417d402988ca4e92013c47709c9008e7c68dea803b007406484f101550076139861b0116070c16480c904e6186c01485c504de175c0138085118e21542a48bed0046007406a80b1023e14d427882871bbd047e06484f109e614bc70c94451bb502c606484f11c3614e4a228ddc803b070c06482c909e2007472d80c909e213cc2978e56803b09bc0e182730052175c0138085118e21540648535003a14e2042cb450e6a1024499401d84de070c16482730c3600a42eb84f509e61744013801d01620dec0458bed010a24f44998707168a230446588610f42047c4978403124a081449180b102520d9c49380a92aae32a40e24129892602c4278813f097a075c21b8dd301ae072a08fc7870f0209144a08943086e04e2042c26f04e6186c01484f509e61744013801d01620dec0458bed08121cd44608861010a25d41048a030f0e1e041228a2f146210dc39c9276810b009c06484090e6a230443082730c3600a427a84f30ba20074058837b01162fb42788707024e04a4042811f02e625c44a2896d16d63ecc4b4417384e6032430d84f509e6070c01485d1003a02c41bd802708121cd4460886117da0b242eb808b010a047c4638873117e3c641ee84f709e2008c104895113ae4dcc5b58a09134e18cc71f838b0c6e1b7433586bb03b23af4182875d1cf2)))) (q (q (ReplayFast.packedGroup 6 0xa1c00782d70736008c6e08d87179640bc6d6439b801e0a1c16b8023088636d216bcf6b09d6008c1cd844305ae377a1bec4431ae10a1e007828706fa112c0268645088e350a1fec3fd1e9d0df600782870afe0df46da42879ed6112c2bf828728e635c2225c2a7004511260bd8e5c888f0184220c2e51e5e024c1fecf49274a3f321f5c7650d5d0ee60e687650c110df61be8dc0876711046b8437d814e05ea143c48307fa05ea099c5c5035604ca007c00f004601740d5815884ff18b44624211861e10a4990415987960a1a099d181281e4622068c355095e0c840ac400f8266008c0418d87197236941088db50fca350c0308047001e37040688fed03e607c41be4159802a072c25c83b51682188459e40d18afa008c6d287e51a86011c30a855f1b261a0c1a6810f035a45a43b285af22621432007cda5042236d43f28d4301c236b402380610c2a32dc6598cb901063a5c433887d02b20ee421b84470a8215142a380d1089206ac181915703de16bc2d985bb0a1a18b4007867b0cf24542007c1ab0c2a3a5c433887d22ae16ec43787f3028621a402f81ef007a21b445387f90d76157c2759249001e09fc13e83eb07660af41ae87f50d46235c3b3875c889310a497f82ff018a43d2223c0472a6214221dcc6151d2e21bc3f9886d10221aec2578015036212e497e82210576055c7a741599b4a1f946a180e11b5a185474b88670fc60562108c6150afe120c1dc8d43014e37043648210847b03b42244133826608f402e8023250e16bca8e43bd835621aa11ec023026608f41de94911c7e03b42234449863a06fc591444780ba025c21ec157217d10360ab8096877b008c02e855f292230bc6fd8f8d03561854206439b88863972099c23d010610f4099826e867b0c5c00a41338ab6008c30a83bd026645dc6ea4133804618541de8cc9250e16bc2ad8fad0c5a010c041833d0d7637940d58fff1b8641f41cd801522ae220c43f87ff0f9a04ca1cdccc90ab6020c1cd43bda50e156c7d6804301ae01847df808f0cca0ef219ed2870b5e156c7d6862d0c2a157c114833d10ce21f43dd87f92192370c09984459f1a0052137c55b1b9e33ac7d680e1250e09bc715833d0d7638da21ec23d004610f422184419bbe038471f443d804610f4221859f1bbd10f62bf840f0d76157c114886d102210f42218ddf0156035c7df8aab05760c5c97e8014887b020c181843d0a82110c0218ddf1a324bca21ed2af083f110c6ef440f9bca120c72e43f99b9e120c7174133807a0c14099401180222d9219ec04301ae01847df808f0cca19a42ea8aed15aa145456f423d804608f419e83f9081d10765d481bf020e3b22207c0231ae2103c02e855f185e354a207c6150afe103c6b38ba9002a06c489087bf10fa2faa207c0b906aa041c7648193037e103605d801488130d0c11f44079ebe352a19ec023047a0a9c041857f1ae2352464f833d1ace029c1238d7a867b008c30a8083067a35ec2038e9686f70dec943433d8096156c64f857d250e142c2d7833d1ffe354a203c86710fa06ac5f54133835204ca201cd4907fb029c6bd43b98afe05ec29591431a920ee46ea43f98a5e015c75343eb90ce21bc43e87f90fe6455c567827e879b15f41fc43cba31246042e2940e877b17642ea8adc87732ebc8e2813885db1aec9df426f8086035c805423d8886008a064c7590bed0076175830d008a3e4c12f903505c24f6c92c90eb003a45bc13794cb0cc60322011c0231c4504662168f0c8047046411e920b004504ee3b687908047046411e86c907720bb417594ff01c2011c1e583550046020c6e68e0b00720ef405187b90f621ed43ff8e8d0f9a46ac09d8015298e532401084c717b504ee0da8039076a4a5c31687fb000a004412b812f02761f6a1dec30306163f7c8078015084a00841de423d87720bb408c82eb22220ee41768119004615fc11e8dcd19c20f2c17580470106382c01c83cd01461ec43da8e8d0f9a3a5419186d30ce643bc1ed83e7027e49640858157036a04bc1da94ed00290f361dc82ed079604647058ce105d6011c041830b002a0f346d890ea879b0bb470583cb06160054181811919c20baca70826f85d60e041998ffc823338441f5826f079a0ee40118119010615fc0828d5d19c200a208cc3cb02320fac1e6868901320ee4011803701461ec43d98f811d1a219c6ae8dcd1c16337c66d8e95036a14149db930b02222d3c2d785bb06be1cec797862d1d0a096486243f98cca527a1f5ce110772008c1e583cd1aba0fac1e78e0a87d7020c0238ce106a2018408c910127e21ae444b945922de4f4415d90050a0a16bc28685df0c5a2e8c0a943cd9c220f2c1e68e271b9a0f969918e9c803b00745b04153803a054a1e9c01d0e8d0a0e00e828287a300742aa402b803a00aa1e7c6fb22910f361e583b9004635741e680610c8a0b9475e914902ae16bca258b24879b3844705829d292900a6322867f05ca10d4a018fad1e5e237489985450a8e4e94014841108fa406c0b587730ea90f2e1378da087870b74022875287730ee41348e1c877b0bac807801b17b50ee6137857f1b3a366c30793c087534c6ca9543a585d60e921d3c64b0d6d0e3e0ab85e0858b0b1455c426f84de0e3c762831704de0e3c76481931d8a0c0c2ad82ed002a3dac7d692871c16) (ReplayFast.packedGroup 6 0x212c05e91ab248e0c9419381e308821c9c31386d90dc21cec32785f10bee226c44f889910be208c45f86330256049c09681230f2e1e64160800506b21cc420542878a3e180c32583ea823b0a1c6b38297050e4c641ab85830afe01cc05c810300ba157c2888d6122020c1c3d88e8d017a0d8489080230c362aa408e8acc86af0a5c17ad50126150a5e14380731a850a1e14386890a5e0a5c9e2802f0a5e017404d855f09d6219c432886902821ecc74682310f5233949224297805e14bc02e855f05ea0a5a19cc86710d21ecc3d48f6506ca3d6217ad3c50c1e21947918e8d06b602f214bc02f0a5e157c99388b5287a21941ab925c850f1a24137852f07f909be0398da4830f475409cc16b0bc5047626d83208237151484240c983520052056c0f103764282039c09f0a2200a4039948b019101ce03980c9013e1444056851101e242840dd811c80e7027c28880ad030e0df40c380c9027206ec7c78f7d1f1a0a1c2a38fe3095201cc9b583531f0e3d1c1ed948c80e706ec7be85471fc610cc2a281e7050e097c7c7826f009214441a380730056046ca4282871efa151c7f184a9197a330414f867f052e4a52137c1bb0abe017413780bd1d1a1082137c323050d061e7b580c882cb05940b683e904dd032604f8511019200a4295852f030e418c8088d70830f061c04f8511019200a41be8511052335b4139c16d00c609be84e933920b5092e307853d2615061e12581870112027c288802901d63b14181855b221607040c98a63250e16bc73e862d002a09bc10d803d076a09cc6e1424b813e144401481870496298c8528df084e7043c8368135057609ae3e887ff0009092e04f85110052061c0758ec50606156c531804b214a0224669816502da41b484281890862530415d830111c20d2c701418781924a1c2d78e7d0e36156c04f8511005214bc2af84eb0496359c6a481c301b20f247628ec90606064c7c780d90402061c6bd8d61002a354c35d803d076a02740878ac3026a198c3e887c90f9a2b0456288111d161fdc43f94110d3217e46938370849703249438e7d013e1444014852f0abe022412590a51aa5092e02e81bb1e6616bc38d855b00963e3400a8c9f1ac206dc83e9085007a0ed42df82f521ca1a5c0858323026a2cc405e40c9849609cc0648139013e144401481bb279204e40dd80f11f1e377c6a4907b109221143d7886927c2546c0ab826a849709cc0648139013e14440148f8f03760a4402180eb1bbe41ec422886902da092ca8d42918272027c28880291f1e09cc0648ddf206e0f2a144c1bb01e23b22142c0e11b9d09ce09c80c9013e144401481bb1d9203c45318f8f15920f2a064c09f0a2200a40648285027206ec0788ec904e62a249e48d7084e7157c1488035051209ca148c41f1cb90a1609c81bb211603260648291050a107c724428580ba026c2c682851c6d0a4606481390522298c6b3805d0b1a35ea148c455019201742c68a891cb9032609c80c91f1a00540db837a8193032419c8689054a345c68982911c5d0ce6064868904e638fa064c1390672298c6b381390d12026c2af84eb1f1a00540db860f278a219c43287f710fa03242204339827211442a085450a8e3e3419c80eb008604e40dd81e70abe114c2c488651d1a46ac0e6818b003e35b219cc3391ae111565448e3e88a7022435c926b1e0a1dc4a9b4451827241946b88f8d067300542dc8338830f03640c3444b9532375221dc2c5002904e604f8511027200a21e0c2a71aa504e61e0906302710f0604f8511005252146fd8139290a14441e0811d81e23b0c2a3853f063601247af825f2072429c19986f50dce0b7c7c38f2b078a0f7408e802b280601ca1e0d0111ae2015c01883111ebe377c275810f034203c41e0931d0382006c8f5854701f20bfc191841b1d2a3a24a0843c1815638bc00a84dd076a0f0455284e304b62adc73f843b156904e609c9485013e1444014844b1ed638fa226c4db04b5112e2258f6b1bf5112e7b590a51bbe036480090df1cba106c95892912821110e30a8022870700f40db8305076a366418283b5210104e6a4281391c7e110c6f842c5838241a209cc09f0a2200a4a428383027237ec6e180d9038637b4162801482730e0c04f8511005252142218138858b0ed416244478792170438e850e858b0b14943444383420dea09cc1392946377a09cce2f278a21a43d481391ae10e0e04f85110052521485284431bf60e0c68544439aa637b402e858d07f91106746884b1d2a491c19286270c9e227433e441f85724f121fec09b050909ce13993c486f30c1400a424b999202243068253049612940b24273806a026c43388650282210c746884b04e64bd42808e95248e16dc1bc43cb9baa352409c8dce871350549e24287a8fe3df2135c60d23a100a6007828704d602b41c4920b01060b943228087005215fc082839b8c8a3cbc172804500c20ff21c5c0450c8a11021c4c0ad0046003c143826b071248a46da43898712361c31e8db4871344ec43240ad8046003c143826b015a2ebc6a140ad90d21ea4011800f050e09ac0568d4284d73dac011839b04d606ac1c4852b01560b9402e855f23161f0442786730c960f2c28f43898abe0e2c8e3426b84d60df6295838884d70174135837c87373dac800841f00450b5e0ab8002850f)) (q (ReplayFast.packedGroup 6 0x1ac1aa85110146003c5a580730abe361c65c80e51f8e37049e288651096147419b8907155e1a641c4414180d6028c288800f00e640446a140a384d205048e1814128a2028c035822d850a35820acc05d02b105060518511004601acaa190111ac1046e1d8845a8147046c0a0806b0236017401c855f0a22028c181830b045a404402e801509ae088c3078d53037a10a4244875718f5028e08d80a300d61444011803916a50a4e3ab81b5169d050629793c501320ae40a042658b8a52aa116c2a30045046e08d92250a22470c01180570a5e00e42af8ad2827f0aeca72411b84ca04fc0358293007206bc30a91d90f6208041dc80390abe50849a5857d0686224435c885d10960d541d682cb25263ae40b5864b05625394814929302d608b4a1585c5003e005c08d85ac877315fc070840285630e143328646827f01ac1328293027e352401c8de50abe06bc30a94210d720baca7f804723b21edc75987b110ba0d541d694390b5e142419c85411eed04fe01c855f035e1854a1086b923b21ed43e68355075a14443448d4919920bac02381890ce643bc1ed83e7056a0ac409f92592a42042c0ab904700290a4e288829300450bb627190bc85270a4c1aa83ad20220bb46bd837da6963f1a176c0e5007213ac19b92230c1e02643d887b322ca219c985868f0c362ac2149d0111a910996035826523860d541d9426580d61444011826506060c2c6ef80ab002a0cdc072923684cb40446b8852f1949028e01c913d014508b628f804f077107b637592ce831f0ed40d9800282571b241aa8b4b05d6011ca7f868480d70b3c035407d82f6361a035c07d00d604aa068d24927dd01ae03e806b1c9201f4116807d1c5607b403e80d10a22008c01c80730abe13ac0d791d90f6e3acc3d8885d0c2a50843d98cfb008e026467c857f27fe54d48b294391baa37c434685af22d6181c3018509039a17142a0818f22da177a121c34922dd07b603e82431ac6157c03981ed1b51090e039807d1b5238a401c806b1c82090c72080731b52144401181af0abe1854a1091d90f6e3acc3d8885d0f6602646798cef19ea33e4275953522ae2d3c10b916527fe16bc38686790d1e1a346e886070c0607642e285c70bbe1e8c371817102d222fc4168ff1168a108c61390b71825090e0398da901a302642af84eb244a183c0b6905c80fb01f41218b9301a201ac72e4139a242008a068c07d04862e4c0684127887e12c2068c07d048601ac17681270abe4404183851100464f3c30a81af1a5e34cc02387b71d661fc43d88e8d1f0201cc0688437224237940308293035e00e404c9439276e2d3c08885af0b761cec797875d0c5a235c74282591065049e02391010f623a341838039013201cc2af84eb011234d477f816d1bca017405e91ab0c360c8c0e68189024e380c0be832105fa0bec219826502710bb63188d7a848701f403582431c621aec143c55f15dd090e03e806b1c6e1aec2af8511048609bea9e8022848709bc10d8d610d76090a137c3e51b9d01f603e80731b6901f6143807d0a22003c035807304de1aec9df821b1a850a1e03e8511001e01ac0398287052e04746e0428780e60a1c6c482ed1a6d0a1e039805d04de16342978d4284df01cc6e0407d80e6368c0358da70d761444007811d1afe086c69d852f00ae22d4432886910961ea496685c5006222e403e411d8d764cf474e406b823a09bc035828706fa377a1dcc85b07723fb21bec6c50abe01cc1be85110046184c03092250f622174a15437d8afa3bfc7b4802d11ca02841bdc7b10f6e2174759860f064d0ce636294590eca1dc4301916f0b910c9e0b6861b06710a1e1938d63050e37421abc5c523750ce682d909d0b8a16bc30185f10eca1d5c7dd43279c5e18c46b8429385760da499f809280d709bc08e851100d608b46ea922504361ec4011855f2a7a1ae430a885d064d08b62af81ed1acd01ae08e826f00d6157c2888293060e4404a918023279e1ae40d787b71d661fc43d8885d1d160264a1c81ef276e144401186150abe08b4193c061285508b639d870d0a22008c30a80730afe0414068915d028610dc1168dc28527011c0448dcf19d6086c03083510046185491293110f6e1ae444b8eb328b24f44a1c85af079a3cba035c11d04de0264039857f0a22183c03580230212470c0d78d61007244041838b4f0f621edc75a8e8b276e1fc439d870d0a22008c307807301a245740a18437078208b6833875d11ae230c5a28429159501ae04480990c1e0a4c3189101060e1ec43d993b710ce19dc98586b91a92327c30d88970a0a363c2d78757213a3d1420a816723aa0904116915b00d50a4e30782931ac214bc02b833927890a4e2af931084df1444007811d00e609bc6c18da3195a36a46579345052634fa137c511001e01cc1378d8100e6086c69e82878a5e157c9e2886510964222137c511001e01cc14b828704dd0a5e10d8d86850f01cc1498d42824f4a24087841b27590476093811d00ba144414b94890c1e05b402e855f1d1a212c42e80bd06460a1a14bd12700450a1e362905b0b8a0a1a095c0731b59049e08e8511001e183c0398db50a2236940b6861b20b642742d285d10b8242941ee8151078e364c0be84af06424c7c00a41238c1e017404d855f09d6161c1c4886710ca21a443e87f91d1a) (q (ReplayFast.packedGroup 6 0x123e6df8599299e09846bb8de30b3248943d88e8d06a2417c7324427805e191491287b10f6a212c3d4875b0cd60aec325848e84c33fdc2a382610a8219147988ca308de17042df865d0eb60b8c24544038a52202c1e841eb83d6109c201413b8b7e05ac26d8f4d02750f462bd92bf1946174c2ea862907a2091222cc55b08b1127e9d78541008e3d0c286449b835e184475a42279cfa19042ad8ff7009603640e18ec90792089a101c04b1016080a24bc033035605748ab888310fe1ffc3e6873e8917186c5f086ff09160ec224ac65f251a0f5c177448f8ace015c28f8aa700f505be1ee816f09d9123630d909d02ae059c06f862d0cea47a475d44798b8a174428f83dd07da192c177867285b31ed43d48af283bb156c0239085250e035c0308fbf24960b648b785d903ba11e21e3c16d078d115e22b865d01490f1e82d861b0242011c1e682d900ce1cbc2e780a509a2430423c90851da215041e3448b89a211e2117d1f9045e024a23ec5cf014911e63b7879288ef31bc90b8735233a31b41fa8edb186111d626a84cb07810ff632c928d0cd60aec31683fc88c7136c23144738a620a92238d10f1f0d11be0b385cf20b511a67fb865f251a0bbc1eb8350844f15ec0368529101648147348ca319da0d1479a82270cca362a232c659173a4a32231cf4d2181117e02282e50799116e008904687cb019c2e985d90a4e199472643d380862332101c55b0af64a1c73e806d0a4a195c95f82030baa19041e8c3d30ba61e2c3a683e507a111667d68f03275d0f1e5f08cd71e96173432e86571e9a1e5426584d5078d0d4641f90870cb215e400b872f0b9a19ac1a88e2d2051115e2e68ca30cae14a47a6945d0996174c3c6850d0ede40a222ad0912139114e322883c87cf00ec9704025a94a00941f34451820a2b8a220c62d0b450a1e01c8286887f15c47468431a7fa2e0a211c7b10843026474687f70d1e3dea20fcb13024a2e4220ac5e328f23c5a205c5cd0a41100e0de818c87cf1bd41f343898e560e22101c72f04050ff62988ba487d7559c7d842f9a9b60be21f3c6ef0d2d0f96395874f0dfe16a42d385de82a7054c2e843dba682180a1e6c06719190f2e2bc80670716197c9e843c780ce0f161c583b0878315e432f83b997c20ec689491a907e50e9e2d29090871b0e345bc8b3306ba2d721c6c38d06c20d7c596438d96560da45aa438b8e5e50ea1c4c7171db90e0ea7e91da869f01442b792670f7a02f21a3c051217d09d653b8a8104ea29ca1a0cec51e6606ec08342e1836e220216dc06d240a436408442d18a62493495942cb907e01bc16542cf8b8a421a165ce6b25190ae60d28e74856f2b2493442b18eae363a14dc2bb00f50a6602882a283f307e40674297821600aa147c4b526c10a1e1838396850b513c8ec4281883620ba118c615039e228a08ec3b503660472112c30b0029067e30787cb261504e61a084cd073104a60b6922e823b366409a40f783ae435205dc5b50b7a21c2052d00527a1028e2968280810f184405d40298f761fe41c1401da206426a007c00f003a0f3c014407d8f66488a039c4d704be0cdc9ed833b05a2548416d854d216900760149543059e35c4007801d205e021a00ec029010e09a400782dd06aa01f4344808900ea01cc28880a301ee3464055803701421ec47468e9506460c3400e90310729021e01481b50abe003c014811d0c8a3cbc172808701120114039857f04be3d2414d829907161c7c1e28303009e018403283d90ce2029432587b10252212c829411d823a38fc03e86bb050e00a208ec07d005206d4014857f17be364435d844a81ef0b7405585eb036603dca4b801480fb0474014807d033e003c16e855f0a2252dc0118ba12a79047608e807d80fa00a41e7800e811b4bbc00a407d811200a400780730a220b3c71f8d191cba01f46ef81b5011a4ae405287b11d1a09cc09c408d8d060b9402282e11fc24c4c212901b068e4f4203ecd1905ca0224022808d069e018401193d1012618541478157231d00a603e82010a2200a2091c7730d6d0476905800e80fb01f4007920b023901f6142807d044a047400784f9009a19fc32291490a1616fc2e081230a5e01cc67c8cab0dfe08c42a385410d721db478241238a5e0474344812284e70114172816d04e6024a112c225050b01f4039838d1b6908c62a3854100ba003c98391ef10ca0c8c4258fb7248e3b641d34225801e191408e80730fd2350a03ec0731b0e0894297811d0a22008c00780730afe08c403e8db48463022433f804d0c8a45242858cb90b5e05ac2a288cf032606840db8d93002a10b4a214225844a01cc6c34225823a1444011800f00e615fc11282971a8508960bd8cad195e023469f411d80e637042888023023a08940398d8700e6144401190110562350a112c00f05be0cea08ec511004608940398dad023a361a112c0730afe05ec0078dad1b6a08947d58d42844b1aec2978ccf0c96003c3228073197202248a485af0b7e170487f88cf0dfe06dc5da8014833f09a472e41418c364742051c2690765003e039800f01463692035c10f033e04d2007c285028201ac28880a3001e14bc9e2809b0066015c297820106aa157c275886510d23a344258231056e1ea474a91ab0a3a4b4403f84e30c36089462442b18a5e107a142c1410a5e) (ReplayFast.packedGroup 6 0x7741de8de08277025400280550052342c0c98a63001e37fc087821b250e0e846f040958052001402a80a9008e16642b0800f1b76348c719860f286e44045f787b10f6e1aec42e8eb31cc604ec01181af093607bc2d787570a123cbc2a085470672516489886ad0f1a128c332916f069a041404a413b90ba183c2b08326815345242d7800f0a0a36ea014c055000a095c7b580290046003c6b98e331c720b0c6ff8e7d250e18b42d7849706060de40df8f3280533dac2cc800f1a4635cc719860f00523a5c7318e7d250e186c320863b027602a2014c2c30096156c43380290875095e02a80050ac2003c6dd860f26221aec73183cf001e35cc3078dbb005e158471991010f6e1fc43da87a90586166428285af091a0424011829902ba05346f0807b039a15f48f24055800a015416c845901d63dac2ad95450096183c82b93af0b5e158412b86bb07ca0a7216cc055250e16bc2ad8599000a158423482d907921aec14e820307cb06ac4358de4879300142cc80550ab64a1c23482d90b5e080c0838ec90326067a16cd2870b7e39f431d86411ed60b6435d8e371a6a183c30d8463015300541e48379076a06dc55e8bfb01522d9a16cc5af0c1e067c985819310ce3b2443e83910eae186c12cd0c109b60904772841f1861090e02882c306f22c6202ac599000a158402a804720ae0b6430782431972370435d8e9704b2219495f8ca310ba19740a8834900ce11f2121c00505b2183c02a9057299e011c2cc856105ea1aec14e8e371a6a06bc88083071d6a1ec42d7885d275e3cbc2a08f431e96041432e866502a2090c72742d980aa16641e342618f2642ec259824c80ab00142cc856105b20154084826107ca219474b847687cb3a3442e935d084d098602a8109000a0b642cc82610ac20e0c1f28579210e20fc32c8be10b8a013c197903f0d5a0c8c3b286031112223c3d987c7253237348ed8d4887cb1aec2b0829d1bca35ec14cc02f05310e0e35d856105ce4d7414e83831af5098608480050ac2162c5f788670f6621f413090930029098621b84531c16476c6b040558b32001402a86bb08ee0f9400a800500aa1aec16c859904c2040c00a830903723ad42d791490642186c554426186120b9c6bd81b904c23ad471b85af09190f9600280550d760b642cc83e50206113423bc3511b81113626d861b21822b343ab83671b1d0f962948ca3257e195c2e6846280ab001416c85990ac2162c433886d10ca1ecc408885d089a0f9400a8561212605446a1832304c212bc02a8da4889b001416c844d07cb040c1f244539232245c06884f9009a1914574850d0c6e16bc439839111b21cec80a444da57e17142b0858b10ca21743018765089911461848f64884f36846a191931b0d0f9630d8ae285b3183c0024257a75e3eb4288807509f20f9412b428f851e4a1a16bc65d09a10a3e2d781ab033d0966082909f020a011c30784a508a1059624f8f030baa05947d6425798aa384c23b41658a82148a0acced10f29054695f935b1e51050e0db819e80bf1e541198792800b017c002814302a2397c71285991a5606ac0ee81591bc5054671295451bc6075c2b7855b275e16bc7d6804b0c2206ac82b83e51cca48643df87c310fa1fc444585f5043a181c3ab828e8287017c0028f6b1aee38940a18e5f1aee015c71a80330586012c2ad815d00f61e9c3f1802922ba524c00a41438ab616646958e7d250e17041e8815d035646346f1400580be012c2cc8d2b000a03ac22c8164800b017c6bb81430606054412b8e5f0ace35dc72f80571c6a0b0c025855b0b3234ac84286f50de639f494384630c5a16bc72881b7076a00a4002884d0ffa11e43e782d720b5095e6bb8e350096156c73e92870c761c6c16185991a560d442df84031cca118c6f1905f1ca200a43df415180be35dc18a81439d8a3ccc06c81930376378c8588e0080bf109c0a882d908a6397c6df8e251c6a00e41838099035e184424d91d9215a16bc3d887b50f6e3cbc9db87f10c5a1cec12b82bb057a0b043868611035e34a469294511bc601847a781570286017c110881b0972453a12bc039035e1844856809923b21ec49db873b0f6e1fc43dc87ff0f6a0c1c24d870d1a523494742800504ae09642d9814300be456216cc4531b7e389471a8d770586397c02b803905b24762229cdbf1c4a38d401c8307035e184424d91d9215a16bc3d8875710ba114c0238067275e3cbc2a08f4b0a46171482b86651cca39342b685d7204e180a247c0670b9e02942eb945c88a738946df803923b21edc3f887b11d1a18446bb81092326378c73481cd029905462138dbf1c6a123c25580471cbe36fc01c83070b3234ac10d816d0c3617840908de30b4a16bc880805d044617440b787b90f6a38041f4815124b21ffc3e6817d0576114a255ce5f0ace38d418385991aee015c1618f650f621ed442587a904f6055c246905b0b7e11e2247c599078e36fc71a83071aee3d943d88e8d091e378c2b78f7b20be0c8c8208e64891f36fc71a83071aee3d943da87cd0f721ffc16180390b3234ac95f8ca30b9a123432b84630b5e114e08e8e50884f36fc2138e25091e397c2298d7728a20e6c6f1448fa99e123a252c5d9240212862a093ae891f38946df8d7708a7476c3db8eb3229a50e2213c48f1cbe36fc21384531aed))))) (q (q (q (ReplayFast.packedGroup 6 0x92c86c81511be23adc444424ba57e173c651861b19f60ad4268805e83c7359c7238dad001e391430d8b4b1baa040c571890f06a23924211922483bb003c1e38e4483a3391c3078dad270e38fa0d3c1d122ba3f140a6419b8c76118a02ac0eb08b201520bfc1d7239d059602392bf0b9e328c294806108ad056684f806702c904ee396852682370d34a4d885a819314a468640bf8c2605fa046c04f086902061728e4c805b079c2684005800a02040168d71011a377c05f8e1d023638bc09d80491cb6003c72b806d0c1e158468c859905ce112495f8e970b8a173c43388650f7621740a89265069237ec12f8315053e3e340158f930192042c1d790ec8277387472d8d71001e395c3078561021236d40d7802f0706508208dce1d1cb635c4307811b0586396c0078e570ac20b9c22492bf0d763a5c2e2886d10ca204442e936324ca00547c68dfa8237396c0078e570c1e15840848db507062fba05fce5b001e395c3078d190b32328c173846f0cba112426886bb1d2e096c3b280c0811b396c0168d71001e395c30780bf1cba023470e82cf2889023672d860f005a35c405f8e5d001e395c2cc861b04ca023205fd05f239a3a5a046cd71001e395c04686bb1cba15e432c865f251a19ac20582ef21223d02046c00f1cae183c2b0858b10ca3a3442e905f05223972016ce5b0b32023405f8e1d1bbe396c0078e5700ce183c2b08d190b32328c95f83d320ae19746da8449035e1aeca10824b17de00b43ab83f9091e3af205fce5b001e395c2cc811a811b003c72b860f011a38740bf80a3a0ae3972046c00f0236395a040c17b011a020405180bf1a921f4c6e640bf801e183c09d81d7239e35cc05f817f1af504ee6ae802315ae0ff471340bf907e469484340a3811a003c040860f02f600140518dcd1bc2415c20795471d2d028e040808d0c1e1584051813b20ae0564a3380be82ff069c74b4159853a05642c582bb10ce19d44218440817f075c30785610f7e1fbc43393ff017e4c549858361002a08747c6819b1c0505660c1829d1c4e162c1948f628277008ca3381d7001e183c2b0886726161efc3f780bf262a0d8400a821d1f1a066c6ff40a38c1e028c82b81591d2e04ec4334159a70e370209dc60f10fa4e1c8b88da08147003c307813a81030234307856102f60014051817f02b2020412b860f0b320774132847303c61aec6bd4257801e05541528d7282b305ec307856102b202066a48c7f0a624acc316886710d2210c3d494b1010105660bd81590b32183c30d846f04b2327c12b8ae30d7635ec94686590cbe47a433584d107d647545e48253295e427212cc53115ae0ff415b8e3684af078c35d8d7b0af24a3432c865f055619ac205845483c7186c30785610b16219c43e85b928a60e4462d81930eae09620eec61b15c61aec1328ad10a6235ea0bfcfe50c1e186c5688531270e350a0acc00f02aa378471982b71ae5028e0a9808d0c1e028c22f800f02774e1c6dd40a3811a166400280a3023705b430d905b08de04845fa85cd02fd028e007860f0ac236ec719910117de1aec1bd8e62811b05ec6f1856f011a38940eb813b0146046c49b80be827705ec6f1808d1c4a075c308856f013613a471a8041027635dc873919305864c04a2287bf0f8605542e2881d1116421c3038e650d1a0ca45598a9f225e2a4209dc17b1bc6389409d8e5f1bc6389482b8e65126e486209dc1d7126e46aa051ce250c224e1c6df408d82f6378c2b7809b09d2001404680a3291635dc028811b017a1efc40e867702b205ec69585991f363f8c254846f02760a7c12b41599aee05540ee411ba55a0ca473240a39c6a054c6bb817b1bc6028c08d8ccb1c01046e30d8d7700a238d416181bb1f1a0de408d8e6520be0ca43e287c110221ea41b5827b096a055c130411ba51a197c0ac8e1705dd028e6bb80a31cbd0236002811b1b7e00ec0bd8de30ade026c27481e31aee01441118e0104e60b64732905f0f7e1ecc40e929b0cee0c2404642d98b320992139c1552195078e695859903c609ca08dcdbf02f6378c2b784e91c6a44043d88e8d170619dc16c811b1aed0b668678f7b20be397c191903f1cc9046e71a8d2b0b32001416c811b1cbe078e0b6846f0c36048482d85a502ff3dbc04a909102fd046e274817b1bc636fc88087b1170619dca8b8e011d1a1ee441883071a5234948d58e951d3a073424e81e306460c941b08e650d7a022c7bc88ab1ca2106c3fa81b902350b6603a817b1bc636fc71a91010f623a343dc8811060e08046948d2505b2397c82b8e6527a60ca493c8eaf057a0b041b881e503c64dc41ea883910ae12fc21b83210a6e301216cc07509d205ec6f18dbf1c6a44043d88b830cee545c7008e8d060e08048d58e95039a078c191808b02da186c1908b03082a3034380928e8523183c2b08683207e19642bc83230d5a4a643b2804f07b509b67a38f871f1a509a040c61b0101099632c85790cfe11bc946840b0cbe19ac17186430915095e9b2867282774a34171813a83bb014401a856f017a0d3ca2387be82b3186c341903f0cb24a3432f866b055609b45e481592139054eaa0829082773e7c1a583c0812b1e54253878a80ab010c30d816d02421784a6085a502a500a6132851e800b00a402a8005012a04ec94385af0046003c69185990ac2) (ReplayFast.packedGroup 6 0x504420d8f8505f90ac60788680848f158c57742239696088c1238023001e37846918dbb00a2156c0258f6b250e421471985af02ba06ac5a38dff175200541da80030f920c440c484331d1a140c17e4247801e418c6dd42238afe027c11182010202003c0f18de0844708e4011416782ce091c1588223057a3d7c6e042bd9c4e4afc2e291db0f66219c3d8885d035e18540178561169e43a4985860303b22cfc90142b183be091e064816704460b9c12342a78c1e15843d8885d02a1091e0118443001e348c2be8b4b048e15840078dbb005e476c0d787b10f6e508442e8eb30d7217cc35f88ab10f23ddc3b286030e52181a111c223054d06960d2861b03922dea153d03b03bd0a4e2b0860f0c09088e5a5837c82cf032415382bd0582059c11141eb8ebe07aa126cfdb04990916a0b86d309c6096c3a28ed10ec642743208157053653920f5c1eb1d62151416542239b820f3c01780511c6e0914181830b002a135c1118e03037a10a41498488848b183c158941683bf003c7314167857a2d2c30d86cd09c652d412d87710eda077c31d824502ce4754735945683bf1b34271825b0eda1dc430d94b529e619ac0b3865503bd0b2e00c9084830f1dc43b681868497068412542c181920af415382c104723622160c239001e2d2c15c8d84857b2d2c15e8afb1c4e0ae401142bd9bca003c6f08b4b057315e45f086c90cb20cbc77e82ca854f418c15342b7a192458c89142a796960adc01182a702ba0d1c6f042b7856e2bec1308e26856f09846f240c99ae203245a582b71ebe0ae415e8dfb0582069400a42c1857237ec8588dde857b03c426b931d063a14fc0e0801723d615040558399073a137400784c9055a0f1472b42b981e206ec0558d19062247ac05784dd0a8a151c00d81e705f64d0c81e41f98af601b42e781f8856f03247af8e1d15f6377a148c0030f9a21fc8ab42618af22f8493140c9819236d210dc78d06ae4afa064cd710192098410d8563056a0a4470e42b5805e0054152c1b916a1086e13085630192086c71782032076005470e91bd0c2a1ec442e833702a109865a5800f1cba395c68c9262819335c410d80c9054a158c1488e1d09ae38bc18792251bbe01440558689005e1ec43da8e8d0f523224191861b21820e543ab82bb04f6055c1308193169d0a960078e57241e3972064c00f056a395c0178615054a158c0d794210d72476c3d8885d001e03245a592bf0b8a328c26c85cd0cae3fe215ac00f1c3a40ec72b42a596960a948ed87b110ba0ad45a582a5001e483c66c81131bed0ad60078e5929ce07342b092bf0b8a43a2152c2a51c3e0b9c01142a5801e03247e3800f01ca2292148c2991bbd086e6da821b1ae215fc14882010202078c6ef42919ae206d482187b11d1a0b7c70e8ddf01563224271933a843702e410d83b3001e395c30a874284370b7c19d8e1c83c718540ae8fd5096a48943d988670f6a1ea43d88e8d006e01442b28c8900f608a4191909482db06c430881d719424862090c6830115024e049821b0241024e0498121008e05b402a40938126391c0cdc00f1c89024e090804700aa024c0b6c3cd01d7199c3348f4b0a823eb2049c055024203ac0498dbf02a7003c6dd40eb81d639f4334906c812704840a9825902da186c9a9800f008e398c71980931bc1054e12c922503c63992090c19b02a604846d691670242391a139c5631bad09961848014825f0ed40d9812e8243054c0cd817b0242066e0558054824309cc0cd80550d720a440b6812120b60e9c13242919b0e16e40b6861b0242416c20a85a51ede1c7c3078a71033e364c0c9829108522c1a148c32125062fec0928b0084e7015435c819b036a16e40cf41e59f0600520cdc1531cb636fc241805504b204842d7816d0d7201d40cd851100ce3af46928d291bc638d47329101060e4f4c3d8926f05820af474685371d5e49e4429805903ca206a0cdc2590335099630d816d0bc20b9475e81210b4a400c899419b8906186c9a98de31cbe38d40cd8e6484b31b1402a4257861200dc0d98ebe8497078484d922d0625080e0078e5681270ca435d91011d821ec415d8e8d0126013c75741e38f623a346f18e9d1cbd0776307852b1101066e183813c825302546404055800a059472380551c22003c722812904064a1c6ea85af02ff184c0d5951d0be6067c006887b059a4ec42bc8e488253391c2258e3f02fe359c0078e4509d206ac2dc819f059a415c72440559c8e2d2c02a8d670252003c0cd8e4483a341f4a5e419b8096156c307861b1cfa4a1c38d85af0b7e100c6ea819b002a06dc2f981d110f606ec15c8df0833733ec0cd41d180a2183c0cf85f312b221ec21f83511c9104a66b38e470c1e15841688e3e80ab01547238e3f0252550472241298c1e14ac094828d1be104a607581bb02520b8400a417f9c8e184c225817f1c7d05960028e471b5a0744708800f1c8a184c2b081651ace04248ed82990f6251d46ea4165800a391c6d681d11c22184c5a581dd1c7e05948a38df082cb36b4708800f1c8a019c0d786130ac233ec79b80370a0a1ec485685af10ba1d5c9d785410a8a0a142918dd50b8a340c0a88603018a1d940b28f4b056a072c0c684a922de0cc472741dda70e36b20e8c00503a2391c3078dad0ac22d2c0078e4503ba359c0f1806d0af6)) (q (ReplayFast.packedGroup 6 0x135c7af865d038613241cc86670725070e0ff91d50491066609d81138026459c6a140b5801e351a057c1a50276066405a80af034a04ec0098f5f1aba15846bd84e902ce16e408940b5815e069409d8013016a066690780c8816b02d46ae8d7b1a86158c274803b02ce065205ac0b5066e003c6a1923d054e35ca05ac3371a7235540dc8d3900460a9c90e40af802a070c0d2813b0026073c188860f037603c405780b50032005c2a08545036e0774a29818b1ae621ec0e6852310ba06620e7cd530c1e3d7c5388d488387069409d8013002a350c01d82a4834b04ec6b341918af220fc8438659009e06420cdd4ad1b8504ee57c8012824715e441f9087065e1964322867f229201bc2e985d502d619c414f9175024501ce0728073115d042e369825a819b1cbc09d40138026359c009819b019a004c71f40cd802603342948b4b1946042c2ad8e7d02cb4a1c320866307a1042e2bf8b4b0216383c95f85cd1946197432b857b00da14a408492051cd233b40fc941b034a064c6328165085213547a686670912121c17983bb08221bfc86b87550efa2b4453580791535042e95f85cd1946197432b82270216070c0e7825d0349073e2948b4b03d2073c00a861b02fa3d3464b91d4834b042c0d241cf821606dc0d2c1a52615070e2bd806d0afe0b6c9028f29261a08ac2f185af04ba067a0d2c8670f66410c6d641378aca183c985813710c905fe2bf8114819b004c6ea8013034a033494385af02fe38420d2c013019a4a1c2d7857f058a00540db819f022b1ae402a40cd834a0454066860f0386042c98841c39b02332c6c64115822a06962bf86c502c906462e281379d1a217405e8603064651da08ac0cd0c1e36b4017810b0b1650844338865032606e43d98e8d002a3d94181932f064643846ea410b8afe1ae40b240cd8aca09ca009c0cd00260322080ce8d021503260078d728027033406480131ebe03240668013066e07ac6a140139696004c15c8d7a802704042bf8013056210746ae8d491aa651549ff40138202352408a9063026e35746a98df327fe073c16687e3002605e209bc60f0ac6162c433887d1be6183c66641159a920a2494385af002a35740db91868227183c2c5886710fa050c6aa81ab27cd042e0eb810b226d04065a58d430202352491287b327fe3572080c101022640bc08a8d4882271a2408941159aa63584a8b80391e4104062bf8115020231940e588f51a8604dc6ae8167859a352209bc5632a7a357208acd43036a00dc5a84007800e0b34985410b8a7649ea066c0c902ce04547af80c902ce04540668b4b026e069408581910c1e00bc95f85cf29ce55cc0e1410b8c1e2d2c08594e703c603140f5c2a72449078e017857b00da14a481584d30387158c1df8563036a48940ded0ad0f621d5c42e821a8217069495f85cd0b9e171465185290ac6183c6d081ab02ba441c0e686571cd25544794833f06fe0ddca7990290c8210b4a52810b0ebe121410d83af11121eec87641a5a57e171430780e51cd20734036944110a2158c34481a5005e06d4a1086b905d906963f58d928333171414941378a5240ec95f85cf0b9a3194a73813703f203140c882a7208506466c98e391b4104de0e581f303220cdc09b41919cd6539209bc641205241f47e4843318ed04562bf8137022a0644158841d1b9a185494385af1b8600c40ae82b6832304dc08a902f0096156c8bd819320c64a1c2d78dcd002a373c0ae83b50521045609b8b4b0afe418c0c8831d083a4a1c2d78f33032601448c081151e65064683192870b5e156c028804b062245ec0c981c723024a1c2d7804b0ab63384842818908660bf4191860f253245fc2f941378afe066409b81a5032204046e2902f1b9e373400a81cb03790646028857f019a04dc0cc81a5005e04042b18c652086447c3d887b70f663acc43380150ac63a347bd802f0a22078c66f8cdb032106960d28d86837b0574a9c41a5802a368430a81b11fd1066609b81991b0e014400a902f1b4a00cc0db9417048a1d5c1d187a6833304dc15a4191a6161a54347885d037202642b1860f169e180c8b285f30e1a1d642d0872909de21da09bc57f026e04040c88d8700a236847418da10c2a014435c84d9061e0e6419192990f861fc40eb814c832315fc09b8101019a00bc2b18b4b032233246e6861523b606bc3db94211d661ae426c830f07320e7419a833305d239ac89483b10b9e150429391570cca4aaa0c8c563244a1ec47468f7b06460c3ca6e41138da6044a09bcb4b0ac604dc5778d8700a24c2c18788651d1a3f0405e8d93064606f499741378d121ae411c8d87282e044c3ab824b1b25044e26b861b282e0bb4a5a81ea819b2d2c111811303323d7c2bf80a7038614bc61c80151972183c19b80cd034a364a066c1e9019a034c00f80170a82152c09b8190838715fc05381c309ae14bc61c84eb0ac632e43078337061e52e479f83991b261ae4334809d0b0a191c33b82f88333044c7af8dba822708e401184430226476c3da87cd001e00548178e33059e06646ff42cf802a40bc719830b1a46476c3db87f10f6a1f343d487b90ffe06bc04f81cb02ba0ed40a6904700ee0734085827b03160aec83e94e48227003c16781131bfd0b3e6918337061e54bc7bf92fe85970334069801f28650b0618d8b38857b) (q (ReplayFast.packedGroup 6 0x45bc1998c8a81d7040443240db81da0c6c1e140c988823d1a060c6e50de21924a0c40af957e198c561408f809e5272041c613050d00062bf808304b20002041c0010106005400980e10192003c6f080672026332405740838002482c00980010192038404780831b9a003c6f080672026171430a81af19921bf40238dcf25521ec43db87b310ba3acc43380c10ac207bc98586030eae1ae43b284cf0f1902be37e8047015e0302064c0130192000490580130002023c0078e330aca020c0118039035e110ca1091bf06aa1a2427c80750a6a215c45886be8193415c00040c18b9e0b541e540af861e10947ef40a185d61b24838809729fe01940319482811f004c37e800122f20ae40a94083800204ac0094001801e00040418e628003003c04180130002038405780a10ac615fc0498023011e36ec9e781e51c89023e000801301c215fc0498083015e110c06b855b00c2011c7d68091011e4a1c2ec866915c5028600780830026000407080a1015e158c00980e10afe004c049826e815f1aec72240a1810600040098dbb01ae07d2000c001002615fc0418023000f404404940018106003c731800f000e185404180131c8a378435d8e970652219c43688650f661eec4088e8d24f23abc0278001001247646dd81ab25f216bc098815704123d3c15d8372800f001c04181de800f020c057800f1bc236ec08081af0f62219400380a0815f45e400940a989a6541a041c0830afe02a406480830afe02ba05ac1571165020e04180db0ac20324307801305d64c4435c8013299e382c01c80671e9e06d45a787570ce605c40b480eb0cba0254a92408381b606bc30a80130ac2019c03a94cf05d63d3c0ab8083045a00e48ec8195169e1edc35c87570fe23acc1109157096a16bc9d7854125761e52041c01300ce0bac7a780db035e1854070856101820324a9e80eb010607dc0e28b2925ca2c7a041c0c90026019c1758f4f01061ae4339865d019a05a40b883f3016a0564023907d03120cd421782fd18ee54cc73840eb8026175c2ec84a119ad036e00980c11b82004c06080c91b42004c060801301c2019c6c3810110ca4c2c166800d05d610f47a740c98026019c2bf8405012502be06480af020903260ac8012818303b422c40b580ce41e2057c05500264a1c73e806701d6198c7a785d5297d02a602a801319464afc03386670cc64fb201dc07914c1004e05780c90076004c00780af1cae02a494385af0276067c0c981b7067a3cca054c03b001e02bc72b80a90076004c00780af1b7650dc06d40af807602bc6b880c11a9215940098c9f011202d46bd813b0c1e4c2c432832f032102d605a80af0182352401d80131ae20d542bf86bb06522fcc6a98341062e005494385af028503463078286818302bc01d8d71016a004c1138d5d02760a3a05ac0af0ac200ec009813b15de350a057c0af0226012c2ad8509016a00ec009813b0b5e0d542bf80d11d8a3ccc08381c10181034609d83170183050c00a40b58a5202bc04481130ab639f40b28ca2815f00ec00983550afe02d405c856500a2040c06880af018204ec99e905f202e4a642138fc11b82073419181211b250306057807d027600bc2b28089032a183c1cb8bef0b165084181818310ca064c0d18e8d19120c8c9978e0319a6048c6f640af80a202bc09d80c11b8215e432c8683210e171409b40c180a2030206dc0db1ec9030699e8eae80fb00bc0288eaf00fa1efa05ac03b002602d41738d87005e04ec2b081e2816b00ec00980b51bca361c2b186bb005e078a05ac0b502a200ec0098dc10d76158c95f8ca30cae14a404483550afe183c98580c110ca1d9442e935d0212136c2e6861b26e9054601d801302760bd2089c03b01a2004a06dc7b310ce04ec98540d186aa15fc0558004816b00ec00980150ac204ec05a8d87005e06e205ac03b002604ec2b0801501120d542bf852919461974985860f10ce219443e885d26ba05440848349036e186c8ea904b0bc502be09d856104ca2e547b2403b815e159457c80b51aba00ec09d9547045100ee57c81a5001e35cc01d8d7b193e326c93140b58c1e02bc0cc813b15f24c2c432809b09d2034433b800f1ae600ec6bd8565032102be57c857f015e0d540bd803b04b2352a057caf9034a02bc5a58113039e02d418e80da839f044c0d28af90076101a089caf90225059e1aa825882770d542bf86b9000900ee09d857f06aa05ec0e78d4906521aec01d860f1d2e2fcc4338d5310fa3e3418f8014827704ec057803b039e059c7c68d5282cf073c6a48c99193a066410c8d5c827707ac01dc13b03ba15fc0b383550d7605ec01d8d371a72075c6439278807700ec0b386bb027607742b181951ab9059e007813b02ce35ca09dc1dd027614c42b192b110ce1ecc2bf835502f62b5c0fc91951af907e629891dd0409077657c8d4303321aec12341b9837207720f5cf5f0349078e0da81dd8c1e50820e7c53102761aec01a856304e1070e0e194991039070e39287270d49059e09d8d431696004c09d81a50332070c6ae8561007613a40ca816704c235ea0e1c13b03323574009803b09d2183c91e87b1257e17140e182e7027635ea0e1c0990ac6065442e91728333066409d80c8833302bc0d28b4b03323e3498e8017063a07048f585410a4614941c580f10a7e) (ReplayFast.packedGroup 6 0xf8c57d82611c45030602286c70aea00b465c8cb515f6368405480c11b7501160168075008a059412c8599219609840aa4045805a034412c8599032201149318122808b14b483d80451082028c746884b0272338c91a817f0bfa0b82068c599006a01d40908d9502aa059c1308112819b1b2c30c865f23aa0f0427082c90f2903062968b89295102a630c8fd10a8e1b1c2ba86590cbe102c77e91d50cd6019684885e280c702e45cf404583c250fa016c0451ae201140168d7300ba15ac01f813b00c6350c2dc81b5244a3c1c928911f0f6218b42fe86c71096413a031c045005a35cc02e813b0b7254746ae80f31f4500a62178028808b00b403280450aea02ac72b923f0ad6017470e8df51b6a00dc151404584b2034403180a928a20112054d0110199018e15080bf01da010c36482eb00c63a7c05480da80cb05c4032802d04960924060923f1c2208143d887b71f023acc66f8cdb09d21a240da85b91e0e04445c185f90e76188c38590c48497234c0324249a47e388a0b8c06504b216e48089097024101960168065173236ec2dc805d247e54746d040c18d9e03ec2ba8b170a8e0d5457b82eb012e05c40b49459235d019612c920b02ca03b4021806386aa2d2c36482eb1d3e0304875806500c64072118d01b27a100b682b8d7120ae092401682308493415c09d42318462415c11e8d42848f182c4234231a41e0962016cc9b0af22f8432f8245046206d42dc9225270e35743db860d1d6617e436593571fe61d5c2a28795047600b2122d4071aa508f62ac93568473156430c80f3266108c69d8906a827306ec1aa8b4b01e21b2418e84d702720e748f585410a8a151c0f3926b1cd504ae0958092845b155c7e8408181260202115c5750aae1b1c2ca8659039d08a6375908c844f15bc14c8d74844716bc5fb421b88525292054c3190151086697b8014834b10a4533400f8ae62f8486b800e801b00340d24211810602e420e8b1d011d080e538808e800b1ae400241ffa96a53e208ec30b023901ce1d58072801b03ec00641f984c643ea0f5c5e525b9047601b811c83cb54cc2a9821083c718747ec41df861646f43dc87b50ffe1f34008c18f0c7e0044097c039025d077601980510586438a0e7c5730a4a4ee400b8ffa8373306c5e88369182d06de2b986d51519069636a804305d6544c9fd4001800255f20d1c0012869067e0008c90833700046494199800234a20cac0011cc906460008d2a82ff00047284165800236fa0acc0011a49054e0008d4082a300046cf414f800234b20a1c0010d8504ee0008d76826f000471a41238002397a090c0011c49044e0008e46820f000429b4105800214ca081c0011c7904060008d6e81d7000472d40d180023952066c0011c3502fe0008d10816b00046bc40a380023802047c0011aa102360008db88113000468f40838002356a040c0011ac9019e0008c94808b00046d94023800236aa009c0011bc5003e7e4924e801b15640218e87277a0e1c8264001802615fc0068483008a0d54049800f00ce027c59380811bc2523c009857f001a120c022800f01023784011806700020fe488087b310ce415c7b6840e8103011409d80230afe004c022835501260034033809f164e02040468e828103008c0338013008a022482b8083010102260118067008a003c0418e32804715fc009804506aa024c0068067013e2c9c2418dcd0046523c82b8e0b053a0342040c0810089019e033800d008a16e40d5813b033d020605f8e3680cf004c2bf804506aa024c6d080450afe004c1aa8093004600342418dcd20ae0a7430785b914e2067c6f581b70889011600680450026028c033857f001e39141008081164e523a040c013008a003c72280a30112040a022c013014615fc0068483010209a404780451bc1023e04080670146004c30981d7224e023c45940818146019c009857f001a120c0408d8701da46dc18d8b8d1bc2185429583c3037e066a040c0130146019c007800d0b7208c40d5808101da46dc06d948f037e37fa051c0a300ce234c00640a38146004c2bf800d09063754033800f1c8a184c2b290571c9205fc07540a380ce004c2bf800d0906028c05a8d87008603b411e86151b860a3406640b5801e028c0068013016a010c076823d04622d646ff40b5801a06ac2dc808081470054009857f001a120c00080a307f2361c02180ed016a14ac066cb591bc102d61da800d0b7206c4009840d21f1028e00685b9002a06c430a80130102010c07683a916b2003c0098e33012e0ed455e85d91575020600684e90112054c1308dc1059a067a033c00d22ce019c0098081008603b4808801316b2008a040c067002640446d04067802615fc0498e10801b00042bf80ab001a00161aa8004801b00040408db5002601d42bf83b30172003c72b80670146387430981d7001a38bc05a912a801b00040408db5002601d41d9800f1cae028c70e856500720a1415181950af200341668e5c8147000400990111c7d02060008081002615fc1aa80931c3a003c72b83d31bbe02fc05140818002004c0218e3f01da2d64101404580ce0334022808105ba0c3481a8f930202509a081c0430102019c06682e511aa3d1c7c3826d284e053c8828cd727a215342128fe281d703ac2c540a981520e72080c04501020d5457b825f27b6)))) (q (q (ReplayFast.packedGroup 6 0x16e47839387010218b430687570da23ea43358795012a0abc20983b880c7020c082801f1c4e03ec2b892250f623a347bd8323109600dc0da8051223e0734082806306aa2d2c01486d50d12007c04d861719c2388c05893b7004a079434c81291da2047a031c0fb00ea018a07dc105003e3574086810501f6007c91287b11d1a047474e8e10823b020c00f8e26821b007c7118105820a0432046c85d1d1a15c404640fb805203eca81410d8106234c01494511cb2425c111822680c700a400f809f00c5041ea598fa8805300a400f81208053234c01480ea820b00dc2b891d90f623a3442e808d8c22075c89b9401237100a600f81211e6e1ec4746802904ce0484083811c8053007c0908f370f623a340838113026e0234082813b061600a40bf4107810648640ca41058106065400f81211e6e1ee409b85710f623a340e987b50f9a1ffc0ac8199036a00dc04f808d027600a40bf81cb021a055c0af91b9065a0cac4118859020e04ec27c8123020a427c7278385168500a60c88599010600a2086c45b04fe063a046c01f0119041e02e82a280530c3c02381890052021619a93d880530c3c0fc82eb21d608c48b793d109a6393420c802121de0e04042401f825e007c086817f026200a4083830f03220d545a58571036a489484c87b1039a3a347458f7b0646022c15e80a2825f007c0838163005104360868107005201447578e8f08a104360d98131020e15c400f802900a2080401b811d237a0ed418587b90f621ed44188e8d0f521f347bd832b022606640ac94170eae043208ec113205e04da086c45d023a04340ad812e823b3b3c93e816080f301e408e4131820e007c0148131027a058e91287b11d1a417c089413da82e1d5c2dc80808263007c075411f80a24162083c01f00fb020c0ca40258dce1bcc2198024803f007c03e8619010600a4028803720a234c469a8e03036a48943d887b50f6e3a343d48eb321c20c8c7f386d1020e16bc2fc8757218204a404a823b09c210cc2f3868703ce308a083cfe70da24b9c11a824102ae0a6c1c6401fa1ee007c060c0831c91007e00f802920a243dc6f8401f805206d487b92250f6e3acc3d88619003e391436881071fcd007e0148571244a1ec47468f7b064606d484c81cd0116186400f86d101823f9a00fc6d121ee33ec0148571036a42640e68b4b0c32020ca8a85450316079c0c6801f216e376416b8792820f15c47468f7b10964264028809b09d64edc21086990a3e17142fe85f3172216bc11a85dc80fb01f401440bd821e50447d7879a8177055c973408b8852353c0454081836a31e2014c02902ce404409d4029805248fc02c40298ae200a491f86191ae2155c87b8d67036a0ca491287b90f621edc4538e8d1d663a7475792791ae6013ca8a8dd90d72192c35285ff0be6198c08f4059810635ea014c0b5005243dc09d4029805202d46b34029805202d402c80811ae501660b38029016a04f4100810700b209949918029016a49e40e68f550489016664e8c99065215c4274803701364a6c3dc87b10f6a20444538e8d0f9a0dc49b380bd24f2124c9b8804f0012016c02c88391bb21f5440d864b0fae1a84352821702c619e48ff80bb036604c209ec029065202d42b8820102ce326464e8d61060e440409e87b90f621ed46b98811114e3a343e68107017a49e41b89367009e002402d805909264dc440d8dd910721f5c32581630d4a04bc8ff40b5a0220342040c1b50fba3a72014c16b0052404491f8080805305ac27c8029016a43dc6b4416b86aa13e40148167247e35ea083c0831af6144427480370ae248942dc90cb036a1ec43da8e8d0f9a041c42c87df0862002402c8131026a0fec0b14167812604ea0aac195014e048a099c6451f9904ae1b5868f06e900b62b781d7005a464a041c029010604ac30c822c825704cc0518083005204ac665813a826704cc12c415386aa0eb40a941338052020c30d84e30d9a52d41aa83ad026615e432f879519b23ddc7d281868267020c30d86cd09c652d40148355075a04ca0a9c6c9205253ca0a0c61b02824fdc8ea413399b21b34271861b282e096c949876d02d607b43b1408380522e5c04140b199aa37aa050cafb1a85020e090808301422d3409d40a18242020c0509451024502860148047212e16bc2848541151e02c2041c083011b2bec0904083805202342bc8be120ae054c041819b0096156c9438e7d03564b5c2d785c122ae3ef443d8e8b20fa068a046c13b011a096401486fd01da0282046c08d00ba054409993328273026c2b793df20c1044607f86cb25d5036e23a81fe81a348fc04940458ba205bc9aa402d8c223002014c02d008a036c07580d10c3236d40188d1901563454028856f20a237ec91281b50f62447c74681cd21c20c8c0148e572a2a4b7c2a3808b1ef210bc21980cc80533a348708323109634640758d150ade18642ba80ab00a2026c9db86770d624b7c01440db808a03ac2ba80ab005a4e9c068cafb1c3900a6045864b0cb600a47bc40c1847608d412d90c10bc61d147684045805a011411e80c101a21b1c2ba86191f463f442a28547244a1edc75987b11d1a432c29681b50b72414487085f906461d5c358903f0cb634846ff90c107d608ec0f340d1847a1b1c03a80b901a203fc2ce860d270d0346865852d06aa) (q (ReplayFast.packedGroup 6 0x222011c013004604dc01e848301d500f61cd8012804704ec009803d01ae10dc10081cb0026038401181b104ce0ed4056804f01d502b600980e100c200ac023822f06422cf201ec13b007a004c070804f01d64f8c0838fbe807b08040d8801300c200ac13384370c22072c1da804f01d6011c925822f0bb22d9a011c437044a0c14011400ba3b61edc759943880070ed40d4803d060a0b0c0ae80ad000609e43e7800b0f5601ea056c15d0ffa1ffc3e787ad208e002413d40a58c22069a050cc9711cd00160028cc6813700146644097800a3522049c0051bc1023e0028dde811b00146ea4087800a3732042c005197d020e0028cc280fb00146e14077800a361a038c0051bc901760028dce80b3001463e4051800a32ea027c483002500ae0098483005603aa022c611024100ae97c8045008e14242a0854702ca004c5458047002603840498121002601840c8804f01aa073401581f300a100ae0e680130322013c03080a504c6542c015818500a322f4051404f80c20d241a280a4808b004c07080611e5e05a40838f4e8027001400940379ebe059479b87b11d1601147af81651e6e1edc3f880e1027605741008037032a029c091915329cd00de0b28f370f6a1f343d487b90ffe057401b920b19b204dc0bf83b5061601dc22d807b0c5a04fa024c1ab22ae21ec7458045a2ba028a020c0e92755003e2bb80dd0ab2166a006c6d10f250016002800f29ea01040228005001a003c0778afb1acd00360028617001a01040eb92790f861fc40078611040202e402483171f1a07dc5d9804f03560872027c3670da22f0a024c041001a05b400a400d801a0124060400d801e00140278083001a0162024c049009f2bec0204049801e0014024821900b101260418041001e00140d8805925c6021c73140459fce0012020c00f008234140024041801e01443168e7d009201040278045000a003c2ac8d5d1c22382c70e842b178101460248041009e01140418005001e15646ae8e111c16014482f803305860ca40c187bf0f8a2c643fc88110d7209f41b58255096a185c44a8793265a1534a304049800a53d40074041801e0c5412f804100e20bea020c05d04be001400785591efa0c5402492fb010602e403882ff03020102038c005001e1564169405d800a003c2ac8f7d25f602e404181c705a6097c18a81331fc1013e0418e26808b003c002801f81de3f9a007c005001e48fc00f80b900e2185c02780451b76017499990bf0b8a0e3a027c04f003e36d2027c07100fa41ac0eb856f000a020c00f8e8d10ba44648d590e9009e468c6de407d80e202348354071800a003c91f801f1b4101be368867280cf0f741f4806f0789018e038865d1bb100b630c86d1112a1344860932d2176151c12d84ad1ea247a4a2d400f801e020c00f809b1b8232cc6a18db50ae213a401a802d1b5a0ca482f87bf0f8a1f0442188a70f52213c0318dbb0a5a047c7548b49173613fc316864b057616dc2d8866f0d72070a031c01f1a86020c6e0800f1b6a00b46d6905f000a1b4404d85710f8e418433b87bf108632d465c80a10b463684316861908de3ea433582af09a2096c85d805f216e3d448f4402d803e001487b8da10daa018c6dd8573196a32e40418dc1288a00b409c86110b8a1a3434d8523220a01bc30b84df265a3082031c01f000a428c87b8da0801f018c00f8d43196a32e400285570142368430c8067001e5452033c01f01063704002806701fa36b482f87c1109e01442b88dbb236236940ee81570da2010a033d1e30009018e00f8d431996364a007c5730aae47b42df85c11f960744007405ba1ee01162ab861715c2545436b80b08087034482d92e70b8a169428f80452a21010621782f700c500fe30d86d3266d001600f800502c90076271810a800b00fc02d8041008600142dc801d00ce028c086860d14e1019e7c6801d80b616e40c8803f0082001402180f106aa2d2c0bf83b50622007405181bb23d6151c0fc8140803b078400e806a80b7010c002906301d500fe0218005007e04dc16080ea807f13a4002804300b603c403e8571026e0c6c0568ec30002028c2a3803f03c2043ca5b813b00a203e202dc0f10a7e04da021c121016e03dc002805b171e4f240e380ed00860c7405985470c2207e404280671146028a033c355169602fc8b7809680b72bec30880b7035603dc002835500fa15c40d1808f00ce067c10183110fce3a2c0d680c91e661f0c3f68769038e47240e9821d086e084402d84011d95032657d8100816f048400280b706aa2d2c0c8812e816f2bec09d4005827a05fc002811300fa05b40904005827a05fc03e80830172024c08983290276417c00287bf24be210c05181bb048604dc02480c906060d0405b80eb0a8e097c2d1910f28f5032603e905f0f7e210c9a782bb1ed60324075413d9f1a01f408983290c4a028a099c46708e104c67d286d325465392097c043062203b41d2411f8a5a140208ec04d026503e607c81790646420a086c1a1021e03c40e084d7049e094c0e681572309041e334805480c700ac1598352805307ec53b401f803e3cdc3d8802900c615cc9d841058576041a07dcbb117ca08345f140b183fa03fa04ac5570ae6504c99891ed039e174c3318523002e2e1a00fc02900c615cca78802900c615cc00f8cdd1c3a) (ReplayFast.packedGroup 6 0xc007817a818314a400140bf9946000a059cf29000502a67c78002814f0b9c00140a5801e3de204dc00f0211025e06a8002812b030c00140938afa000a047c00f1b5902360078e448113003c0894087801e3842042c00f0205020e0078da880fb003c7064079868a000a03bc34d000501c6007832080db0d240014069801e0bba033c0e300050186030800280bb039c001405b81b2000a027c1e90005012e0628002808b003c6cb404381ae000a01bc0dd000500d62bd8002805b15dc001402780da000a010cff1000500760138002801f003c001802129aa000c010903b0da60084016801d02fd00b6001833701ca4f0a00ec021086e0074a0b8745201204c2010c02d00420482016c003004200b401a80a3032e00da00fca7f003e298201fce1d0a5a388a016c02d0daa000c01f802d01d23fca01fc02d0043000c074857729de151c00180e90aee00d419b8ea301a60084034944d060100b6016816480732984535821314d100d600180350afa0d0c448800f0da600fc01c83551696498c01680e1008205940908123013200bc8ed804f09d6015c2b387b10b5e212c3fb8677112e4094325865b1692147c01d80eb0b8a0f740f58152806b000c007802d007e05940708041005e1b4c01c8355169600d40ca8121008a15ec651865d00ce15b48ed81af09be06f201fc00306aa2d2c07281e9003a0df401f90b7059500f600181f1022d00ee0019007184900e6001803d014e10240a7403582aa000a016cf5f000500ae53d803b14e5007e10a8a78801f1b5400780028033000c03481f1019d004e08d8002800b02ec7854003800a004c015935700050016009800500320102002c03500ee00148688092800b007c00980030aea2f840029262803f000c009857517c200b4002803520ae007c0884035800608f4009401f8152004a001c02d011e000c0098019a47e006400f8076805b004c5cb802d006a01dc0598002806b004c01a923f000500d600985af2362021c02e8039009d00b60098bf700062e5c009401586ba2f9a003c3af0501000e0018007011a005402e801300ee46c404790f70033234c0434015800e02340018041002601dc01790f7010e47643db8eb3002a024c00c9171011d006602d8012802b004c87b8087005e47643db8eb3287216bc3f8861101360014868808f0aae4bc47fd86410c7600640ae80a5029a077c03e81cd04360052003c00300ee01c4020800700ba00d4047802d060e47040098005017e01e201ac04100e2000c03b800700ba00b4009855700ee0d54002809501fe022405f93b323d900b688087b50f520b0c1aa80130126015c2b490cf04f6023c2ab815d0086021a003c00300ee010400991b1011e434404980130ae6000c1aa80051fce00b407f4003800e00d40098ec901ea02340259243010e3ccc02091b100ba4a1c2d783170006005201ac08f008200d400985590b72020c83793250125020e00982471a0a021a003c0130082020c00a8085037601f4003808f177e14b411c8092800f021400980f30082020c00a804b012e02347c4805d088e0ed41618e7d0c323fcc79d8669000e2f6204bcea5002502160438041010600540c98013010a023c308919b22e214b444280930fe606dc863808c810b021c020801500264a7400992870b5e023400191b100b9020e0e081bf00fa020c2d785b9250e023a041c7e1010d010604b8041010635c44698d5d0b2e04ea041c13b0aae15dc44a813a808301046a140599e9a11b424090b280a3151c26584d507e63fc47b084612a15010609d81db012d009e2ab947c801f03a4975400d801a15d4013800f284a01da007c027001a0304041800f010a010491f90d100b10106013800f010a234c028400f813e0034013800f06aa08b49af860d0c3203fc1119250804f339c006400f875a33e41f194f70109003630b800d075a33e41f180410109003630b83e10dee1dd459b800d0aee003c2ce859501ce155c66e8d15196a184434583e6801b031c1aa83e10c2e1bdc3ba8b3707ae00340948027176d031e30b83e10dee1dd459b86ed001a04a426d8762818308ac04283e306aa030459b84650d69030682b8b37092902fe003806300ce2f84306835503c61b4444a8fe709a2151c3c990c10e8a00b4843903f251a1dc42e6929505c60aac06680db015a4b9a016c1e3247e018c0338be106aa00b2003c55d0a82001c2bb8573017e43dc6828077012648fc04b804321a2023a021c6d1247e025c017809300ae02347fb805d244a0b0c3d887b510961ea47ce8042817f001c2bb80798c22021a003c0450a82004c0038073832204dc039805502f63fdc055406b9ebe01540bd8033826e3dac055401184d601aa003c013000e04ec2a0860d017e059404c8007027615ec091805709d606442cc80330a9a152c91290d10f721ec43da80eb0ffe3a2c42587cd002205fc11b84db014602f4063834901960d14976401180ae15042ae830b0022055c82d909d0b8a16bc03c851a817f099c06c8ff51ebe3c04075811300aa05fc025844705860ed42858669152902e65868c4904162ee205bc617001902ce00f801281631c8c1cf8c0a815b1be497440898c325452015c557011d008e011817f0276004c01580d7090607d4075402b82ca04ec01585af27ad013e83f94388047008c09d403d8a52))) (q (ReplayFast.packedGroup 6 0x12ec5368a6f0e061ccc45f882726f60692012c039004a00c201cc1ab000100c60078001222e008a012c001001e008c04484b9040201140648a7315ce0b0c2088bac803f000425a8039041e007a007c4b50da2185c05b87950e8a003c05391e7265a02ca007c00100a612d405b86170da21e54006801d0402003c05683890b4a178401290bb07d20f6457340258c2e003c00e80ad096a02dc3688795001a0e242d285e1296a3f9c029802d000208043b8802525b22f540388147019d009600e84b5016e185c36887950e8a0104069945a801f000425a80b71fce036c30b86d10f2a1d140208547003a080497385db259e052c37c92d928b601bc73c93128003003c070800f00020594009801180b602d41628ec5250e39f40bf83030b5e18b4054808900d6028c01882c3076a0042000c00f0002186c05a802f00aa2cdc0c881b5244a1ec43da8e8b0f9a005c036807923aa024484e80a30b5e5044040936f07ee049a00bd2250f623a2c3da802f0132022c0519073039a02cc09184eb00ae4edc33b809c8003035c04480b504ca3d943dc80130f6a1f343d88e8b1022027c000861b005e015459b86b9096a00940278017064601b403c836f05760b0c0c8813723aa4524026825f023a09442d783af012a0a5c09a4025813e00040bf81c9014612d4087941120e610e40e6824c802f013c059861b004a01043c7872b216e03642a68189002e031a020c7631da207b2007c00f024100fe06285cd0c2e0034368804129f1003e02984b500ba029c00e8fe701b600fc007405d803a1b4430b8fe7016e036c007932d217600fc25980b280a7019c7f3404b87be0fbc03040458192105c573400982ba0022020c657017d00ee3348040806f03846d04009806212e41ba880d101e1eec3d4807b00124a1c2d78f26802b0fc41ef8ae717e9003e2c785910a8a00dc02e800f008a01f400a804b00ca014c01d807717c62ee41b28c0301d20bc45bb8c33031a05da03bc36906ce2f345d880e905e22cbc0c6817717b9014e5f28369189100ee02e806500ce011403e80870b22003c00a804b006e00ec16383690586300c62980530bda2dda029c053177100ee01b805d003a2fa46d0803b1c3901962c8800f008a01f400a804b0b1e151401b805d18aa313c5f38bbd07fe0d8c602806518b201dc34f8839118624d462b407785e23022032cc05177a03a41788b7d031a05dc61a4045801e163c2c8804518aa313c106821504262ef45888b7d0096005460d849118ae1e545af8fef186a242c616404580ba00dc03385910b1e003c03287930b1e164403b84b30f2a019c0228745014e1dd203bc067008a02fc2c78591016608cc3ca4065802a012c07d82c706d20b0c1b28c491772300c1038b7701d2314c029c2f1039630cc21b847b093230ac38783b71026209c78f937a801f007402e80651c3a017401b80670b22003c2c7879300ca014c038808721563682038c2ad012a01c2032c00f0b22163c3c98053055a0254025806700ba0194038c0d1082e2b9c0a28233050619aa032c06501722bf41068b0e80cb055c05c821504122eea029c5910b1e1e52007c58f0b22151c033803700ba00740078c55189e306c3ca805306b22d2c03e8045042a02fc0598b1116c61e4a029cc0500a6084c1068b7d01ca2ef2029cc0518ba30b41fb839f1836124415d829518ae1c8c6d08f650f6a1ea403f8053181d003e2c78591001e1e5201dc5e924dd003e032801d00ce314460b80c1189a1994625800f18060d6c0a18af51155003e032801d006e019c2a38c51182e030462682af18ba30ac007803b086e12040fd8b7704ce04940688b0c8077319c06c400f80ca007401b80670b22314462e8c2b182e030462682af005a1bb43748717188e026c33080cd00e2003c171807700750336240812d16ed026e2c8858f01361e4a060c64b0d260aa405f804506b6300c62e8c2b233a22fc44c93a30c9e312c30f828b1ee501962c7859100ce017400e80c101c602fc022836717f22e743358229019a0192071c0c100ce3074157858f1832164401b805d0f2a1e4c071836717f2317460880e716ae03a624081ca81cf113c0fd812504ce034458240e596be12047a88e6e81371d1404d80b281c72d2c03e8045042a02cc5b18b048183163c2c8806706c2011405987950f261d1404dc0a723cd00560dc809b002a313a04dc35f06c22f8a01dc23f007501de217807680eb008c0a8406980ea026a030c07500d101060308040816b02d40204047808e0102033c0670081010e0218040817b17bc785409d813a02f2052c0350771009637780248123013c0be407780ee0292039c0730111022e027808a810f060c043408d80ba3fca030c061012102160608d228107008c090407d8112020c02e8086808b022403e8085011a43448518045006e020a042c08900ba020e7f3808880fb01f400e808880fb02147f38085006e020c02e807d00ce0104002d1db0f6e3acc3f886d1035e50e40f785af0c2e0012070c05d1fcd03762ac80db805a2252039c379026d004e06180ea801f003c009400380e6000a028c051000503660078f5280d701ac00140d7801e096206ac00f02290156007805481a7518c00140d1801e0aaa067cc250005033600795488197003c7c840c98292000a063d0d90005031695f80028187) (q (ReplayFast.packedGroup 5 0x2c30885af01763f52006c003001a018c01f84cb09aa0292004c003001202ac007808d1c39003e00391db0f6e1fc475980090006185c055943906da16bc05d80bc800f001c06e8002800f000c0048db5006e001c8518dba800f000c06285cf0b8a02fc0138617006e023c0708cb90da2029c06d8dc10ada0574003800d0c22003c0e681d903aa025c02f95610946008402880cb07ea104c5848b1515fe0afc058400f8002184410f954b21d100360068002801300740014007805a000e02a8003000e004c02380b500ea010c01d8e7c800f000c02a86b90186022400981651ed600cc008800700e60b0c090800902fd001e00992870b5e3e340248120800701543628001001e48943db87f1036a000c0ae86110441000e000808900aa1ae400792250f72204445081b5005e048400981370006097c8a485470b5e02043ab801502fe099412b837506460aec18080070239005630d84db002e2ed4050400f816a020a000c00f0002008c100801500d2004c04484b902fe3e348228048802b003c0008023002a05740294015801e00040098089097205fc0fa80150a82024c7fb80d50a9600d401c80230a0e16fc012801b005600a400c847f003d00a600a8001001e004c04484b902fe07d42a080931fee035428380250046006c01c802b00aa1e0c020401b801e000404484b902fe080400981f5002a024c06a85411fee141c012850b003616fc2e08055166e15342a580350072008c333804b0c563d3437f801f0efa00c408c81c4803f000410084b5003e17843c781c50ba242dc01e40258002003c011820123f217542ec801917aa2b9c1f68060803300e400082010ce2006401281c502ea0132012c001001e022425c8a8504ea00a200cc00f0002022425c817f096a42dc3c7846b08da29d41b18a72802b003c0008089097205fc100801303ea008c02a86b9004a07140ba8019002a055c0228ae70822014c3388429009b003c0008089097205fc011804f05860d8c026848100ae02bc0fd8aea80af0004007802301120b0c25b84b90976015c5788ac515961c2c789937a80af0004007802301120b0c25b84b9273e07ec45f8ab502e62b1a027c00f0002022425c817f15422a7454a804f03f6120413b8a9280a7003c0008089097205fc00981f5004618b4322805301be0592029c00f026d013e000800f011212dc25c8aa1152a2a8c54b819d23390136000800f0046022425c8aad154a52045494015804a003c0008089097205fc1008055166e008c02687610f0600542f085e30b4a3f2402c404d804a003c0008023008305740008201001e022425c817f002607d40e28175096e) (ReplayFast.packedGroup 2 0x140008067000500167f380028003001c00090d10011000600180e1000e00040028e228003029c0008003010a0384003800d001e002c713400f8006001c07092d30002000c003800901c213a404c800500fa021c90e87b90f6220448b281050255001600280028017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37515 : (runProg 6 (evenMask 217) (s37515,get4 s37515 0) p37515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h54 h74 h85 h100 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3508,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z777,(R Z4516 u100 100),Z777,Z777⟩,⟨(R u27 Z1400 27),Z5452,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2401 47),(R (R Z7374 u54 54) u118 118),(R u47 Z2401 47),(R u47 Z2401 47)⟩⟩,⟨⟨(R Z166 u8 8),Z3746,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z909,(R Z4762 u8 8),Z909,Z909⟩,⟨Z1546,Z5970,Z1546,Z1546⟩,(R u101 Z2740 101)⟩,⟨⟨Z401,(R Z4000 u8 8),Z401,Z401⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4959,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1735 u38 38),Z6498,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2946⟩,⟨⟨Z650,Z4248,Z650,Z650⟩,⟨Z1237,Z5159,Z1237,Z1237⟩,⟨Z2017,Z6889,Z2017,Z2017⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z803 u8 8),(R (R Z4580 u100 100) u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1470,Z5568,Z1470,Z1470⟩,⟨(R u57 Z2490 57),Z7453,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3805,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z936,(R (R Z4796 u8 8) u124 124),Z936,Z936⟩,⟨(R u91 Z1580 91),Z6030,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2829⟩,⟨⟨(R u10 Z463 10),(R Z4048 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1147 u118 118),Z5067,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1812 u100 100),(R (R Z6590 u54 54) u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u46 (R u10 Z678 10) 46),Z4316,(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5184 u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z6943 u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z820,(R Z4664 u124 124),Z820,Z820⟩,⟨Z1505,Z5703,Z1505,Z1505⟩,⟨(R u116 Z2581 116),Z7650,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z326,Z3859,Z326,Z326⟩,⟨Z1000,(R Z4833 u8 8),Z1000,Z1000⟩,⟨(R Z1630 u64 64),Z6132,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u27 Z531 27),Z4116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1183,Z5091,Z1183,Z1183⟩,⟨(R u101 Z1889 101),Z6723,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z711,Z4380,Z711,Z711⟩,⟨(R Z1354 u74 74),Z5283,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2157 108),(R (R Z7034 u54 54) u118 118),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u65 Z866 65),(R Z4733 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1528,(R Z5811 u124 124),Z1528,Z1528⟩,⟨Z2646,Z7774,Z2646,Z2646⟩⟩,⟨⟨Z385,Z3882,Z385,Z385⟩,⟨Z1029,(R Z4884 u8 8),Z1029,Z1029⟩,⟨(R u128 Z1651 128),(R (R Z6340 u54 54) u118 118),(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u10 Z579 10),(R Z4180 u124 124),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1210,Z5113,Z1210,Z1210⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z6803 u54 54) u118 118),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u47 Z739 47),Z4452,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u91 Z1383 91),Z5361,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R Z7142 u54 54) u118 118),(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z783,Z4532,Z783,Z783⟩,⟨(R u27 Z1404 27),(R Z5478 u124 124),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2407 47),Z7401,(R u47 Z2407 47),(R u47 Z2407 47)⟩⟩,⟨⟨Z179,Z3752,Z179,Z179⟩,⟨Z920,(R Z4767 u8 8),Z920,Z920⟩,⟨Z1550,Z5986,Z1550,Z1550⟩,Z2806⟩,⟨⟨Z405,(R (R Z4012 u8 8) u100 100),Z405,Z405⟩,⟨Z1109,Z4984,Z1109,Z1109⟩,⟨(R Z1760 u100 100),(R (R Z6524 u54 54) u118 118),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z665 u69 69),Z4264,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1241,Z5165,Z1241,Z1241⟩,⟨(R (R Z2034 u8 8) u38 38),Z6899,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z807,Z4600,Z807,Z807⟩,⟨(R u85 Z1481 85),Z5596,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u121 Z2516 121),Z7502,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z287,Z3826,Z287,Z287⟩,⟨(R u27 Z954 27),(R Z4806 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),Z6054,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2841⟩,⟨⟨(R u10 Z475 10),Z4068,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1158,Z5073,Z1158,Z1158⟩,⟨Z1817,(R (R Z6619 u54 54) u118 118),Z1817,Z1817⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u10 Z683 10),(R Z4332 u100 100),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5189,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2102 121),Z6972,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z824,Z4680,Z824,Z824⟩,⟨Z1509,(R Z5710 u100 100),Z1509,Z1509⟩,⟨(R Z2592 u118 118),(R (R Z7685 u54 54) u118 118),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z343,Z3863,Z343,Z343⟩,⟨Z1010,(R Z4842 u8 8),Z1010,Z1010⟩,⟨Z1635,(R (R Z6160 u54 54) u118 118),Z1635,Z1635⟩,(R u116 Z2892 116)⟩,⟨⟨(R u91 Z546 91),Z4132,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1188 85),Z5096,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1894 101),(R (R Z6745 u54 54) u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4396,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R Z1358 u74 74),Z5312,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u47 Z2188 47),Z7073,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z885,(R Z4740 u8 8),Z885,Z885⟩,⟨Z1534,(R Z5815 u124 124),Z1534,Z1534⟩,(R u116 Z2686 116)⟩,⟨⟨Z389,Z3914,Z389,Z389⟩,⟨(R u116 Z1033 116),(R Z4890 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6390 u54 54) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u108 Z600 108),Z4196,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1219,Z5129,Z1219,Z1219⟩,⟨(R u37 Z1970 37),Z6827,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u47 Z3231 47)⟩,⟨⟨Z752,Z4468,Z752,Z752⟩,⟨(R u91 Z1388 91),(R Z5380 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2341 46),Z7297,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z790,Z4548,Z790,Z790⟩,⟨(R u91 Z1423 91),(R Z5511 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 (R u46 Z2439 46) 47),(R (R Z7431 u54 54) u118 118),(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩⟩,⟨⟨(R Z190 u100 100),Z3763,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z927,(R Z4780 u8 8),Z927,Z927⟩,⟨(R u27 Z1558 27),Z5997,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2811⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4024 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1124 85),(R Z5017 u100 100),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1765,Z6540,Z1765,Z1765⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z670 u69 69),Z4280,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1247,Z5174,Z1247,Z1247⟩,⟨Z2053,Z6922,Z2053,Z2053⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3603,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z811,Z4620,Z811,Z811⟩,⟨(R u85 Z1488 85),Z5634,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2561,Z7529,Z2561,Z2561⟩⟩,⟨⟨(R Z295 u69 69),Z3831,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z977 91),(R Z4819 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),Z6070,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2855⟩,⟨⟨(R u10 Z481 10),(R Z4084 u100 100),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1172 u21 21),Z5081,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1831,(R (R Z6702 u54 54) u118 118),Z1831,Z1831⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u46 Z687 46),Z4348,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1318,(R Z5198 u100 100),Z1318,Z1318⟩,⟨(R u46 Z2122 46),(R (R Z6989 u54 54) u118 118),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z828,(R Z4700 u124 124),Z828,Z828⟩,⟨Z1513,(R (R Z5714 u100 100) u124 124),Z1513,Z1513⟩,⟨(R Z2618 u52 52),(R (R Z7709 u54 54) u118 118),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z349 u69 69),Z3873,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1016,(R (R Z4861 u8 8) u100 100),Z1016,Z1016⟩,⟨(R u128 Z1642 128),(R (R Z6282 u54 54) u118 118),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u91 Z557 91),Z4148,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1194,Z5101,Z1194,Z1194⟩,⟨(R u101 Z1899 101),Z6771,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u47 Z728 47),(R Z4412 u124 124),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u27 Z1372 27),(R Z5330 u100 100),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2222 u111 111),Z7108,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z894,(R Z4751 u8 8),Z894,Z894⟩,⟨Z1538,(R Z5866 u124 124),Z1538,Z1538⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨⟨Z393,Z3950,Z393,Z393⟩,⟨(R u85 Z1070 85),(R (R Z4901 u8 8) u124 124),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6454,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u108 Z611 108),Z4212,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1225 u8 8),(R Z5135 u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1974 37),(R (R Z6845 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u128 Z3246 128)⟩,⟨⟨Z761,Z4484,Z761,Z761⟩,⟨(R u91 Z1392 91),Z5389,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R (R Z7340 u54 54) u118 118),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z799 u8 8),(R Z4564 u100 100),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1446 u124 124),(R Z5544 u100 100),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u108 Z2479 108),Z7444,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3784,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z932,(R Z4788 u8 8),Z932,Z932⟩,⟨(R u27 Z1565 27),(R (R Z6017 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2819⟩,⟨⟨(R u65 Z447 65),(R Z4035 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1132,Z5059,Z1132,Z1132⟩,⟨Z1786,(R (R Z6560 u54 54) u118 118),Z1786,Z1786⟩,(R u121 Z2979 121)⟩,⟨⟨Z674,Z4300,Z674,Z674⟩,⟨Z1251,Z5179,Z1251,Z1251⟩,⟨(R Z2060 u100 100),Z6935,(R Z2060 u100 100),(R Z2060 u100 100)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z816,Z4644,Z816,Z816⟩,⟨Z1501,Z5676,Z1501,Z1501⟩,⟨(R (R Z2567 u52 52) u54 54),(R (R Z7640 u54 54) u118 118),(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨Z300,Z3839,Z300,Z300⟩,⟨Z985,(R (R Z4828 u8 8) u100 100),Z985,Z985⟩,⟨Z1620,(R (R Z6092 u54 54) u118 118),Z1620,Z1620⟩,Z2859⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨(R u85 Z1178 85),Z5087,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6716,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u46 Z691 46),Z4364,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1344,(R Z5258 u100 100),Z1344,Z1344⟩,⟨(R u46 (R u10 Z2135 10) 46),Z7001,(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3660,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u1 Z840 1),Z4720,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1519,(R Z5784 u100 100),Z1519,Z1519⟩,⟨(R u116 Z2626 116),Z7739,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z381,Z3877,Z381,Z381⟩,⟨(R u116 Z1025 116),(R Z4869 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1647 128),Z6318,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u10 Z566 10),Z4163,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1203,Z5107,Z1203,Z1203⟩,⟨(R u101 Z1935 101),Z6784,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u46 Z3168 46)⟩,⟨⟨(R u47 Z734 47),(R Z4432 u100 100),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u91 Z1379 91),Z5345,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2262 108),(R (R Z7125 u54 54) u118 118),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3434⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,⟨Z904,(R Z4757 u8 8),Z904,Z904⟩,⟨Z1542,(R Z5872 u124 124),Z1542,Z1542⟩,(R u37 Z2712 37)⟩,⟨⟨Z397,(R Z3984 u8 8),Z397,Z397⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4909,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1712,(R (R Z6482 u54 54) u118 118),Z1712,Z1712⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z640 u45 45),Z4232,(R Z640 u45 45),(R Z640 u45 45)⟩,⟨Z1232,Z5144,Z1232,Z1232⟩,⟨(R u101 Z1996 101),Z6861,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z773 u111 111),Z4500,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1396 27),(R Z5421 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z7354,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z778,Z4520,Z778,Z778⟩,⟨(R u27 Z1401 27),(R Z5454 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 (R Z2403 u45 45) 47),(R (R Z7395 u54 54) u118 118),(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩⟩,⟨⟨(R Z167 u8 8),Z3747,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z913,(R Z4764 u8 8),Z913,Z913⟩,⟨Z1547,Z5972,Z1547,Z1547⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,(R Z4004 u8 8),Z402,Z402⟩,⟨Z1095,Z4962,Z1095,Z1095⟩,⟨(R Z1737 u38 38),(R (R Z6521 u54 54) u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2947 57)⟩,⟨⟨Z654,Z4252,Z654,Z654⟩,⟨Z1238,(R Z5162 u124 124),Z1238,Z1238⟩,⟨Z2028,Z6891,Z2028,Z2028⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z804,(R Z4584 u100 100),Z804,Z804⟩,⟨(R Z1473 u21 21),Z5579,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2493 57),(R (R Z7458 u54 54) u118 118),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3822,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z941 27),(R Z4797 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),Z6038,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2830⟩,⟨⟨(R u10 Z466 10),Z4052,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1148,Z5069,Z1148,Z1148⟩,⟨(R Z1813 u100 100),(R (R Z6592 u54 54) u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u46 Z680 46),Z4320,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5185,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2086 u45 45),Z6949,(R Z2086 u45 45),(R Z2086 u45 45)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z821,Z4668,Z821,Z821⟩,⟨Z1506,(R Z5705 u124 124),Z1506,Z1506⟩,⟨(R u116 Z2582 116),Z7652,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z332,Z3860,Z332,Z332⟩,⟨Z1001,(R Z4834 u8 8),Z1001,Z1001⟩,⟨(R Z1631 u64 64),Z6134,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z534,Z4120,Z534,Z534⟩,⟨Z1184,(R Z5092 u100 100),Z1184,Z1184⟩,⟨(R u101 Z1890 101),(R (R Z6728 u54 54) u118 118),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z718 u74 74),(R Z4384 u100 100),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1355,Z5294,Z1355,Z1355⟩,⟨(R (R Z2168 u74 74) u110 110),(R (R Z7065 u54 54) u118 118),(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4735 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1529,Z5812,Z1529,Z1529⟩,⟨(R u116 Z2674 116),(R (R Z7794 u54 54) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨(R u116 Z1030 116),(R Z4885 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u128 Z1652 128),Z6354,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z590 u44 44),Z4184,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1212,Z5114,Z1212,Z1212⟩,⟨(R u37 Z1961 37),Z6819,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u47 Z742 47),Z4456,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u91 Z1384 91),(R Z5363 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R Z7149 u54 54) u118 118),(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3545,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z784,Z4536,Z784,Z784⟩,⟨Z1420,Z5480,Z1420,Z1420⟩,⟨(R u47 (R Z2408 u45 45) 47),(R (R Z7408 u54 54) u118 118),(R u47 (R Z2408 u45 45) 47),(R u47 (R Z2408 u45 45) 47)⟩⟩,⟨⟨Z184,Z3754,Z184,Z184⟩,⟨Z922,(R Z4771 u8 8),Z922,Z922⟩,⟨Z1552,Z5990,Z1552,Z1552⟩,Z2807⟩,⟨⟨Z406,(R Z4016 u8 8),Z406,Z406⟩,⟨Z1112,(R Z4988 u124 124),Z1112,Z1112⟩,⟨(R Z1761 u100 100),Z6534,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z666 u69 69),Z4268,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1243,Z5171,Z1243,Z1243⟩,⟨(R (R Z2035 u8 8) u38 38),Z6917,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3593,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z808,Z4608,Z808,Z808⟩,⟨(R u85 Z1482 85),(R Z5598 u100 100),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2537,(R (R Z7509 u54 54) u118 118),Z2537,Z2537⟩⟩,⟨⟨Z288,Z3828,Z288,Z288⟩,⟨(R u27 Z956 27),(R Z4809 u8 8),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u91 Z1591 91),Z6056,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2850⟩,⟨⟨(R u10 Z477 10),Z4072,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨Z1167,Z5074,Z1167,Z1167⟩,⟨Z1819,(R (R Z6620 u54 54) u118 118),Z1819,Z1819⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u46 (R u10 Z684 10) 46),Z4336,(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5190 u124 124),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2106 121),Z6974,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z825,(R Z4684 u124 124),Z825,Z825⟩,⟨Z1510,(R Z5711 u100 100),Z1510,Z1510⟩,⟨Z2594,Z7688,Z2594,Z2594⟩⟩,⟨⟨Z346,Z3864,Z346,Z346⟩,⟨(R Z1011 u52 52),(R (R Z4846 u8 8) u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1636 128),Z6246,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u91 Z548 91),Z4136,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1189 85),Z5098,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1895 101),Z6746,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4400,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u27 Z1363 27),Z5316,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2194 u44 44),Z7074,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3692,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z887,(R Z4744 u8 8),Z887,Z887⟩,⟨Z1535,Z5816,Z1535,Z1535⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨⟨Z390,Z3926,Z390,Z390⟩,⟨(R u116 Z1034 116),(R (R Z4891 u8 8) u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6392 u54 54) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z608,Z4200,Z608,Z608⟩,⟨(R Z1222 u8 8),Z5131,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1971 37),Z6829,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3233 u64 64)⟩,⟨⟨Z753,Z4472,Z753,Z753⟩,⟨(R u91 Z1389 91),Z5383,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2342 46),(R (R Z7304 u54 54) u118 118),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z793,Z4552,Z793,Z793⟩,⟨(R u91 Z1425 91),(R Z5529 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 Z2444 47),Z7434,(R u47 Z2444 47),(R u47 Z2444 47)⟩⟩,⟨⟨(R Z191 u100 100),Z3775,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z929,(R Z4784 u8 8),Z929,Z929⟩,⟨(R u27 Z1559 27),Z5998,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2813⟩,⟨⟨(R u1 Z417 1),(R Z4028 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1126 85),Z5038,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1771,(R (R Z6557 u54 54) u118 118),Z1771,Z1771⟩,(R u57 Z2955 57)⟩,⟨⟨Z671,Z4284,Z671,Z671⟩,⟨Z1248,(R Z5175 u124 124),Z1248,Z1248⟩,⟨Z2057,(R (R Z6929 u54 54) u118 118),Z2057,Z2057⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z812,Z4624,Z812,Z812⟩,⟨(R u85 Z1493 85),(R Z5653 u100 100),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R Z2562 u52 52) u54 54),(R (R Z7536 u54 54) u118 118),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R Z296 u69 69),Z3833,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z979 91),(R Z4822 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),(R (R Z6089 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2856⟩,⟨⟨(R u10 Z482 10),Z4088,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1175 85),Z5084,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1840 u44 44),(R (R Z6703 u54 54) u118 118),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u10 Z688 10),Z4352,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u10 Z1321 10),Z5215,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u46 (R u10 Z2124 10) 46),Z6993,(R u46 (R u10 Z2124 10) 46),(R u46 (R u10 Z2124 10) 46)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3652,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z829,Z4704,Z829,Z829⟩,⟨Z1515,(R Z5715 u100 100),Z1515,Z1515⟩,⟨(R Z2619 u52 52),(R (R Z7730 u54 54) u118 118),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z350 u69 69),Z3874,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u116 Z1019 116),(R (R Z4863 u8 8) u100 100),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1643,(R (R Z6284 u54 54) u118 118),Z1643,Z1643⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u91 Z558 91),(R Z4152 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1199,Z5103,Z1199,Z1199⟩,⟨(R u101 Z1901 101),(R (R Z6776 u54 54) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z729,Z4416,Z729,Z729⟩,⟨(R u27 Z1374 27),Z5331,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2250 108),Z7110,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3420⟩⟩,⟨⟨⟨Z139,Z3706,Z139,Z139⟩,⟨Z896,(R Z4752 u8 8),Z896,Z896⟩,⟨Z1539,Z5868,Z1539,Z1539⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨⟨Z394,(R Z3976 u8 8),Z394,Z394⟩,⟨(R u85 Z1072 85),Z4905,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6455,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z612 u74 74),(R Z4216 u100 100),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1226 u8 8),Z5136,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1985 101),(R (R Z6853 u54 54) u118 118),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3252⟩,⟨⟨Z764,Z4488,Z764,Z764⟩,⟨(R u91 Z1393 91),Z5399,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z7343,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,(R Z4568 u100 100),Z800,Z800⟩,⟨Z1447,(R Z5547 u100 100),Z1447,Z1447⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7445,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3786,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z933,(R Z4792 u8 8),Z933,Z933⟩,⟨(R u27 Z1566 27),(R (R Z6018 u54 54) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2821⟩,⟨⟨(R u65 Z450 65),(R Z4036 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1133,Z5064,Z1133,Z1133⟩,⟨Z1787,Z6564,Z1787,Z1787⟩,(R u121 Z2980 121)⟩,⟨⟨(R u46 Z675 46),(R Z4304 u124 124),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1252,(R Z5180 u124 124),Z1252,Z1252⟩,⟨Z2061,Z6936,Z2061,Z2061⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z817,Z4652,Z817,Z817⟩,⟨Z1502,(R Z5677 u124 124),Z1502,Z1502⟩,⟨(R u116 Z2570 116),Z7643,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3841,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z989,(R Z4829 u8 8),Z989,Z989⟩,⟨Z1623,Z6110,Z1623,Z1623⟩,Z2869⟩,⟨⟨(R u27 Z518 27),Z4100,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1180,Z5088,Z1180,Z1180⟩,⟨(R u37 Z1880 37),Z6717,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z3110 57)⟩,⟨⟨Z699,Z4368,Z699,Z699⟩,⟨Z1346,(R Z5270 u100 100),Z1346,Z1346⟩,⟨(R u46 (R u10 Z2136 10) 46),(R (R Z7006 u54 54) u118 118),(R u46 (R u10 Z2136 10) 46),(R u46 (R u10 Z2136 10) 46)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z852 u21 21),(R Z4724 u124 124),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1521,Z5798,Z1521,Z1521⟩,⟨(R u116 Z2627 116),(R (R Z7745 u54 54) u118 118),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z382,Z3879,Z382,Z382⟩,⟨Z1026,(R Z4874 u8 8),Z1026,Z1026⟩,⟨(R u128 Z1648 128),(R (R Z6337 u54 54) u118 118),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u10 Z567 10),Z4164,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1205,Z5108,Z1205,Z1205⟩,⟨(R u101 Z1938 101),Z6785,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u46 Z3177 46)⟩,⟨⟨Z735,Z4436,Z735,Z735⟩,⟨(R u91 Z1380 91),Z5352,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z7128,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,Z3436⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3742,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z905,(R (R Z4758 u8 8) u100 100),Z905,Z905⟩,⟨Z1543,Z5954,Z1543,Z1543⟩,(R u37 Z2714 37)⟩,⟨⟨Z398,(R Z3988 u8 8),Z398,Z398⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4914,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1726,(R (R Z6484 u54 54) u118 118),Z1726,Z1726⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z642 u45 45),Z4236,(R Z642 u45 45),(R Z642 u45 45)⟩,⟨Z1233,(R Z5150 u100 100),Z1233,Z1233⟩,⟨(R u101 Z1997 101),(R (R Z6881 u54 54) u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z774 u111 111),(R Z4504 u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u27 Z1397 27),Z5436,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2388 47),(R (R Z7359 u54 54) u118 118),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,Z4524,Z780,Z780⟩,⟨(R u27 Z1402 27),(R Z5469 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 (R Z2404 u45 45) 47),Z7399,(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩⟩,⟨⟨Z172,Z3749,Z172,Z172⟩,⟨Z914,(R (R Z4765 u8 8) u124 124),Z914,Z914⟩,⟨Z1548,Z5974,Z1548,Z1548⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z403,(R Z4008 u8 8),Z403,Z403⟩,⟨Z1106,(R Z4969 u100 100),Z1106,Z1106⟩,⟨Z1758,(R (R Z6522 u54 54) u118 118),Z1758,Z1758⟩,(R u57 Z2948 57)⟩,⟨⟨Z656,Z4256,Z656,Z656⟩,⟨Z1239,Z5163,Z1239,Z1239⟩,⟨(R Z2032 u38 38),Z6892,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3583,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z805,(R Z4588 u100 100),Z805,Z805⟩,⟨(R u85 Z1475 85),(R Z5584 u124 124),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2497 57),(R (R Z7465 u54 54) u118 118),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3823,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z945 27),(R Z4800 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),Z6040,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2831⟩,⟨⟨(R u10 Z471 10),Z4056,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1154,Z5071,Z1154,Z1154⟩,⟨(R Z1814 u100 100),(R (R Z6617 u54 54) u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u46 Z681 46),Z4324,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5187 u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),(R (R Z6956 u54 54) u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z822,Z4672,Z822,Z822⟩,⟨Z1507,Z5707,Z1507,Z1507⟩,⟨(R u116 Z2583 116),(R (R Z7657 u54 54) u118 118),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z1003,(R (R Z4835 u8 8) u124 124),Z1003,Z1003⟩,⟨(R Z1632 u64 64),Z6138,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R u91 Z541 91),Z4124,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1186 85),Z5093,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1891 101),Z6738,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4388,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R Z1356 u74 74),Z5305,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2170,Z7071,Z2170,Z2170⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4738 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1531,Z5813,Z1531,Z1531⟩,⟨(R u116 Z2677 116),(R (R Z7815 u54 54) u118 118),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨(R u116 Z1031 116),(R (R Z4886 u8 8) u124 124),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1653,Z6355,Z1653,Z1653⟩,(R u121 Z2930 121)⟩,⟨⟨Z596,Z4188,Z596,Z596⟩,⟨Z1214,(R Z5117 u100 100),Z1214,Z1214⟩,⟨(R u37 Z1962 37),Z6821,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3211⟩,⟨⟨(R u47 Z744 47),(R Z4460 u124 124),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u91 Z1385 91),(R Z5375 u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),(R (R Z7170 u54 54) u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z787,Z4540,Z787,Z787⟩,⟨(R u91 Z1421 91),(R Z5503 u124 124),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z7424,Z2435,Z2435⟩⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,⟨Z924,(R (R Z4774 u8 8) u100 100),Z924,Z924⟩,⟨Z1553,Z5994,Z1553,Z1553⟩,Z2808⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4020 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1122 85),(R Z5002 u100 100),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1762 u100 100),Z6536,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z668 u69 69),Z4272,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1244,Z5172,Z1244,Z1244⟩,⟨(R (R Z2037 u8 8) u38 38),Z6920,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨Z809,(R Z4612 u124 124),Z809,Z809⟩,⟨Z1483,(R Z5613 u100 100),Z1483,Z1483⟩,⟨Z2541,(R (R Z7519 u54 54) u118 118),Z2541,Z2541⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨(R u91 Z967 91),(R (R Z4810 u8 8) u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z6062,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2853⟩,⟨⟨(R u10 Z478 10),Z4076,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1168,Z5077,Z1168,Z1168⟩,⟨Z1822,Z6624,Z1822,Z1822⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z685,Z4340,Z685,Z685⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5191 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,(R (R Z6979 u54 54) u118 118),Z2112,Z2112⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z826,Z4688,Z826,Z826⟩,⟨Z1511,(R Z5712 u100 100),Z1511,Z1511⟩,⟨(R Z2615 u52 52),(R (R Z7694 u54 54) u118 118),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R Z347 u69 69),Z3866,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1013 u52 52),(R Z4852 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1640,Z6250,Z1640,Z1640⟩,(R u128 Z2894 128)⟩,⟨⟨(R u91 Z550 91),Z4140,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1190 85),(R Z5099 u124 124),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1896 101),Z6769,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z724,Z4404,Z724,Z724⟩,⟨(R u27 Z1364 27),(R Z5317 u100 100),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2198 108),(R (R Z7079 u54 54) u118 118),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z890,(R (R Z4748 u8 8) u124 124),Z890,Z890⟩,⟨Z1536,Z5839,Z1536,Z1536⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨Z391,Z3930,Z391,Z391⟩,⟨(R u116 Z1035 116),(R Z4894 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6450,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u108 Z609 108),Z4204,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1223,Z5132,Z1223,Z1223⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z6836 u54 54) u118 118),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u128 Z3239 128)⟩,⟨⟨Z755,(R Z4476 u100 100),Z755,Z755⟩,⟨(R u91 Z1390 91),Z5385,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 Z2345 46),(R (R Z7317 u54 54) u118 118),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z796,(R Z4556 u100 100),Z796,Z796⟩,⟨(R u91 Z1426 91),Z5530,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2450 46),Z7435,(R u46 Z2450 46),(R u46 Z2450 46)⟩⟩,⟨⟨(R Z192 u100 100),Z3776,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z930,(R Z4786 u8 8),Z930,Z930⟩,⟨(R u27 Z1560 27),Z5999,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2815⟩,⟨⟨(R u1 Z424 1),(R Z4032 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1127 85),(R Z5039 u124 124),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1773,(R (R Z6558 u54 54) u118 118),Z1773,Z1773⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z672 10),Z4288,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1249,Z5176,Z1249,Z1249⟩,⟨(R Z2058 u100 100),Z6932,(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z814,Z4628,Z814,Z814⟩,⟨Z1496,(R Z5668 u100 100),Z1496,Z1496⟩,⟨(R (R Z2563 u52 52) u54 54),(R (R Z7543 u54 54) u118 118),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R Z297 u69 69),Z3835,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z980 91),(R Z4826 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1606,(R (R Z6090 u54 54) u118 118),Z1606,Z1606⟩,Z2857⟩,⟨⟨(R u10 Z484 10),Z4093,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 Z1176 85),(R Z5085 u124 124),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6704 u54 54) u118 118),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u46 (R u10 Z689 10) 46),Z4356,(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,⟨(R u10 Z1324 10),Z5233,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u10 Z2126 10),(R (R Z6998 u54 54) u118 118),(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z830,(R Z4712 u124 124),Z830,Z830⟩,⟨Z1516,(R Z5770 u100 100),Z1516,Z1516⟩,⟨(R u116 Z2621 116),Z7733,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3875,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1021,(R (R Z4864 u8 8) u100 100),Z1021,Z1021⟩,⟨(R u128 Z1645 128),Z6302,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u116 Z2904 116)⟩,⟨⟨Z560,Z4156,Z560,Z560⟩,⟨Z1201,Z5104,Z1201,Z1201⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6782,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z3155⟩,⟨⟨(R u47 Z731 47),Z4424,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u27 Z1377 27),Z5338,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2253 108),(R (R Z7115 u54 54) u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3425⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z898,(R Z4753 u8 8),Z898,Z898⟩,⟨Z1540,(R Z5869 u124 124),Z1540,Z1540⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨⟨Z395,(R Z3979 u8 8),Z395,Z395⟩,⟨(R u85 Z1073 85),Z4906,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6456,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨(R Z1227 u8 8),Z5137,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1987 101),Z6854,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R Z3263 u111 111)⟩,⟨⟨Z771,Z4492,Z771,Z771⟩,⟨Z1394,Z5410,Z1394,Z1394⟩,⟨(R u46 (R Z2352 u45 45) 46),(R (R Z7350 u54 54) u118 118),(R u46 (R Z2352 u45 45) 46),(R u46 (R Z2352 u45 45) 46)⟩,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z801 u8 8),(R Z4572 u100 100),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1468 u21 21),(R (R Z5548 u100 100) u124 124),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u128 Z2481 128),(R (R Z7450 u54 54) u118 118),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3787,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z934,(R Z4793 u8 8),Z934,Z934⟩,⟨(R u27 Z1570 27),(R (R Z6019 u54 54) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2824⟩,⟨⟨(R Z455 u74 74),(R (R Z4040 u8 8) u124 124),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1135,Z5065,Z1135,Z1135⟩,⟨Z1788,Z6570,Z1788,Z1788⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z676 10),Z4308,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1253,Z5181,Z1253,Z1253⟩,⟨(R Z2062 u100 100),Z6937,(R Z2062 u100 100),(R Z2062 u100 100)⟩,Z3327⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3619,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z818,Z4656,Z818,Z818⟩,⟨Z1503,Z5678,Z1503,Z1503⟩,⟨(R u116 Z2571 116),Z7644,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3854,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z990,(R Z4831 u8 8),Z990,Z990⟩,⟨(R Z1628 u64 64),Z6122,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨(R u27 Z522 27),Z4108,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1181,Z5089,Z1181,Z1181⟩,⟨(R u37 Z1881 37),Z6719,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z700,Z4372,Z700,Z700⟩,⟨Z1348,(R Z5273 u100 100),Z1348,Z1348⟩,⟨(R u10 Z2137 10),Z7007,(R u10 Z2137 10),(R u10 Z2137 10)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u65 Z859 65),(R Z4728 u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1526,(R Z5808 u124 124),Z1526,Z1526⟩,⟨(R u116 Z2630 116),(R (R Z7766 u54 54) u118 118),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z383,Z3880,Z383,Z383⟩,⟨Z1027,(R Z4876 u8 8),Z1027,Z1027⟩,⟨Z1649,(R (R Z6338 u54 54) u118 118),Z1649,Z1649⟩,(R u57 Z2923 57)⟩,⟨⟨(R u10 Z576 10),Z4168,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1206,Z5111,Z1206,Z1206⟩,⟨Z1958,(R (R Z6790 u54 54) u118 118),Z1958,Z1958⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u47 Z737 47),Z4444,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u91 Z1381 91),(R Z5353 u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7129,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3437⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3743,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z906,(R Z4759 u8 8),Z906,Z906⟩,⟨Z1544,Z5958,Z1544,Z1544⟩,(R (R Z2722 u21 21) u54 54)⟩,⟨⟨Z399,(R Z3992 u8 8),Z399,Z399⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4927 u100 100),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1728,Z6485,Z1728,Z1728⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z643 u45 45),Z4240,(R Z643 u45 45),(R Z643 u45 45)⟩,⟨Z1234,(R Z5153 u100 100),Z1234,Z1234⟩,⟨(R u101 Z2000 101),Z6886,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 Z3298 128)⟩,⟨⟨(R Z775 u111 111),Z4508,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u27 Z1398 27),Z5442,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2389 47),Z7360,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3515,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z781,Z4528,Z781,Z781⟩,⟨(R u27 Z1403 27),Z5476,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 (R Z2406 u45 45) 47),Z7400,(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩⟩,⟨⟨Z178,Z3750,Z178,Z178⟩,⟨Z918,(R Z4766 u8 8),Z918,Z918⟩,⟨Z1549,Z5982,Z1549,Z1549⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z404,(R (R Z4009 u8 8) u100 100),Z404,Z404⟩,⟨Z1107,(R Z4981 u100 100),Z1107,Z1107⟩,⟨(R Z1759 u100 100),(R (R Z6523 u54 54) u118 118),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2949 57)⟩,⟨⟨Z660,Z4260,Z660,Z660⟩,⟨Z1240,Z5164,Z1240,Z1240⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6898 u54 54) u118 118),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z806,Z4596,Z806,Z806⟩,⟨Z1476,(R Z5585 u124 124),Z1476,Z1476⟩,⟨(R u57 Z2499 57),(R (R Z7486 u54 54) u118 118),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z272 u38 38),Z3824,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z951 27),(R (R Z4803 u8 8) u100 100),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u91 Z1586 91),Z6042,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2839⟩,⟨⟨(R u10 Z472 10),Z4064,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1156,Z5072,Z1156,Z1156⟩,⟨(R Z1815 u100 100),(R (R Z6618 u54 54) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z682 10),Z4328,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5188,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),Z6957,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z823,Z4676,Z823,Z823⟩,⟨Z1508,(R Z5708 u100 100),Z1508,Z1508⟩,⟨Z2587,(R (R Z7664 u54 54) u118 118),Z2587,Z2587⟩⟩,⟨⟨Z336,Z3862,Z336,Z336⟩,⟨Z1006,(R Z4836 u8 8),Z1006,Z1006⟩,⟨Z1634,(R (R Z6158 u54 54) u118 118),Z1634,Z1634⟩,(R u116 Z2891 116)⟩,⟨⟨(R u91 Z544 91),Z4128,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1187 85),Z5095,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1892 101),Z6739,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4392,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R Z1357 u74 74),Z5308,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u47 Z2181 47),Z7072,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z883,(R Z4739 u8 8),Z883,Z883⟩,⟨Z1532,(R Z5814 u124 124),Z1532,Z1532⟩,(R u116 Z2680 116)⟩,⟨⟨Z388,Z3886,Z388,Z388⟩,⟨Z1032,(R Z4887 u8 8),Z1032,Z1032⟩,⟨Z1659,Z6366,Z1659,Z1659⟩,(R u121 Z2931 121)⟩,⟨⟨(R u108 Z598 108),Z4192,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1216,Z5120,Z1216,Z1216⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z6826 u54 54) u118 118),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u47 Z3225 47)⟩,⟨⟨Z751,Z4464,Z751,Z751⟩,⟨(R u91 Z1387 91),(R Z5378 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z7296,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z789,(R Z4544 u124 124),Z789,Z789⟩,⟨(R u91 Z1422 91),Z5508,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 (R u46 Z2437 46) 47),Z7426,(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩⟩,⟨⟨(R Z189 u100 100),Z3757,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z925,(R Z4777 u8 8),Z925,Z925⟩,⟨(R u27 Z1554 27),Z5996,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2810⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4023 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1123 85),(R Z5014 u100 100),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1763,Z6538,Z1763,Z1763⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z669 u69 69),(R Z4276 u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1246,Z5173,Z1246,Z1246⟩,⟨Z2052,Z6921,Z2052,Z2052⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z4616,Z810,Z810⟩,⟨(R u85 Z1487 85),Z5618,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2551,(R (R Z7528 u54 54) u118 118),Z2551,Z2551⟩⟩,⟨⟨(R Z294 u69 69),Z3830,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z971 91),(R (R Z4816 u8 8) u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1596 91),Z6064,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2854⟩,⟨⟨(R u10 Z480 10),Z4080,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1170 u21 21),(R Z5078 u100 100),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1825,(R (R Z6701 u54 54) u118 118),Z1825,Z1825⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u46 Z686 46),Z4344,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1307,Z5192,Z1307,Z1307⟩,⟨Z2117,Z6983,Z2117,Z2117⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z827,Z4692,Z827,Z827⟩,⟨Z1512,(R Z5713 u100 100),Z1512,Z1512⟩,⟨(R Z2616 u52 52),(R (R Z7702 u54 54) u118 118),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z348 u69 69),Z3868,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1014 u52 52),(R Z4853 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1641 128),Z6258,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2895⟩,⟨⟨(R u91 Z554 91),Z4144,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1193,Z5100,Z1193,Z1193⟩,⟨(R u101 Z1898 101),Z6770,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z726,Z4408,Z726,Z726⟩,⟨(R u27 Z1371 27),Z5318,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2205 108),(R (R Z7092 u54 54) u118 118),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z892,(R Z4749 u8 8),Z892,Z892⟩,⟨Z1537,(R Z5847 u124 124),Z1537,Z1537⟩,(R u116 (R Z2696 u100 100) 116)⟩,⟨⟨Z392,(R Z3934 u100 100),Z392,Z392⟩,⟨Z1036,(R Z4896 u8 8),Z1036,Z1036⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6453,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u108 Z610 108),Z4208,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1224 u8 8),Z5134,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6840,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u128 Z3241 128)⟩,⟨⟨Z758,Z4480,Z758,Z758⟩,⟨(R u91 Z1391 91),Z5388,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2348 46),Z7333,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z798 u8 8),(R Z4560 u100 100),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1428 91),(R Z5532 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7441 u54 54) u118 118),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R Z193 u100 100),Z3780,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z931,(R Z4787 u8 8),Z931,Z931⟩,⟨(R u27 Z1564 27),Z6000,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2817⟩,⟨⟨(R u65 Z443 65),(R Z4033 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1129 85),Z5058,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1775,(R (R Z6559 u54 54) u118 118),Z1775,Z1775⟩,(R u121 Z2978 121)⟩,⟨⟨Z673,Z4292,Z673,Z673⟩,⟨Z1250,Z5177,Z1250,Z1250⟩,⟨(R Z2059 u100 100),Z6934,(R Z2059 u100 100),(R Z2059 u100 100)⟩,Z3317⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3615,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z815,(R Z4640 u124 124),Z815,Z815⟩,⟨Z1500,(R Z5670 u100 100),Z1500,Z1500⟩,⟨(R (R Z2564 u52 52) u54 54),(R (R Z7564 u54 54) u118 118),(R (R Z2564 u52 52) u54 54),(R (R Z2564 u52 52) u54 54)⟩⟩,⟨⟨(R Z298 u69 69),Z3837,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z982 91),(R Z4827 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1614,(R (R Z6091 u54 54) u118 118),Z1614,Z1614⟩,Z2858⟩,⟨⟨(R u10 Z485 10),Z4095,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1177 85),Z5086,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6713,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3105⟩,⟨⟨(R u46 (R u10 Z690 10) 46),(R Z4360 u124 124),(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,⟨Z1329,(R Z5237 u100 100),Z1329,Z1329⟩,⟨(R u46 Z2134 46),Z6999,(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u1 Z833 1),Z4716,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1518,(R (R Z5783 u100 100) u124 124),Z1518,Z1518⟩,⟨(R u116 Z2623 116),(R (R Z7738 u54 54) u118 118),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z380,Z3876,Z380,Z380⟩,⟨(R u116 Z1022 116),(R (R Z4867 u8 8) u100 100),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1646,Z6304,Z1646,Z1646⟩,(R u128 Z2905 128)⟩,⟨⟨Z565,Z4160,Z565,Z565⟩,⟨Z1202,(R Z5105 u100 100),Z1202,Z1202⟩,⟨(R u101 Z1932 101),Z6783,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z3158⟩,⟨⟨(R u47 Z733 47),Z4428,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u91 Z1378 91),Z5341,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2256 108),Z7116,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3432⟩⟩,⟨⟨⟨Z149,Z3718,Z149,Z149⟩,⟨Z901,(R Z4755 u8 8),Z901,Z901⟩,⟨Z1541,Z5871,Z1541,Z1541⟩,Z2700⟩,⟨⟨Z396,(R Z3980 u8 8),Z396,Z396⟩,⟨(R u85 Z1079 85),Z4908,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6458,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z621,Z4228,Z621,Z621⟩,⟨Z1230,(R Z5138 u100 100),Z1230,Z1230⟩,⟨(R u101 Z1988 101),(R (R Z6860 u54 54) u118 118),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 Z3292 128)⟩,⟨⟨(R Z772 u111 111),Z4496,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u27 Z1395 27),Z5417,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z7353,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z802 u8 8),(R Z4576 u100 100),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1469 u21 21),(R Z5556 u124 124),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2488,Z7451,Z2488,Z2488⟩⟩,⟨⟨Z247,Z3792,Z247,Z247⟩,⟨Z935,(R Z4795 u8 8),Z935,Z935⟩,⟨(R u27 Z1571 27),(R (R Z6020 u54 54) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2825⟩,⟨⟨(R u10 Z462 10),(R Z4044 u8 8),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1138,Z5066,Z1138,Z1138⟩,⟨Z1791,Z6572,Z1791,Z1791⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z677 10),Z4312,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5182,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2063 u100 100),Z6938,(R Z2063 u100 100),(R Z2063 u100 100)⟩,Z3337⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3620,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z819,Z4660,Z819,Z819⟩,⟨Z1504,Z5700,Z1504,Z1504⟩,⟨Z2577,(R (R Z7649 u54 54) u118 118),Z2577,Z2577⟩⟩,⟨⟨(R Z324 u8 8),Z3858,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z995,(R Z4832 u8 8),Z995,Z995⟩,⟨(R Z1629 u64 64),Z6130,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨(R u27 Z524 27),(R Z4112 u124 124),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1182,Z5090,Z1182,Z1182⟩,⟨(R (R (R u37 Z1888 37) u38 38) u45 45),Z6721,(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R (R u37 Z1888 37) u38 38) u45 45)⟩,(R u57 Z3116 57)⟩,⟨⟨Z705,Z4376,Z705,Z705⟩,⟨Z1351,Z5281,Z1351,Z1351⟩,⟨(R u108 Z2145 108),(R (R Z7013 u54 54) u118 118),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4732,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1527,Z5809,Z1527,Z1527⟩,⟨Z2639,(R (R Z7773 u54 54) u118 118),Z2639,Z2639⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨(R u116 Z1028 116),(R Z4879 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1650 128),(R (R Z6339 u54 54) u118 118),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u10 Z577 10),Z4176,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1208,(R Z5112 u124 124),Z1208,Z1208⟩,⟨(R u37 Z1959 37),Z6791,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 Z3188 128)⟩,⟨⟨Z738,Z4448,Z738,Z738⟩,⟨(R u91 Z1382 91),Z5354,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R Z7134 u54 54) u118 118),(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,Z3439⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3745,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z908,(R Z4761 u8 8),Z908,Z908⟩,⟨Z1545,Z5966,Z1545,Z1545⟩,(R u101 Z2738 101)⟩,⟨⟨Z400,(R Z3996 u8 8),Z400,Z400⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4945,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1734 u38 38),Z6488,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨Z647,(R Z4244 u124 124),Z647,Z647⟩,⟨Z1235,Z5158,Z1235,Z1235⟩,⟨Z2011,Z6887,Z2011,Z2011⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z776 u111 111),Z4512,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u27 Z1399 27),Z5445,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2392 47),(R (R Z7367 u54 54) u118 118),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37515 ok37515)
