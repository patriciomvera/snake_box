import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s43028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047716080) (lf 1062957275205369892) (lf 57349)) (node (lf 103914654638221) (lf 1026927929504596020) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094124059) (lf 1112473779751305228) (lf 4094124059) (lf 4094124059)) (node (lf 745499) (lf 7231862342004387381256) (lf 745499) (lf 745499))) (node (node (lf 9740205152082650513412) (lf 3391797) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11208532131) (lf 702645114417414168) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 846775146168942612) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455))) (node (node (lf 97317584773257) (lf 3162479) (lf 97317584773257) (lf 97317584773257)) (node (lf 876579) (lf 6198817663272125448220) (lf 876579) (lf 876579)) (node (lf 13490512069) (lf 1112519960582537248) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485231) (lf 7231970431693979353102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31338296188949) (lf 1080971123154092056) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466419) (lf 9371846805035894243374) (lf 1466419) (lf 1466419)) (node (lf 1071971074416623758) (lf 1112503470458011718) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980549813) (lf 7674584209669826576410) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597579) (lf 3211529) (lf 8781532981377116962864) (lf 1597579)) (node (lf 2080563215) (lf 900827140743299136) (lf 2080563215) (lf 2080563215)) (node (lf 4094124085) (lf 1112497969007476748) (lf 4094124085) (lf 4094124085)) (node (lf 6510305367) (lf 7305793433487435923464) (lf 6510305367) (lf 6510305367))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229436549) (lf 837756401773658142) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171361) (lf 806232304564568090) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175128745) (lf 7674728317161321299980) (lf 16175128745) (lf 16175128745))) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 6862999529118679597084) (lf 7449485359) (lf 7449485359)) (node (lf 14027399305) (lf 1071946878650048548) (lf 14027399305) (lf 14027399305)) (node (lf 1974511) (lf 6936669407425293664276) (lf 1974511) (lf 1974511))) (node (node (lf 12416393365) (lf 1035935127148740636) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447573) (lf 1144024264971583560) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 5682227753418909384712) (lf 5839167571) (lf 5839167571)) (node (lf 8389615675) (lf 1062957274534281242) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3358995) (lf 1071986466303623228) (lf 9463472261)) (node (lf 18144022470681) (lf 1135017070347386952) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472891) (lf 738668407637180430) (lf 139101174472891) (lf 139101174472891)) (node (lf 193520556703776) (lf 7305550241306580729868) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 918820095354028164) (lf 3342667) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11745419399) (lf 95667176276014) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 936847139119169562) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 1062930885449515022) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 3473791) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855780697969049742) (lf 8486285987109820284958) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925315) (lf 129754386006064) (lf 1925315) (lf 1925315)) (node (lf 1007733) (lf 1062939681945321492) (lf 1007733) (lf 1007733))) (node (node (lf 102815008792731) (lf 1135014319085289502) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 1112473779482869768) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 7674485120582419595272) (lf 14295916741) (lf 14295916741)) (node (lf 208915598884980) (lf 7305703374689027883040) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 2617368583) (lf 3178785) (lf 2617368583) (lf 2617368583)) (node (lf 106113677910169) (lf 138551552344160) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 1071955127135223822) (lf 4362592287) (lf 4362592287)) (node (lf 15369789637) (lf 7231817308207136849932) (lf 15369789637) (lf 15369789637))) (node (node (lf 79724190736521) (lf 3318163) (lf 79724190736521) (lf 79724190736521)) (node (lf 11342766217) (lf 1135017066924834888) (lf 11342766217) (lf 11342766217)) (node (lf 98530627489893313900199942) (lf 846764698862321696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574827) (lf 7674566188674247294990) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1677910035) (lf 116561319952468) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446953) (lf 7822257249148155150376) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465223) (lf 1112503469786923068) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1062958373643272212) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477269) (lf 878304193596047406) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825639449) (lf 891811141637423112) (lf 3825639449) (lf 3825639449)) (node (lf 14430134423) (lf 6936669400828223897608) (lf 14430134423) (lf 14430134423)) (node (lf 16980484285) (lf 1062963872006799392) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 548883) (lf 17047617728) (lf 8781541981979301953572) (lf 548883)) (node (lf 10537312397) (lf 1135014320561684532) (lf 10537312397) (lf 10537312397)) (node (lf 105016045559963) (lf 806234502648332300) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794203) (lf 8781388844198808289288) (lf 1794203) (lf 1794203))) (node (node (lf 84122371432583) (lf 3359031) (lf 84122371432583) (lf 84122371432583)) (node (lf 1351717) (lf 1080947483117223960) (lf 1351717) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 891811142442729492) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13208400238163494748198) (lf 6936768482219049484300) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 6493974569610265067656) (lf 3342703) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 499761) (lf 7084261378811794538524) (lf 499761) (lf 499761)) (node (lf 14027399367) (lf 846775147242684452) (lf 14027399367) (lf 14027399367)) (node (lf 8855513644349823500462) (lf 8781496933888400261134) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330428900450345598984) (lf 756690508633669660) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417811) (lf 1135002771931267118) (lf 417811) (lf 417811)) (node (lf 1513262256791076936) (lf 1071965574978715718) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 991351) (lf 7231916395095520575514) (lf 991351) (lf 991351)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 1062963873080541232) (lf 7158066364012550996100)) (node (lf 105014166282395) (lf 1035935129564659776) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389107771) (lf 129754385711116) (lf 8389107771) (lf 8389107771)) (node (lf 6510272543) (lf 7674737322161552801800) (lf 6510272543) (lf 6510272543))) (node (node (lf 7379454317793767399556) (lf 3293509) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8412526037914533249156) (lf 1080950781652107294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559201) (lf 1112479278249050138) (lf 12953559201) (lf 12953559201)) (node (lf 15369576617) (lf 1062958373106401292) (lf 15369576617) (lf 15369576617))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154436111) (lf 954848890963263516) (lf 3154436111) (lf 3154436111)) (node (lf 876635) (lf 846775148047990832) (lf 876635) (lf 876635)) (node (lf 16175194289) (lf 6051252713483388846100) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393353) (lf 878294296917508126) (lf 12416393353) (lf 12416393353)) (node (lf 134702859460773) (lf 135800692301860) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698586323) (lf 6936606350433440595976) (lf 14698586323) (lf 14698586323)) (node (lf 8255266875) (lf 1062963871604146202) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 1062963874422718532) (lf 10000375941)) (node (lf 53330676293663) (lf 116561319755860) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138589) (lf 1112485874513608718) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772459235) (lf 6051198665889813790732) (lf 15772459235) (lf 15772459235))) (node (node (lf 1216014783430647814) (lf 3260753) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1384489) (lf 900818891184865332) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 1071941381091909658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846282987) (lf 6493947546356924235790) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516339658901) (lf 107212853870620) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715618958) (lf 6862999530218191224862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8634058124478226382986) (lf 1071955129416925232) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2023669) (lf 7305703368091958116372) (lf 2023669) (lf 2023669))) (node (node (lf 8043492070650799079562) (lf 878304193193394216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564851) (lf 806234502379896840) (lf 1564851) (lf 1564851)) (node (lf 1745045) (lf 5903624711100845686792) (lf 1745045) (lf 1745045)) (node (lf 1711436586065756220) (lf 7231970441589584003104) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 11208302727) (lf 11208302727)) (node (lf 106113677893777) (lf 1135032463510175844) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523341883) (lf 1112473780288176148) (lf 8523341883) (lf 8523341883)) (node (lf 125909316706469) (lf 8781343810401557757964) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 88520417992841) (lf 3375461) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716168319113) (lf 131951059927136) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489772093634) (lf 891800691847618592) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 69826572574767) (lf 6936714440123032567822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671562903) (lf 125357412974692) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783057) (lf 8412670153098246389800) (lf 106114751783057) (lf 106114751783057)) (node (lf 647239) (lf 135805525262396) (lf 647239) (lf 647239)) (node (lf 8389599349) (lf 1071986463619268628) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223397517) (lf 1035935128356700206) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705081) (lf 129754385678344) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 1062934183581794312) (lf 14430150809) (lf 14430150809)) (node (lf 16980549821) (lf 7231916400593078714404) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 7231970450385677025328) (lf 1204357)) (node (lf 1302559) (lf 954870335869190202) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1112485874379390988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980287645) (lf 7674638242969750470664) (lf 16980287645) (lf 16980287645))) (node (node (lf 110511187370119) (lf 3359035) (lf 110511187370119) (lf 110511187370119)) (node (lf 3557105701) (lf 810733704497758236) (lf 3557105701) (lf 3557105701)) (node (lf 11806208975238511067168) (lf 129752304607252) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040911015) (lf 1062946278478315532) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252850312) (lf 3482023) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 499725) (lf 9297870667660967264284) (lf 499725) (lf 499725)) (node (lf 13490512009) (lf 891802890870874148) (lf 13490512009) (lf 13490512009)) (node (lf 62129856716849) (lf 8781532962685419290638) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954929289) (lf 878304192388087836) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 864790090944610356) (lf 1466515) (lf 1466515)) (node (lf 132505178595473) (lf 129756331696208) (lf 132505178595473) (lf 132505178595473)) (node (lf 2089207) (lf 8781442897289941483546) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 7674728343549600366652) (lf 2483101701)) (node (lf 105014032031887) (lf 1144021520621748288) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 1071955127001006092) (lf 68723839311925) (lf 68723839311925)) (node (lf 8523571231) (lf 8781587002582412951560) (lf 8523571231) (lf 8523571231))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 3154452519) (lf 864783497096069160) (lf 3154452519) (lf 3154452519)) (node (lf 12953460897) (lf 846761396367941658) (lf 12953460897) (lf 12953460897)) (node (lf 1080990369708572840) (lf 1071986463082397708) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 46731190509587) (lf 3375485) (lf 46731190509587) (lf 46731190509587)) (node (lf 61027123585039) (lf 9371909845535072895004) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794253) (lf 1112496871911751728) (lf 1794253) (lf 1794253)) (node (lf 16175177905) (lf 7674566191972782178324) (lf 16175177905) (lf 16175177905))) (node (node (lf 32437673631771) (lf 878307491057238046) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759956) (lf 806221308240166920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8043744303020015894674) (lf 1062926487000285192) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980598971) (lf 6936714450018637217824) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221666949) (lf 3473689) (lf 8781587036667273412678) (lf 13221666949)) (node (lf 53330676293657) (lf 1035945575126450262) (lf 53330676293657) (lf 53330676293657)) (node (lf 864795044787683484) (lf 882803942785318926) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 8634112179769926238370) (lf 7305577262904345001996) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 96217938927759) (lf 3391829) (lf 96217938927759) (lf 96217938927759)) (node (lf 31338833158153) (lf 864793392700719162) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 806234503990509600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298240007368016167116) (lf 7674539167076483022862) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136348821) (lf 107214061830190) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477615) (lf 8855337962174994251806) (lf 4362477615) (lf 4362477615)) (node (lf 14027432077) (lf 882808889044140092) (lf 14027432077) (lf 14027432077)) (node (lf 2007219) (lf 7231970434992514236436) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 107213658783784) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 792708309194244104) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 7231790284410349322248) (lf 16443416773) (lf 16443416773)) (node (lf 16980598973) (lf 8781496943784004911136) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13355835527) (lf 3457321) (lf 13355835527) (lf 13355835527)) (node (lf 864779649745649816) (lf 1144040762276560998) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 738671706172063764) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 7231844329804901122060) (lf 16443547845) (lf 16443547845))) (node (node (lf 114909770817679) (lf 3506533) (lf 114909770817679) (lf 114909770817679)) (node (lf 12416589993) (lf 1080989264559079524) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 936847139521822752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110621361578709332567834702) (lf 1062939681542668302) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429642899) (lf 138551552508028) (lf 14429642899) (lf 14429642899)) (node (lf 132503030800529) (lf 9298185926231953539112) (lf 132503030800529) (lf 132503030800529)) (node (lf 647183) (lf 1112497972765573188) (lf 647183) (lf 647183)) (node (lf 8389566565) (lf 7231844337501482516506) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186389) (lf 1144021519413788718) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 1112519958971924488) (lf 12953526453) (lf 12953526453)) (node (lf 117661972889752) (lf 6936696422425988169736) (lf 117661972889752) (lf 117661972889752)) (node (lf 17114816751) (lf 8781442902787499622436) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8781496952580097933360) (lf 1204359)) (node (lf 2214846487) (lf 1080971125435793466) (lf 2214846487) (lf 2214846487)) (node (lf 35738222026805) (lf 1112492471449255948) (lf 35738222026805) (lf 35738222026805)) (node (lf 138553096568988) (lf 7305757404690416893960) (lf 138553096568988) (lf 138553096568988))) (node (node (lf 92919001391241) (lf 3440961) (lf 92919001391241) (lf 92919001391241)) (node (lf 88255274414891845003001860) (lf 1080949682140479516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691323553) (lf 1071938082557026324) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 7674692288364302270476) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 3473779) (lf 1812127763) (lf 1812127763)) (node (lf 4093943821) (lf 7895963154052764991516) (lf 4093943821) (lf 4093943821)) (node (lf 13490495625) (lf 129753378349092) (lf 13490495625) (lf 13490495625)) (node (lf 202317723467824) (lf 1062963870798839822) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 101715631349909) (lf 954848892238331932) (lf 101715631349909) (lf 101715631349909)) (node (lf 93091568025198314593337380) (lf 102262635233338) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855378520966094717072) (lf 1112519963803762768) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1693419988264583224) (lf 1062952876487704602) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 1062958376327626812) (lf 4630618117)) (node (lf 855771900802187406) (lf 1026930679290298440) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4094074909) (lf 806229005224329230) (lf 4094074909) (lf 4094074909)) (node (lf 12913288357932333383710) (lf 6051171644292049518604) (lf 12913288357932333383710) (lf 12913288357932333383710))) (node (node (lf 702640716170477700) (lf 3195211) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745435815) (lf 837765197866680366) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 1112496870435356698) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 6936642382528994508814) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458762415) (lf 6862945487022662680606) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794255) (lf 936845484885434416) (lf 1794255) (lf 1794255)) (node (lf 1974481) (lf 6936714443421567451156) (lf 1974481) (lf 1974481))) (node (node (lf 10404369013426501156891) (lf 107212987695134) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 466983) (lf 666607515064238088) (lf 466983) (lf 466983)) (node (lf 1531287650685304852) (lf 6493893499862860808200) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16846250171) (lf 1062939682750627872) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1543577607) (lf 3195163) (lf 1543577607) (lf 1543577607)) (node (lf 10625756967207516209176) (lf 125357412614240) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1135011022429913244) (lf 1112503466699915278) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1603345245797105732) (lf 5903651734897633214476) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7600770206283894702214) (lf 3539287) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318121824421) (lf 1135012668878323776) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 792721503333777440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135037413930598604) (lf 6493974567954688507918) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230218758660702340) (lf 107214867136570) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446959) (lf 1026907584512950302) (lf 62126769446959) (lf 62126769446959)) (node (lf 1941709) (lf 1112497972228702268) (lf 1941709) (lf 1941709)) (node (lf 2056419) (lf 8781496937186935144468) (lf 2056419) (lf 2056419))) (node (node (lf 15944730714125) (lf 107213658980392) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023575) (lf 846751504722788360) (lf 2023575) (lf 2023575)) (node (lf 5839151175) (lf 8781316786604770230280) (lf 5839151175) (lf 5839151175)) (node (lf 16980549869) (lf 8781532972581023940640) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1122313) (lf 3244331) (lf 1122313) (lf 1122313)) (node (lf 1335331) (lf 1144046259834699888) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 806241100255068180) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 8781370831999322030092) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 114908697043081) (lf 3424615) (lf 114908697043081) (lf 114908697043081)) (node (lf 385059) (lf 6862891440528599253016) (lf 385059) (lf 385059)) (node (lf 44535120453641) (lf 129753110470688) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361574202983892762670) (lf 7305703364793423233038) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1253401) (lf 900827138058944536) (lf 1253401) (lf 1253401)) (node (lf 1080961229026295952) (lf 7379562416274619760686) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448463) (lf 135805525327940) (lf 14027448463) (lf 14027448463)) (node (lf 7852564533) (lf 6493992588950267789338) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684861595) (lf 900827139937992756) (lf 12684861595) (lf 12684861595)) (node (lf 12953526425) (lf 1112467182681440268) (lf 12953526425) (lf 12953526425)) (node (lf 14228717720) (lf 1062937482116726792) (lf 14228717720) (lf 14228717720)) (node (lf 17114833137) (lf 1062952877158793252) (lf 17114833137) (lf 17114833137)))))) (node (node (node (node (node (lf 155653) (lf 139654890127552) (lf 8781532974780047196196) (lf 155653)) (node (lf 10805813389) (lf 1035935128759353396) (lf 10805813389) (lf 10805813389)) (node (lf 4228341787) (lf 806232303625043980) (lf 4228341787) (lf 4228341787)) (node (lf 8255135771) (lf 7305649318299359805448) (lf 8255135771) (lf 8255135771))) (node (node (lf 79791760605869319544422404) (lf 3424565) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15235063971) (lf 711652313672171544) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 882803943187972116) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 7674584201973245181964) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 114909770817673) (lf 3211631) (lf 114909770817673) (lf 114909770817673)) (node (lf 876603) (lf 6420178592157042720796) (lf 876603) (lf 876603)) (node (lf 13490512069) (lf 792723697793630244) (lf 13490512069) (lf 13490512069)) (node (lf 140203773452463) (lf 7305757407988951777294) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31337759285257) (lf 107212585238552) (lf 31337759285257) (lf 31337759285257)) (node (lf 434227) (lf 9371900848231422787630) (lf 434227) (lf 434227)) (node (lf 1712209) (lf 129755661099078) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 1062939682347974682) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 3227913) (lf 7674737344151785357360) (lf 1335443)) (node (lf 4228112399) (lf 954870336271843392) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504349) (lf 936847138179645452) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523620443) (lf 7674728314962298044424) (lf 8523620443) (lf 8523620443))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 810740302977712260) (lf 900806796556959774) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953559225) (lf 1112477079225761818) (lf 12953559225) (lf 12953559225)) (node (lf 15503794345) (lf 1062957273594757132) (lf 15503794345) (lf 15503794345))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 26941189316623) (lf 7084360458003596869660) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646729) (lf 1071955128611618852) (lf 1646729) (lf 1646729)) (node (lf 16175194321) (lf 7231817312605183361044) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715631349897) (lf 85771236081692) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973625493) (lf 1144030862041350228) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107603027) (lf 5903588682303826657288) (lf 6107603027) (lf 6107603027)) (node (lf 8523833451) (lf 8781532969282489057306) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 7674737355146901635140) (lf 10000343173)) (node (lf 53328528793629) (lf 1144024269602144328) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665309) (lf 806234502782550030) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 7674485122781442850828) (lf 6913040483) (lf 6913040483))) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 15503581351) (lf 1135002773273673774) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 1112503467505221658) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726115) (lf 8781316789903305113614) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371656237060) (lf 3539327) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1071961176731410598) (lf 8855220868584682405918) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925339) (lf 129754184212528) (lf 1925339) (lf 1925339)) (node (lf 1007715) (lf 8781388850795878055956) (lf 1007715) (lf 1007715))) (node (node (lf 102815008776339) (lf 1144021518340046878) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 806232303356608520) (lf 1515687) (lf 1515687)) (node (lf 14295916693) (lf 1062927586511929352) (lf 14295916693) (lf 14295916693)) (node (lf 1711436586065756220) (lf 7674638256163890004000) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 4764852231) (lf 3211553) (lf 4764852231) (lf 4764852231)) (node (lf 106113677910161) (lf 139651063988320) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523358271) (lf 1112519959374577678) (lf 8523358271) (lf 8523358271)) (node (lf 15369789605) (lf 7305604284502109274124) (lf 15369789605) (lf 15369789605))) (node (node (lf 88520417992845) (lf 3342687) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716705222821) (lf 117657408634966) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217785703672605851654) (lf 1112492472791433248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929839) (lf 1062937482519379982) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2080579607) (lf 117660831580246) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 837761896110571560) (lf 106114751783081) (lf 106114751783081)) (node (lf 663631) (lf 129754989035571) (lf 663631) (lf 663631)) (node (lf 1728691) (lf 8781541973183208931348) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 878307492130979886) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639541) (lf 1112497968739041288) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 7231817306008113594376) (lf 14430036119) (lf 14430036119)) (node (lf 2072765) (lf 8781587015776552484896) (lf 2072765) (lf 2072765))))) (node (node (node (node (lf 9518817198302440767492) (lf 16913400000) (lf 1062963872275234852) (lf 9518817198302440767492)) (node (lf 12684861589) (lf 1144021519816441908) (lf 12684861589) (lf 12684861589)) (node (lf 138001394393243) (lf 738667312688955404) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 6936768480020026228744) (lf 14698569883) (lf 14698569883))) (node (node (lf 92918464454791) (lf 3424567) (lf 92918464454791) (lf 92918464454791)) (node (lf 2751766563) (lf 711654512695427100) (lf 2751766563) (lf 2751766563)) (node (lf 11806208975238779568176) (lf 936830091722645524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911075) (lf 7231916387398939181068) (lf 16040911075) (lf 16040911075))) (node (node (lf 7674566190327676371080) (lf 3375473) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 401421) (lf 7895918118056491204636) (lf 401421) (lf 401421)) (node (lf 114912455614601) (lf 846766897885577252) (lf 114912455614601) (lf 114912455614601)) (node (lf 9372026984762365821102) (lf 7305793436785970806798) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88520954929301) (lf 878294296783290396) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482931) (lf 9371972905825460846638) (lf 1482931) (lf 1482931)) (node (lf 1513271052884099144) (lf 1112519963132674118) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1040503) (lf 7305703371390492999706) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1089541) (lf 3195149) (lf 8781587024572645507120) (lf 1089541)) (node (lf 88521357582479) (lf 1080971125838446656) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 129751768293388) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620383) (lf 1062958372837965832) (lf 8523620383) (lf 8523620383))) (node (node (lf 1155211) (lf 3342661) (lf 1155211) (lf 1155211)) (node (lf 1026919682161262724) (lf 1144001176435408926) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115288670369) (lf 792718200235491354) (lf 106115288670369) (lf 106115288670369)) (node (lf 16174882985) (lf 8781541968785162420236) (lf 16174882985) (lf 16174882985))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 4228243471) (lf 9298113862040845713436) (lf 4228243471) (lf 4228243471)) (node (lf 1486246157188972610) (lf 846773494955343920) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507191877809) (lf 6493974571253223391252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6789122479188201341064) (lf 878297595452440606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702322458773) (lf 135801497608240) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 17114833147) (lf 8781587012478017601562) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 8781587035567761784900) (lf 11074117765)) (node (lf 35736342732825) (lf 1135023667417153620) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472885) (lf 846754799298174990) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 6493920523659648335884) (lf 15369789603) (lf 15369789603))) (node (node (lf 1216014783430770703) (lf 3293521) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 22542605918217) (lf 98965710962740) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 1071955127940530202) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 6936669404126758780942) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525703317) (lf 86871083409438) (lf 117108525703317) (lf 117108525703317)) (node (lf 1071961176664227982) (lf 7379508364282998194206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432133) (lf 1112519961656279088) (lf 14027432133) (lf 14027432133)) (node (lf 2056437) (lf 7674638249566820237332) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 878307491728326696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466535) (lf 1112479277041090568) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 6051198663690790535176) (lf 16443416773) (lf 16443416773)) (node (lf 208915598835772) (lf 7305757417884556427296) (lf 208915598835772) (lf 208915598835772)))) (node (node (node (lf 13355786375) (lf 3375401) (lf 13355786375) (lf 13355786375)) (node (lf 106113677861009) (lf 1144039662764933220) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228243487) (lf 720657307662549012) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 6051252709085342334988) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 3391845) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524453) (lf 9664659552) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 891811143248035872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61030076833839) (lf 7231862345302922264590) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10268893319) (lf 126456924602470) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607919) (lf 9298113868637915480104) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731143) (lf 1071960072789655603) (lf 7449731143) (lf 7449731143)) (node (lf 8121131109) (lf 6051252716781923729434) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914654638235) (lf 1080971124630487086) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825541145) (lf 135805524836360) (lf 3825541145) (lf 3825541145)) (node (lf 14430052505) (lf 8781343808202534502408) (lf 14430052505) (lf 14430052505)) (node (lf 16980484285) (lf 7305703376888051138596) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 7305757426680649449520) (lf 1335429)) (node (lf 18144022454287) (lf 107214866743354) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126003273486450842) (lf 846753699786547212) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980222109) (lf 1062946278209880072) (lf 16980222109) (lf 16980222109))) (node (node (lf 110512261111943) (lf 3350935) (lf 110512261111943) (lf 110512261111943)) (node (lf 6778331173) (lf 837755302262030364) (lf 6778331173) (lf 6778331173)) (node (lf 11806208974138999439392) (lf 129754385776660) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15503777959) (lf 8781442889593360089100) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252833928) (lf 3539313) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094042149) (lf 9371657643955939688476) (lf 4094042149) (lf 4094042149)) (node (lf 14027399365) (lf 891811143516471332) (lf 14027399365) (lf 14027399365)) (node (lf 202317723713616) (lf 7674737325460087685134) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805780631) (lf 878307490923020316) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 8855337974269622157364) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 135805525426256) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023655) (lf 7231970438291049119770) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 1062957276815982652) (lf 4630585349)) (node (lf 7010483411371519295630) (lf 954873085252239432) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362575901) (lf 1112519959240359948) (lf 4362575901) (lf 4362575901)) (node (lf 8523538463) (lf 1071986462813962248) (lf 8523538463) (lf 8523538463))) (node (node (lf 1946263557) (lf 3342663) (lf 1946263557) (lf 1946263557)) (node (lf 6912548903) (lf 900812294115098664) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 846775146571595802) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 126459139653800) (lf 5682263785514463297550) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524477583) (lf 85769960816668) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925325) (lf 891809487940640816) (lf 1925325) (lf 1925325)) (node (lf 16175177937) (lf 1062937482922033172) (lf 16175177937) (lf 16175177937))) (node (node (lf 50029859676187) (lf 900827138461597726) (lf 50029859676187) (lf 50029859676187)) (node (lf 9002839869819446395028) (lf 1112466082901360648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 8781280757807751200776) (lf 1744981) (lf 1744981)) (node (lf 17114816747) (lf 7231862355198526914592) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221798021) (lf 3490073) (lf 1071986466974711878) (lf 13221798021)) (node (lf 10625612834976808796184) (lf 117660831383638) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1135012671898730676) (lf 891811142040076302) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069))) (node (node (lf 113810124972175) (lf 3473749) (lf 113810124972175) (lf 113810124972175)) (node (lf 10920724719606218145828) (lf 900822189719748666) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7822338331541218279556) (lf 1112479278651703328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1135039063399416036) (lf 1062934183984447502) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 6641530511650192507012) (lf 98965711314996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703087) (lf 900806794946347038) (lf 7583703087) (lf 7583703087)) (node (lf 1679557) (lf 1112496872717058108) (lf 1679557) (lf 1679557)) (node (lf 2056439) (lf 7305757411287486660628) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236565) (lf 1026927928699289640) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023615) (lf 1112485874110955528) (lf 2023615) (lf 2023615)) (node (lf 14295802005) (lf 7305577260705321746440) (lf 14295802005) (lf 14295802005)) (node (lf 16980599021) (lf 7305793446681575456800) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13355901063) (lf 3506473) (lf 13355901063) (lf 13355901063)) (node (lf 864779649745649808) (lf 131950724448368) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575583) (lf 806234503185203220) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 7305631306099873546252) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 3539301) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879653513) (lf 1144039659342381156) (lf 11879653513) (lf 11879653513)) (node (lf 1646665) (lf 1112503467907874848) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 8781388847497343172622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546503) (lf 139651064135806) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607889) (lf 1144006672785539112) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449731087) (lf 936856486645727300) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 7305631313796454940698) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361557) (lf 878304193998700596) (lf 10537361557) (lf 10537361557)) (node (lf 12416622761) (lf 639588116323221516) (lf 12416622761) (lf 12416622761)) (node (lf 14363033752) (lf 7231844327605877866504) (lf 14363033752) (lf 14363033752)) (node (lf 17114816703) (lf 7231970443788607258660) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 7305793455477668479024) (lf 1335431)) (node (lf 2214846479) (lf 107214866939962) (lf 2214846479) (lf 2214846479)) (node (lf 4362575931) (lf 882803942651101196) (lf 4362575931) (lf 4362575931)) (node (lf 138553096503452) (lf 7674692286165279014920) (lf 138553096503452) (lf 138553096503452))) (node (node (lf 110511187435657) (lf 3506497) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517145063587) (lf 85771571626012) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575601) (lf 1071955127537877012) (lf 12953575601) (lf 12953575601)) (node (lf 16175128805) (lf 1062952875548180492) (lf 16175128805) (lf 16175128805))) (node (node (lf 5570256915) (lf 3506547) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 756690505747988508) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 129754385907748) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 8781587005880947834894) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805780629) (lf 954870333855924252) (lf 10805780629) (lf 10805780629)) (node (lf 93091568025198314593337364) (lf 1135009369001033786) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823360118928) (lf 130857722298419) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 206716307161144) (lf 8781496940485470027802) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 2483200005) (lf 3260687) (lf 8781541995173441486908) (lf 2483200005)) (node (lf 855771900802154638) (lf 1035937878545055816) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8389107765) (lf 1112473779885522958) (lf 8389107765) (lf 8389107765)) (node (lf 12913288357932064948254) (lf 6493893502061884063756) (lf 12913288357932064948254) (lf 12913288357932064948254))) (node (node (lf 7526974222789667537028) (lf 3244363) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11342766215) (lf 864786795630952494) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 891811142845382682) (lf 1630403) (lf 1630403)) (node (lf 7449960547) (lf 7231790287708884205582) (lf 7449960547) (lf 7449960547))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403519221903) (lf 756691606870229022) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925327) (lf 936847140595564592) (lf 1925327) (lf 1925327)) (node (lf 1974449) (lf 7231862348601457147924) (lf 1974449) (lf 1974449))) (node (node (lf 10404369013426366930962) (lf 1026927928028200990) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 516135) (lf 806225706286743560) (lf 516135) (lf 516135)) (node (lf 1745107) (lf 6936615357632695353352) (lf 1745107) (lf 1745107)) (node (lf 16846119099) (lf 8781388857392947822624) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617319431) (lf 3244315) (lf 2617319431) (lf 2617319431)) (node (lf 88521357631633) (lf 126456924258400) (lf 88521357631633) (lf 88521357631633)) (node (lf 1135012671898681500) (lf 129751901954062) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1603345245797105700) (lf 6051225687487578062860) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 7600842263877932630150) (lf 3162463) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 92919941079177) (lf 109960827240520) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 1112485875721568288) (lf 1630279) (lf 1630279)) (node (lf 1135039063399366860) (lf 6936696425724523053070) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 7822230220957683957892) (lf 105562781081664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362477609) (lf 7379508369780556333096) (lf 4362477609) (lf 4362477609)) (node (lf 1679501) (lf 936852081955274803) (lf 1679501) (lf 1679501)) (node (lf 2056403) (lf 7674728321559367811092) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025429) (lf 1135014319756378152) (lf 33537051025429) (lf 33537051025429)) (node (lf 9076653869361316282518) (lf 1112492471180820488) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 5839052823) (lf 5903651732698609958920) (lf 5839052823) (lf 5839052823)) (node (lf 2072821) (lf 7674737335355692335136) (lf 2072821) (lf 2072821)))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (node (lf 303139) (lf 138551552344184) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 792714906264010772) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 6493992581253686394892) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 97317584773261) (lf 3457383) (lf 97317584773261) (lf 97317584773261)) (node (lf 483375) (lf 6641611576436974796824) (lf 483375) (lf 483375)) (node (lf 44535120437257) (lf 135805525032992) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 7674638246268285353998) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619768341) (lf 963877532842246168) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080969475564880016) (lf 900815589428756526) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16040714439) (lf 1071964470836232243) (lf 16040714439) (lf 16040714439)) (node (lf 7852433461) (lf 6936714446720102334490) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223348365) (lf 954870335466537012) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416524441) (lf 806225706555179020) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 8781370829800298774536) (lf 1794139) (lf 1794139)) (node (lf 17114833089) (lf 8781496945983028166692) (lf 17114833089) (lf 17114833089)))))) (node (node (node (node (node (lf 155655) (lf 17047716032) (lf 7674737337554715590692) (lf 155655)) (node (lf 12684894365) (lf 1080971125033140276) (lf 12684894365) (lf 12684894365)) (node (lf 67624193450011) (lf 1112477078286237708) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794259) (lf 7674584199774221926408) (lf 1794259) (lf 1794259))) (node (node (lf 9740205152083657170950) (lf 3473717) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15235080355) (lf 783709907710230552) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 1112496870032703508) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 1062939681408450572) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 114910844559497) (lf 3285391) (lf 114910844559497) (lf 114910844559497)) (node (lf 1342130966965370914) (lf 6641539521041959993372) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 110514274869385) (lf 806241101328810020) (lf 110514274869385) (lf 110514274869385)) (node (lf 9372026984762366017742) (lf 7674692289463813898254) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 31338296188937) (lf 1135014318682636312) (lf 31338296188937) (lf 31338296188937)) (node (lf 483379) (lf 1026916379263762478) (lf 483379) (lf 483379)) (node (lf 62128917192777) (lf 135805525344326) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547829) (lf 8781388854094412939290) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3260681) (lf 1062958375522320432) (lf 1597587)) (node (lf 88521357615255) (lf 107215269396544) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860085) (lf 1112503466565697548) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305311) (lf 1062957273326321672) (lf 6510305311) (lf 6510305311))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1026919682362613922) (lf 963857191340261406) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115557105825) (lf 738675004706947098) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175112393) (lf 8781532961585907662860) (lf 16175112393) (lf 16175112393))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 34637904994319) (lf 837755299040804892) (lf 34637904994319) (lf 34637904994319)) (node (lf 647235) (lf 1112519960850972708) (lf 647235) (lf 647235)) (node (lf 16175194289) (lf 7674539170375017906196) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805780617) (lf 107212853674012) (lf 10805780617) (lf 10805780617)) (node (lf 134702591025317) (lf 125352379449440) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933395) (lf 6051162634893771505672) (lf 5704933395) (lf 5704933395)) (node (lf 8523833435) (lf 7674737332057157451802) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 11074084997) (lf 3195157) (lf 1062958376864497732) (lf 11074084997)) (node (lf 35736342749209) (lf 116561319559252) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021045) (lf 1112479277443743758) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181475939) (lf 1062927586780364812) (lf 7181475939) (lf 7181475939))) (node (node (lf 1215997190170861574) (lf 3211601) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 15503515783) (lf 837768496401563700) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 129754385825818) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846266603) (lf 5903651735997144842254) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321931657363) (lf 107212585435160) (lf 86321931657363) (lf 86321931657363)) (node (lf 1071953480082833550) (lf 9297942726354516951070) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794187) (lf 135805525164080) (lf 1794187) (lf 1794187)) (node (lf 1007699) (lf 6936768486617095995412) (lf 1007699) (lf 1007699))) (node (node (lf 120409073901723) (lf 878297596123529256) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 1112477078017802248) (lf 1515671) (lf 1515671)) (node (lf 1745093) (lf 8781289765007005958152) (lf 1745093) (lf 1745093)) (node (lf 1711436586065756220) (lf 1062946279820492832) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 9597689991) (lf 3277089) (lf 9597689991) (lf 9597689991)) (node (lf 88521223381137) (lf 1080989267981631588) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341807) (lf 693635709898276884) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681093) (lf 7674539165976971395084) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 97316511015053) (lf 3490145) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318121808009) (lf 1144031962760986710) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821735768159698950) (lf 882803943993278496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574823) (lf 8781370833098833657870) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5838675991) (lf 9664815200) (lf 5838675991) (lf 5838675991)) (node (lf 97318524493969) (lf 8412553059507934543912) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449747535) (lf 129754990010428) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 1062963871201493012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537050976269) (lf 900827139535339566) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543145) (lf 936847137911209992) (lf 4362543145) (lf 4362543145)) (node (lf 1108003719927611542) (lf 7305604282303086018568) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549869) (lf 1071986464424575008) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 8781587017975575740452) (lf 1106053)) (node (lf 12684861581) (lf 878307492936286266) (lf 12684861581) (lf 12684861581)) (node (lf 855787295844221082) (lf 1112479277309526028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846119067) (lf 7231916385199915925512) (lf 16846119067) (lf 16846119067))) (node (node (lf 110510650499207) (lf 3473719) (lf 110510650499207) (lf 110510650499207)) (node (lf 55528088969251) (lf 756690508969213980) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806208975238779568160) (lf 936847138716516372) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15504007367) (lf 7305703363693911605260) (lf 15504007367) (lf 15504007367))) (node (node (lf 7674638247921714299016) (lf 3441009) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 499749) (lf 711654509474201628) (lf 499749) (lf 499749)) (node (lf 1646791) (lf 882803944261713956) (lf 1646791) (lf 1646791)) (node (lf 9372026984762097385646) (lf 7674728318260832927758) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84122774184073) (lf 783712106397941788) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532083) (lf 7084387492795500675124) (lf 1532083) (lf 1532083)) (node (lf 1513271053890756686) (lf 129756331376691) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 974951) (lf 7674638252865355120666) (lf 974951) (lf 974951)))) (node (node (node (lf 872488965) (lf 3244301) (lf 1071986465498316848) (lf 872488965)) (node (lf 105014166282383) (lf 107215269593152) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362575925) (lf 135805524869132) (lf 4362575925) (lf 4362575925)) (node (lf 8523571287) (lf 8781541966586139164680) (lf 8523571287) (lf 8523571287))) (node (node (lf 1171595) (lf 3162439) (lf 1171595) (lf 1171595)) (node (lf 1026919682362613892) (lf 810740301567524904) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953526449) (lf 806241100657721370) (lf 12953526449) (lf 12953526449)) (node (lf 131956832239816) (lf 1062963870664622092) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449468943) (lf 963856088607408156) (lf 7449468943) (lf 7449468943)) (node (lf 1695949) (lf 1112492473865175088) (lf 1695949) (lf 1695949)) (node (lf 1974509) (lf 6936696429023057936404) (lf 1974509) (lf 1974509))) (node (node (lf 1269787) (lf 878300893987373086) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 15839158391) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698602707) (lf 7305541231908302716936) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 1071986464021921818) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 1071986466840494148) (lf 13221601413)) (node (lf 53328528777241) (lf 117660831187030) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472861) (lf 846775145766289422) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772475619) (lf 6936642381429482881036) (lf 15772475619) (lf 15772475619))) (node (node (lf 9961593105864873598982) (lf 3342673) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 26940786663433) (lf 1080962876280012852) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 1112519960179884058) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127639781) (lf 7231817309306648477710) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 99516071190661) (lf 107212988088350) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450033) (lf 837756398552432670) (lf 1450033) (lf 1450033)) (node (lf 1712333) (lf 882808885621522483) (lf 1712333) (lf 1712333)) (node (lf 2007267) (lf 1062946279015186452) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 900827139132686376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466519) (lf 792708304630841352) (lf 1466519) (lf 1466519)) (node (lf 14295802005) (lf 6493920521460625080328) (lf 14295802005) (lf 14295802005)) (node (lf 16980599021) (lf 7674692299359418548256) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10134610055) (lf 3408169) (lf 10134610055) (lf 10134610055)) (node (lf 7084274890716363292816) (lf 1080990367493259366) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341871) (lf 806232304161914900) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 6493974566855176880140) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059465) (lf 3424613) (lf 114908697059465) (lf 114908697059465)) (node (lf 11342749833) (lf 138548129792096) (lf 11342749833) (lf 11342749833)) (node (lf 8486430125394151096454) (lf 891800695136108576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324271) (lf 7305649321597894688782) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429659287) (lf 131954482741360) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849681) (lf 1026913080728879144) (lf 132503030849681) (lf 132503030849681)) (node (lf 5302181903) (lf 1071960077420576828) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 6493974574551758274586) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805813403) (lf 107214061633582) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 1071931485487259656) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 6051252706886319079432) (lf 14295834777) (lf 14295834777)) (node (lf 2089087) (lf 7674638258362913259556) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 7674692308155511570480) (lf 1597573)) (node (lf 34636831121435) (lf 1026927929907249210) (lf 34636831121435) (lf 34636831121435)) (node (lf 1126004372998078618) (lf 846775145632071692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553096569036) (lf 8781442887394336833544) (lf 138553096569036) (lf 138553096569036))) (node (node (lf 110510650499205) (lf 3375425) (lf 110510650499205) (lf 110510650499205)) (node (lf 55528894308389) (lf 954848892573876252) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421873) (lf 129752305164308) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 7231970430594467725324) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 3288637453) (lf 7379454319987958022172) (lf 3288637453) (lf 3288637453)) (node (lf 14027399365) (lf 936847139790258212) (lf 14027399365) (lf 14027399365)) (node (lf 202317723713584) (lf 1062958373240619022) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10268893321) (lf 900805696709787676) (lf 10268893321) (lf 10268893321)) (node (lf 33538661720085) (lf 1135006070466150452) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360118984) (lf 1071971067906097203) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023639) (lf 7305757414586021543962) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1409392645) (lf 3162383) (lf 8781532987974186729532) (lf 1409392645)) (node (lf 720663361889681550) (lf 963880284506996808) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8389140541) (lf 806225706689396750) (lf 8389140541) (lf 8389140541)) (node (lf 12913288357932333449294) (lf 5460875833932270125068) (lf 12913288357932333449294) (lf 12913288357932333449294))) (node (node (lf 147336437276676) (lf 3457353) (lf 147336437276676) (lf 147336437276676)) (node (lf 6912598055) (lf 1080956279210246184) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 1112492472388780058) (lf 565315) (lf 565315)) (node (lf 131956832010408) (lf 6051198666989325418510) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403519221927) (lf 1144000075715575836) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679499) (lf 891811144321777712) (lf 1679499) (lf 1679499)) (node (lf 16175177905) (lf 8781370836397368541204) (lf 16175177905) (lf 16175177905))) (node (node (lf 10404224882845128286226) (lf 954870333990141982) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9002857884217955877012) (lf 806222407751811080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 5903597689503081414664) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114816731) (lf 7305649331493499338784) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1105927) (lf 3522841) (lf 1071986467645800528) (lf 1105927)) (node (lf 10625756950164884652056) (lf 1135024766928781398) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 1112497969141694478) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 55531981545509) (lf 1062930885315297292) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 96217938911367) (lf 3490133) (lf 96217938911367) (lf 96217938911367)) (node (lf 10920724715757726105608) (lf 102264245846074) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412634141899923931268) (lf 792721498770374688) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080994218402152652) (lf 8781343811501069385742) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7822122132367603810436) (lf 107214464483380) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 954849990474891294) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 891816085010481203) (lf 15906480325) (lf 15906480325)) (node (lf 2023651) (lf 7674692292762348781588) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 1035935127954047016) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 846751500763291656) (lf 1368215) (lf 1368215)) (node (lf 16443416725) (lf 7674512142180183867400) (lf 16443416725) (lf 16443416725)) (node (lf 139105067180221) (lf 7674728328156437577760) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13356032135) (lf 3522857) (lf 13356032135) (lf 13356032135)) (node (lf 864779649745617040) (lf 131954482544752) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 17114341567) (lf 1112479277846396948) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 7674566187574735667212) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417976457) (lf 3359079) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416524425) (lf 6198808653873847435288) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453701) (lf 129753109913632) (lf 44535120453701) (lf 44535120453701)) (node (lf 110621361578709332567638062) (lf 6936768483318561112078) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429708439) (lf 878288798956634136) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912512144) (lf 7379508373079091216430) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14027448519) (lf 1112503470323793988) (lf 14027448519) (lf 14027448519)) (node (lf 8389566517) (lf 7674566195271317061658) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386186381) (lf 878307492533633076) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622745) (lf 806222408020246540) (lf 12416622745) (lf 12416622745)) (node (lf 117661972889752) (lf 7305631303900850290696) (lf 117661972889752) (lf 117661972889752)) (node (lf 17114718399) (lf 7305757420083579682852) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 7674728336952530599984) (lf 1597575)) (node (lf 4228128799) (lf 1135014320964337722) (lf 4228128799) (lf 4228128799)) (node (lf 35738222026781) (lf 1112496869495832588) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135026967093543068) (lf 1062952875279745032) (lf 1135026967093543068) (lf 1135026967093543068))) (node (node (lf 110512261177481) (lf 3522881) (lf 110512261177481) (lf 110512261177481)) (node (lf 125906229436579) (lf 1144000076923781148) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575585) (lf 1112519959777230868) (lf 12953575585) (lf 12953575585)) (node (lf 15504023753) (lf 8781496932788888633356) (lf 15504023753) (lf 15504023753))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 7379481341585722294300) (lf 3288719399) (lf 3288719399)) (node (lf 1712329) (lf 129753378906148) (lf 1712329) (lf 1712329)) (node (lf 16175194349) (lf 1071986463216615438) (lf 16175194349) (lf 16175194349))) (node (node (lf 101715094446217) (lf 963877533110681628) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568007182266614972436) (lf 900825485033406528) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1080978823360086160) (lf 5239505895649074839560) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056315) (lf 7305793443383040573466) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3293455) (lf 1062963873885847612) (lf 4630683653)) (node (lf 855771350710796430) (lf 1080973874818842696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187765) (lf 806232303759261710) (lf 106115557187765) (lf 106115557187765)) (node (lf 12913288354633530064926) (lf 6936615359831718608908) (lf 12913288354633530064926) (lf 12913288354633530064926))) (node (node (lf 918813498284261508) (lf 3260747) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15503532199) (lf 95667176079406) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 1112497969947000858) (lf 1728707) (lf 1728707)) (node (lf 8255299691) (lf 7305577264003856629774) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403384938639) (lf 6862972508620426952734) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695883) (lf 1112503468981616688) (lf 1695883) (lf 1695883)) (node (lf 16174948529) (lf 7305649324896429572116) (lf 16174948529) (lf 16174948529))) (node (node (lf 10404369013426501148690) (lf 1080971123556745246) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 93696104730989123072213014) (lf 1112470480947937288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 7231763262812585050120) (lf 14295916741) (lf 14295916741)) (node (lf 9372081034554964132026) (lf 6936768493214165762080) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4764803079) (lf 3277083) (lf 4764803079) (lf 4764803079)) (node (lf 106113677910173) (lf 131954482479200) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592315) (lf 129754385727502) (lf 4362592315) (lf 4362592315)) (node (lf 1603345245796859940) (lf 6493947545257412608012) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 7600842271574581174410) (lf 3211615) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11342766245) (lf 1026930675867746376) (lf 11342766245) (lf 11342766245)) (node (lf 56630687899719) (lf 846764694902824992) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 7231844330904412749838) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 107215269789760) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703081) (lf 8855247895680004816936) (lf 7583703081) (lf 7583703081)) (node (lf 15906480269) (lf 936852088599216188) (lf 15906480269) (lf 15906480269)) (node (lf 2056371) (lf 1062957274131628052) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 1144021519011135528) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 882803942382665736) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 6051225685288554807304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549821) (lf 1062958374448578592) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9740061028098481635332) (lf 3326251) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 319523) (lf 139651063988344) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 1112485874916261908) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 6936714439023520940044) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 114909770817677) (lf 3506535) (lf 114909770817677) (lf 114909770817677)) (node (lf 876591) (lf 6862999526919656341528) (lf 876591) (lf 876591)) (node (lf 1477220814650114056) (lf 1071944679626792992) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 140203907735727) (lf 1062946278612533262) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619768329) (lf 107212585041944) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497287824) (lf 8486403089496225153070) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 13893165199) (lf 1112519962998456388) (lf 13893165199) (lf 13893165199)) (node (lf 16980549861) (lf 7231862351899992031258) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638229) (lf 963877534721294388) (lf 103914654638229) (lf 103914654638229)) (node (lf 864792845361676440) (lf 1112470481216372748) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 745555) (lf 6493992579054663139336) (lf 745555) (lf 745555)) (node (lf 17114734785) (lf 7305793448880598712356) (lf 17114734785) (lf 17114734785)))))) (node (node (node (node (node (lf 286739) (lf 139654890127552) (lf 1062958374717014052) (lf 286739)) (node (lf 103914386137229) (lf 107214464286772) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558541550665754) (lf 738667308125552652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056411) (lf 1062939681140015112) (lf 2056411) (lf 2056411))) (node (node (lf 9740205152083657170948) (lf 3522869) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1017911383462019235) (lf 837753103238774808) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738221944865) (lf 891794094777851924) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400242012121219110) (lf 8781388846397831544844) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 114910844690577) (lf 3309935) (lf 114910844690577) (lf 114910844690577)) (node (lf 401445) (lf 6862900449926877265948) (lf 401445) (lf 401445)) (node (lf 14027399367) (lf 846766893926080548) (lf 14027399367) (lf 14027399367)) (node (lf 9372026984762366017710) (lf 1062952875682398222) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330428900450345598996) (lf 1144021517937393688) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 417827) (lf 95665565466670) (lf 417827) (lf 417827)) (node (lf 12396716473473078771784) (lf 1071965570347876403) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16443416757) (lf 6936768489915630878746) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597603) (lf 3326217) (lf 8781541988576371720240) (lf 1597603)) (node (lf 88521357615247) (lf 1026927930309902400) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094124061) (lf 129751767736332) (lf 4094124061) (lf 4094124061)) (node (lf 8523620439) (lf 8781532959386884407304) (lf 8523620439) (lf 8523620439))) (node (node (lf 7379454317793767399558) (lf 3260741) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1026913085091496068) (lf 86871083057182) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953559217) (lf 806234503587856410) (lf 12953559217) (lf 12953559217)) (node (lf 16175112361) (lf 7674737324360576057356) (lf 16175112361) (lf 16175112361))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 61026184060943) (lf 8855337961075482624028) (lf 61026184060943) (lf 61026184060943)) (node (lf 745551) (lf 846773490995847216) (lf 745551) (lf 745551)) (node (lf 16175194321) (lf 1062934184387100692) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416458905) (lf 1135014318951071772) (lf 12416458905) (lf 12416458905)) (node (lf 103915996881045) (lf 1144039658134372452) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 6493884492663606050824) (lf 14430150867) (lf 14430150867)) (node (lf 8523833403) (lf 1062958374045925402) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221568645) (lf 3227925) (lf 8781541999571487998020) (lf 13221568645)) (node (lf 53328528793625) (lf 1080980471888609364) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021021) (lf 806241099852414990) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 8781289767206029213708) (lf 15504023779) (lf 15504023779))) (node (node (lf 1216014782356905990) (lf 3244369) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8486285992611741450374) (lf 864790094165835828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 135805524983834) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943843) (lf 6051225688587089690638) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516071190675) (lf 85771571781660) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176731410574) (lf 9371729702649489375262) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1925259) (lf 1071953475719815216) (lf 1925259) (lf 1925259)) (node (lf 111830139851395718072385586) (lf 7231916391796985692180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6862900449933387776138) (lf 878300894658461736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023609) (lf 738665109102297096) (lf 2023609) (lf 2023609)) (node (lf 2007253) (lf 5682263782215928414216) (lf 2007253) (lf 2007253)) (node (lf 208915598884924) (lf 8781442900588476366880) (lf 208915598884924) (lf 208915598884924)))) (node (node (node (lf 10134560903) (lf 3326241) (lf 10134560903) (lf 10134560903)) (node (lf 106113677893785) (lf 125357412778084) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 806229005626982420) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 1062934183850229772) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 114908697059469) (lf 3514795) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879653541) (lf 126453501706336) (lf 11879653541) (lf 11879653541)) (node (lf 127008023060679) (lf 1112496870838009888) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856897071) (lf 6493992582353198022670) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5838725143) (lf 13087408224) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849705) (lf 9298059825442386935848) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436465167) (lf 129754989518908) (lf 5436465167) (lf 5436465167)) (node (lf 2007157) (lf 8781587009179482718228) (lf 2007157) (lf 2007157))) (node (node (lf 88521223397525) (lf 107214061436974) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543129) (lf 1112503466297262088) (lf 4362543129) (lf 4362543129)) (node (lf 14430150857) (lf 7674539163777948139528) (lf 14430150857) (lf 14430150857)) (node (lf 139104664527037) (lf 6936768495413189017636) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 1071986464693010468) (lf 1138821)) (node (lf 6936696433977169445004) (lf 900827140340645946) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1126004373065261234) (lf 806241099718197260) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980336797) (lf 7305703361494888349704) (lf 16980336797) (lf 16980336797))) (node (node (lf 92919001325703) (lf 3522871) (lf 92919001325703) (lf 92919001325703)) (node (lf 55528894275619) (lf 783712106733486108) (lf 55528894275619) (lf 55528894275619)) (node (lf 11806208975238779502624) (lf 1112503467102568468) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040911047) (lf 7674638245168773726220) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252850316) (lf 3457393) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 303117) (lf 711654511084814364) (lf 303117) (lf 303117)) (node (lf 13490512009) (lf 1112496871106445348) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 1062957273728974862) (lf 1974385) (lf 1974385))) (node (node (lf 10268893333) (lf 878297595318222876) (lf 10268893333) (lf 10268893333)) (node (lf 1466531) (lf 837768493180338228) (lf 1466531) (lf 1466531)) (node (lf 1513271053890756680) (lf 129756332187728) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 974935) (lf 1062946279417839642) (lf 974935) (lf 974935)))) (node (node (node (lf 1409359877) (lf 3260685) (lf 7305793462074738245692) (lf 1409359877)) (node (lf 87421577519247) (lf 1135014321366990912) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977629) (lf 1071933684510515212) (lf 35738221977629) (lf 35738221977629)) (node (lf 6107619359) (lf 1062963870396186632) (lf 6107619359) (lf 6107619359))) (node (node (lf 1269899) (lf 3211591) (lf 1269899) (lf 1269899)) (node (lf 1368103) (lf 837761899331797032) (lf 1368103) (lf 1368103)) (node (lf 12953526433) (lf 1112485875318915098) (lf 12953526433) (lf 12953526433)) (node (lf 131956832239784) (lf 8781587004781436207116) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (node (lf 61026049777679) (lf 963856090218020892) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679555) (lf 882803945067020336) (lf 1679555) (lf 1679555)) (node (lf 16175177937) (lf 7231844334202947633172) (lf 16175177937) (lf 16175177937))) (node (node (lf 17044376608787) (lf 878304192522305566) (lf 17044376608787) (lf 17044376608787)) (node (lf 9002857885867424759972) (lf 135805658841139) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 7674476113383164837896) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 6493992592248802672672) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 1062963874556936262) (lf 11074183301)) (node (lf 53330676293661) (lf 1026938375871692886) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971869) (lf 1112492471583473678) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331))) (node (node (lf 87420906365063) (lf 3375445) (lf 87420906365063) (lf 87420906365063)) (node (lf 26940786647049) (lf 1144013271063314484) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377182341) (lf 738678303241830432) (lf 125908377182341) (lf 125908377182341)) (node (lf 139104396091621) (lf 7305604285601620901902) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 107213659177000) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719401) (lf 837756400163045406) (lf 3288719401) (lf 3288719401)) (node (lf 15906513101) (lf 882808893070671932) (lf 15906513101) (lf 15906513101)) (node (lf 2007251) (lf 8781442893991406600212) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 954870334661230632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564839) (lf 806241099449761800) (lf 1564839) (lf 1564839)) (node (lf 16443416725) (lf 6936642379230459625480) (lf 16443416725) (lf 16443416725)) (node (lf 2072827) (lf 1062952876890357792) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 11208351879) (lf 11208351879)) (node (lf 725166411895472272) (lf 126456924405862) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12953575611) (lf 1112477078823108628) (lf 12953575611) (lf 12953575611)) (node (lf 15906676901) (lf 6936696424625011425292) (lf 15906676901) (lf 15906676901))) (node (node (lf 97317584773263) (lf 3457381) (lf 97317584773263) (lf 97317584773263)) (node (lf 101716705222793) (lf 139647641436256) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 1112497970349654048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291503) (lf 7674584203072756809742) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 13087408248) (lf 10671546515) (lf 10671546515)) (node (lf 106114751733905) (lf 1134999473396383784) (lf 106114751733905) (lf 106114751733905)) (node (lf 909391) (lf 891820490371940420) (lf 909391) (lf 909391)) (node (lf 8121131061) (lf 6936696432321592819738) (lf 8121131061) (lf 8121131061))) (node (node (lf 86322065875085) (lf 1135014320159031342) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639513) (lf 1071955126732570632) (lf 8120639513) (lf 8120639513)) (node (lf 14363033800) (lf 6493974564656153624584) (lf 14363033800) (lf 14363033800)) (node (lf 14093884496544902529086) (lf 1062946280088928292) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 1062952877964099632) (lf 1138823)) (node (lf 2214846491) (lf 1035935129162006586) (lf 2214846491) (lf 2214846491)) (node (lf 1548349) (lf 846753703746043916) (lf 1548349) (lf 1548349)) (node (lf 119860996178076) (lf 7231970428395444469768) (lf 119860996178076) (lf 119860996178076))) (node (node (lf 92919001325701) (lf 3408193) (lf 92919001325701) (lf 92919001325701)) (node (lf 6778429477) (lf 85771571429404) (lf 6778429477) (lf 6778429477)) (node (lf 12953575613) (lf 135805524934676) (lf 12953575613) (lf 12953575613)) (node (lf 131407143297191) (lf 7305757406889440149516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (node (lf 4094042125) (lf 7822176177757792567324) (lf 4094042125) (lf 4094042125)) (node (lf 1646789) (lf 1112503468176310308) (lf 1646789) (lf 1646789)) (node (lf 1657386792661942320) (lf 8781541969884674048014) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 88520954912905) (lf 900827138327379996) (lf 88520954912905) (lf 88520954912905)) (node (lf 93089501971846011145191444) (lf 864793389479493690) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 941365585509941392) (lf 1071971072536854608) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 206716307161204) (lf 7674692296060883664922) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 2483134469) (lf 3211535) (lf 7674737350748855124028) (lf 2483134469)) (node (lf 855771900802187414) (lf 109964249792584) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723839311901) (lf 1112470481350590478) (lf 68723839311901) (lf 68723839311901)) (node (lf 12913153246644708950046) (lf 5903597691702104670220) (lf 12913153246644708950046) (lf 12913153246644708950046))) (node (node (lf 86321394720901) (lf 3162443) (lf 86321394720901) (lf 86321394720901)) (node (lf 11342766243) (lf 810743600102408238) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 882803943590625306) (lf 581699) (lf 581699)) (node (lf 131956697792680) (lf 6493920524759159963662) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015240155279) (lf 1144000075715772444) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695939) (lf 1112497971423395888) (lf 1695939) (lf 1695939)) (node (lf 132507057660081) (lf 6493992585651732906004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404368998033204142098) (lf 963877533244899358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 516153) (lf 1112467182413004808) (lf 516153) (lf 516153)) (node (lf 64327135043605) (lf 6051171642093026263048) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816699) (lf 7674584212968361459744) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 3162395) (lf 1006706695) (lf 1006706695)) (node (lf 10625756967207516225564) (lf 1144031966183538774) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1135012671898730652) (lf 936847138313863182) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 64328208785445) (lf 8781316788803793485836) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 6420178585566483398790) (lf 3424599) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 10920724719606218145800) (lf 105562780926016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412670170696942895236) (lf 806241101060374560) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135039063399416012) (lf 6051252710184853962766) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7822230220957885309074) (lf 102264246198330) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695688745) (lf 1080950779504492574) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758931085) (lf 891816092325429308) (lf 13758931085) (lf 13758931085)) (node (lf 2023603) (lf 1062952876085051412) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 1080971124227833896) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023591) (lf 846775145363636232) (lf 2023591) (lf 2023591)) (node (lf 1761367) (lf 1062930885046861832) (lf 1761367) (lf 1761367)) (node (lf 16980598973) (lf 1062957274936934432) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 7305658333200028598407) (lf 3195179) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 864779649611399312) (lf 1135039060579942512) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12819325103) (lf 792714901700608020) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079493) (lf 1062937482385162252) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 97316510998665) (lf 3408231) (lf 97316510998665) (lf 97316510998665)) (node (lf 6789194545579406164104) (lf 6641530511643681980440) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 129754385874976) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332299202606) (lf 7231916388498450808846) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14429642887) (lf 878297595049787416) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564880040) (lf 837765194645454894) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16040730831) (lf 129755526881348) (lf 16040730831) (lf 16040730831)) (node (lf 7852564565) (lf 1062937483324686362) (lf 7852564565) (lf 7852564565))) (node (node (lf 10537361549) (lf 900818886352986164) (lf 10537361549) (lf 10537361549)) (node (lf 12953526441) (lf 639588120886624268) (lf 12953526441) (lf 12953526441)) (node (lf 14362935448) (lf 7674566185375712411656) (lf 14362935448) (lf 14362935448)) (node (lf 1148555360443678910) (lf 7674692301558441803812) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1062957276010676272) (lf 1204363)) (node (lf 2080595983) (lf 1144021520219095098) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311931) (lf 891811141905858572) (lf 68723839311931) (lf 68723839311931)) (node (lf 138552693850268) (lf 8781496930589865377800) (lf 138552693850268) (lf 138552693850268))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229469349) (lf 783713206245113886) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557171377) (lf 720660606197432346) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023721) (lf 7305793435686459179020) (lf 15504023721) (lf 15504023721))) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (node (lf 3288719375) (lf 783712103512260636) (lf 3288719375) (lf 3288719375)) (node (lf 14027399305) (lf 135805525065764) (lf 14027399305) (lf 14027399305)) (node (lf 132507192107185) (lf 6493947549655459119124) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268876937) (lf 107212853477404) (lf 10268876937) (lf 10268876937)) (node (lf 103916265447589) (lf 1135012667535917120) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080978823225868432) (lf 5460866824533992112136) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523849851) (lf 7674728324857902694426) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630814725) (lf 3326223) (lf 8781587031169715273788) (lf 4630814725)) (node (lf 1318945) (lf 109964249989192) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 1112477078420455438) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510223393) (lf 7231763265011608305676) (lf 6510223393) (lf 6510223393))) (node (node (lf 918820095555379338) (lf 3293515) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 15503515811) (lf 1080959577745129518) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 936833390257528858) (lf 1859779) (lf 1859779)) (node (lf 909419) (lf 7674512145478718750734) (lf 909419) (lf 909419))) (node (node (lf 83418980840616371656237074) (lf 3441023) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131404458745999) (lf 8412499010814847860766) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794243) (lf 129754183655472) (lf 1794243) (lf 1794243)) (node (lf 16174948529) (lf 7674584206371291693076) (lf 16174948529) (lf 16174948529))) (node (node (lf 87421711769747) (lf 107212987891742) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515699) (lf 806229004821676040) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 7305550239107557474312) (lf 14295916693) (lf 14295916693)) (node (lf 2072701) (lf 7231916398394055458848) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543626759) (lf 3326235) (lf 1543626759) (lf 1543626759)) (node (lf 88521357598865) (lf 13087211616) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592303) (lf 135805524885518) (lf 4362592303) (lf 4362592303)) (node (lf 15906676963) (lf 6936669403027247153164) (lf 15906676963) (lf 15906676963))) (node (node (lf 7600842271574514024582) (lf 3277151) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879653543) (lf 1080973871396290632) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848834) (lf 846775146974248992) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129856929895) (lf 7305631307199385174030) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1237015) (lf 109964250185800) (lf 1237015) (lf 1237015)) (node (lf 7583834161) (lf 7379535391378320605224) (lf 7583834161) (lf 7583834161)) (node (lf 1695823) (lf 936852084572684348) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 8781532965983954173972) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 878300895061114926) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639465) (lf 1112496869227397128) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 6493947543058389352456) (lf 14430134471) (lf 14430134471)) (node (lf 2072813) (lf 8781541979780278698016) (lf 2072813) (lf 2072813)))) (node (node (node (lf 9740205143286557491204) (lf 3375413) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 811043) (lf 1144052856904466556) (lf 811043) (lf 811043)) (node (lf 17114325167) (lf 846758097833058324) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 7231862344203410636812) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 114910844559501) (lf 3539303) (lf 114910844559501) (lf 114910844559501)) (node (lf 483363) (lf 7084387477402337886232) (lf 483363) (lf 483363)) (node (lf 114912455614661) (lf 1071955128343183392) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485287) (lf 8781442890692871716878) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143619751945) (lf 1035935126880305176) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080969475564830864) (lf 8855337970971087274030) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16040714383) (lf 936857586157355078) (lf 16040714383) (lf 16040714383)) (node (lf 16980549845) (lf 7305649328194964455450) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805813397) (lf 107214464090164) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 806229005090111500) (lf 1531963) (lf 1531963)) (node (lf 1007707) (lf 6936714436824497684488) (lf 1007707) (lf 1007707)) (node (lf 16980517057) (lf 7674728330355460833316) (lf 16980517057) (lf 16980517057)))))))
set_option maxRecDepth 524288 in
private def p43028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa247cc92511f1477e2d38764922f245c3a351dd809207bc090815aa3b7006c15351d983ae39928ebc4f30d6d47562d9861c908b2084043c92f1089021604380010109474e28e859ca39f1ce42a591cea3a30f4425951cf8a26165288cc739223147360a08847923a211a8e5c1170375235e49288d6a3930ae41a1440f871a103a8e3c7390b2946ee2ad80ab040646ea8e2c17f2332470e12991c190ae24b443051bf8e4220028dec06501c2428a8ddc0e3017d46e6032804101c2028a8dbc1f7236b182430d48679126219a8d9c54923631b243638764a31302b48c451af890e095a8d6d167101546ae1f884b2a35312e4023851909a9469e1d183daa34b045c09d51a38a9a165a85ac0fd21693c4e2b18f12a34305e40aa4f138ae23c4a85cc5532171467e3d8840ea33b12fc3b2519b87f212ca8ccc5272275465e0cb80a0a32b15342cd51938e4e46462a691189067224c419518f8b8a185a8c6c7210fe21c2a432c90510c9462e05680e322fa003406c518981ba037c0328112a30f02ac03280e101b1461625c8557009a19d426a5183815e460609090bea2ff02b403280e901b145f62ad80ad01c645ee10180baa2f314cc296868f0e4a1c228bbc2e9014945d605a8829105624b44978857104206dc0028080a2e7081413b517183b244ea8b7c02d010145b608a8154a26307548ac811722612176482885c8fbb172410586188fa31f443ee8764a2d717340aa51698e42202a8b3c49d095e0f6a8b2c52f0a6a458e1c8838f00514586347850309d91bf640586fd100944b601c912ca2bf007c008855d0181457617a819d0149456e02885530ba6134a8acc03503be02d28abc22b045a0f6a8aac2b320ad135e023851909ad454e1c5814907ea0ec2206c38d0819454603f8835906a24b440f514f8b9218728a6c3c5078208f2460c8c10a55452e45188c4a29316248a3c83311262332206c4790819440e134861a90472474411494b8b66185249dd103127514f611f894b0e7214d4055853d015a45162ca859b0a3e0422203c2ed054506c61c281b1080d44fe1c28406929744fc11f80af015a08d44a55143912a450649e893a929708fc05580ad129544fe05780ad042e086c764494b821e252a89ec601043e06da89dc117036d44e641b88a3925e228a89bc5c509a544d63918594a26720a405a5131836e44be83d8828a25b02d4262912b9066224c455512987aa08ca893c8b1123a20e2892d07f018d227644e889f1271448e0cf80a0910724944415121826e0e6a448c93d11211e6e3c4879a801f007c007819b02a94476238911ca23f197c3b250e9a1d20e6a88ec2b906c60d0288dc53d0a6a446628e8594a22f0c3c8055115834a0282875c3830ede43aa889c1a504e144462dd8764a1d71e241f190eaa21f0a5c639510d88fe1bf415c834aa21711fc384508d829e185a443c2d3077a4234435481b9036221a1cdc3830735234649a88d0a21339cc73884f51ce9441e1c5844b07e21e041d85105861e3daa881c93d123d43d61f6878921e9440687982d690e3244443850ff9132248e4928922a1fb1e0487850fb831243e64298928876b0e2c1da50f78dfa0d1248ac0af071a245287ac2d70f3243ce4388911124d43c61c583f1076143be0ea8f20a1db0fb43c483830ede0a44875c799073243a64408920847317240ad4235846a0f4411c48198b42206446a85b8a1cf0954415892f10c5439640d889c909f2494427491588de103247dc91111f5207640e89150e8d220649a88809113207444483bca1c72264437c92510dd23d649e88f4a1c3061c1de908d1095243e488890ea19b1d741ed4017802e003c86650df8f0a0eca86ec52321b7069405250d989ea2f82429c81910a5435e70284f51c0141c61c69070a1ab0e343c887b70ec90d1e3c68643068d0ebe1c583ae87670e2c1d950d3833e0292868c30f1d2141c63db9070a19f148c05150cd8a460292865c8f5127a212a864c29305a5431e47a893d10d543166d78dab09ea36b21a3c4dd0d110d161a283cf068d430e0cd81ff04ed430614082c69093241442450bf8c12072285ec38d081e1d4c1ed43ad87160eb285dc38d081942e60ff85d30c2d42de101804d017542d6025887aa16707ec858c0ab009202ea857c7f5101142b6256849b07b542ae055855d009602f2452c91d114942a62ad8049041202ea834c04d20d113b625d84eca14f02ac0268557017942961c8816f20e5428e05680daa14302b406c80db014602840ba847d20ef0fec839487b815641da40ac81510f5427e3608548a13b1cdc2cd486991c221a284dc5770af20d2a84cc7e50ec921de4978876a12f0c9c06450958af21662849c03f059e13dc02e8080a123006c009908f85e6028a456c92d1159423649e8888a1170c6c844c70f06f1421e17280a2a10b018c064508385da028a840c5770b3141fe414907d925a20d20c8c19107b541ee4968856a0f321644978836a0ef154405e459f8af2036a2cec59d0a5a167a83ac7730f89239647388e4a0e71e4c15e83daa0e311ec20a506f88f61edc208506d8eee417a835c57f01bd41a62ab84d4a0cf11841248490a0cb1e44381906385861a62830c5e502da17e282fc6430cb541761ee8383052e10b41cc505b85e20b7c1ed505987ba106424550578c861a1a3cbc7890f2d) (q (ReplayFast.packedGroup 6 0x40fc96281d1257f15cc185832d202a040486852bda57e4af2962d03f1d324b0c74c8573207a15540e8830f065a3fdc029867b09b2434417282a7054a006c3c39153013d434670d90d124fd4b0e1859014a5830c3c7fb52bf8aaa35746b086c50d860c3c7fb80530ba219ec3b285c109b14af62aa80530cf64aee36c861109b14ae6024815aa56f012c05c52b585da027a959c55b2563080c05f52af8f7610420b9c16f02e600a2956d07d018d4aae42e883b018d4aa634786aca54f156c02680c0a54b19d4951c04d0ab648fa950c7830cfd4a7e00c80a0a53b1d7c33f529b8d1e13a294cc5b309b14a5e0358028a52b4944263529389ee1312948c1a5014d4a3e31586f4a51b155c02680ba84eb12c413a528b896209ca944c057212d49be141926ea50f148c2fc48eb91d623da33ec281005119a6334867d0ec9494e0279252a50b23843795283808a0b9404f52818242072291cc499247149fe70d927d805a02d293dc55300a2174c26c527981de0cec85152778af61a3c384527580ae031a939d239013d49c619d80dca4df198c3458650a4db03bc19d857f01b949ae02b9246a4d3015c19680c8a4cf015c06452658c5e210244ec89d0f89498e2be807101bd49860908154a4bf0c7c065525d85da029292dc7b708f6103a92cc3272109488610f9217a27a47a600280c6a38b008c0a9519f8a1a13b28c6c68f09d94606038889ea2c315f403880d8a2bb0cb481f5155822e44f2868c057105241f406450a1a0fa418618f9084a0b31804460505780ae24f618f80c8910f00b44434935871a47a2499c065214124be0e991c4925b1e5483049258ac2488248ec561242d246e364918c9233010c8ae49178f1a4552488c30721a124063c690568d131e3434446878f1a1a1a262c4b50989132625a84c8899712d426544c7896a131a3ccc7890f3117763c785dc8fdf1e2c3f744e5896e139226fc4b709bd138e25b84e2872f0e0c1cb439987060e621cec3830739138625b84e091db117482c41e783ce4602473c38d233d227e2bd916090eb227c43a4855913e2152409c9251025224e49288ec902f224c40b487d912621f242fc89310bd20fe449883e911b24bc446480f925e203a46ac8e711a923be48888ee916b244445a48eb926a245a46dc935126522fe49a88ea823b24f408e4811923a2042458c91d116121064968840901b24b440648bd925a240245dc92d11b51d1e48d8746917324643a3452b917a14aa45bc8bb0a55223645c852a911722fc2954841916e14aa1dec88d0779204e44583bc823b210408e400b9026002a407c80f0015205e40b800a90232044005480d901a002a92bc1e9017614c40e450858ada421292ac04709a9135e25c84d6a17f02bc85f41cb815e072a0e3c0af038d073605781cc839f02bc0e744f1897613c2274c4bb09d1035e05680d6a0d702b483540df815a037a20ac38d0829104e1c684128fef1e443fb41c9815e07222d8c4bd0b6102fe05580be818302ac06040b9815602e2269c4b909a504a61c8812887630e2c1d850638f26418a34cc7930d3141763bc905c89df12ec27744eb897613aa328c4bf0ca1134625c84d089b312e426c44d589721352143c38f050d037605680dc81b302b406c459f815a167a05ec0ab017902ee05580ba8bcb1e542f245d189721742906c57f2419456e25c915aa15302ac8545069897241a2482c5b30c2d237e48288dea4a70f6c0cc83a302a549464518820a47712d491d524f8d1a1d9291dd23b09894936304918e8ba3014c2a985d10cfa1362925c57b0a9148263039208a49312ec280915aa31f154c8c75247843e031a8c0c0ad2301036e07780ad2186066c2e484ab04de455c037833301b6491629685390c2d490e07780ad044e42fc1398019024a126425580d7120f0ccc1ed48e191c2241a920c6610ce21d9291fc4b90b8a136291ec57f06761c2291dc13500fd48a60cb9228a47312ac9155237820248562919214a46b013c153523380c612dc4108837115e01fc04080c7019213840b2846b0562221a918c821106e01fc0638179042209ba915c067245548be24c922d86720df2913c0f5244d48ae03483daa45348a40aa517b815603ec2ad917a910f45bc03f83eb110d42de2a980ab01f642da914c019013d431e86382d2a44f02ac2ad8203008202ea912c5b32439486e27a80392436162a910c02d2441488e03f88279126209a910d21b242d487e2a980ab216d48762eb81790be1486e4629219905602d290bc4f90b1548560d280a985e6029e053800d0151484e25c85530b8a014c269521180ba45ba907c51d0bed0ab617583da854b0ab400982a4a41b02b4037833d01b5482e11783daa41318143b252078a460282902c2f507b5476690281e323b1481673a81dd1ee9223e1de889f111d480e0bc85f890b324bc42c520180960aa28ffc02302b147f649f89230f2d47ee2e78764a0ef17e435b90770d5947e635b86b50c8e1a628fbc04505da0ab289bc4b90aa6146c0239136a3eb2084415c92f105547ce25e8548a3e312e402984d4a0df0e348375181844e46028f7c5210b3945d60169174a3db194c15451eb80ca010c04f51e9a33e186a8f2c47323ca08ea8e8d1d1035510461c684790821479e1c68410a3cb0f1425951e38b92185242bc857027a24b442151e18cea) (ReplayFast.packedGroup 6 0x41ec83e8559206e4e0c0028571043644f40658f97015e18248ae934d89764d329c1c0a926c23f329c0d36104aa4d8e432883aa57b4af49b150d38086434a9bfc18104a60f7409d526183e649829bec04501420294172810ea6f701d41ed536d90524dae83e93618ae24d828ccc2132332031a9b2c11702794d8e74c915b1eaa02a47e6915926c620a483e9325206e154c0548fcd0b8a134c006918d207e15cc9b0536380ae4daa992c0a91f9a3a6481e936d206200e49b88f9726ca4c9427b8e1b26c645647aa937982424dde02193758b924dd29b1c56d00c602a49b18fcca6eb067c0aa53258ada018c99280a91f9a00e49b88f970c12156426285b30c3a1f4c9ba8837105645647aa92810242073423c840ea6eb02a49b08fcca64b02a47e688a1115641f44199324a6cb02a47e6803900c615b40e89364a6e7018c2b69360a6e3018c2b6821303aa4dbe063907f01694db674c80630ada4af40548fcd22b63d549b19158a6d744dc70d52bd8a1a4af29adc32d01954d5e2ac87e50baa1872982c8e70c394af674c903d0ab213cc0548fcd206e15b403192bd0a2e40c401c935726b63d5498288371056228c05a84c503aa16cc7cb8609250204849b4c61d039a4d9e23c88e6950305fc54052bda06e018c2b68e9901523f340e892bd206200e49b2c0b526c74d8c41452f78cf649ea95ece99207a40dc9b2882903a202d495e92f6a6cb018c2b680a91f9a4d8e83e93618436031a9afc50d206d4d7602b807ea25744ac05a535b89e602a47e680350a46386c9acc17f00fd4d5e0548fcd1042207c415907d264b45647aa930581523f3499280c70422084c9825355a65e20da8c6c57b231941a62ae80c0834719b483440a9815240f40d188f3202a4d441838ff6a6a71a3c35853518aba4d3e02580c0a69b1b0492548f38aba03ec05f40a991e60694054534b8d2613ba98ac57b207e0c9c9a340a991e64d2c05490151d324d341769314a69b23cc9a580a9202a3a6481e934d262949562aa9254a69b011433791db014902a608080a8a697148c47952b5808a4ad29a4cac905222aca9a3c571043e032a9a2c29b005149e62bf9278a25744ac26353438d8a4d063618764a67f1e1c1d7533d822e076489e533b8e6a4ce63ef86d6a66f0c3c74c533590662302999d2090eca1b142a4530d815a15fc38d86c10cde4c32998c653098d4cbe35f888ca65b0a4c040532ba0b61ad28b5c05122d54b062aa92c0a6534a2441a807ca64f1a3435653258c123e5c923c571248d4c8e141868d0ca14b0e01182a6a58319ec8f848f39d3223cc961903d263e4b02990c55909ee40c433685c509a14c7e39893198cde0b9c35b5235a46a0ec2893d127210923ce28688f282bb05740088156a61b49bc98d53098ab219e43339308a6071f4c3b244cd8aaa199433b84cd24121874366854891e73a6470d903d1aba35844798f050a2e40c4986871b26324c0c98ec0ef24da0cec906822d0456455c82d84ab06f94c6681e8ff726324b0a343c64305661a1c3bb88f7117e196a98dc5590da247ce3f287d3241247cc3b253198e3603bc19d82e706f14c5e1739311809e0a9c0118154a61b40dc02e802d261a40549889315862a3fda988cd611aba40f40d1930b206e40fc2b584f3262218143048f97262a3d5402785c90336055408f85e50be54c562ac84b703b244b42d993138fbe187a988c5590c36185c3f287d30b6616ec262876511421b0c14188ad0ca24c3e34084e2a61b35846ae903d034603bc06d927f25814c2e2ac866b0cbe4c26904861b0c2e1f4c888530788ee239a982d2811f2d4c0698080b4a447488c45951f5a3ea02d2479d03709e63a6428b9031061e23ca981c315202943464518823259523ce81e8ff711e60c6c196903f0e360c7c80a82e709620dda479c56d1c360174016823f24ce434441b88391146208c45884c7098a01fc90884e109c6190c3bb8165026a21561f5865b030e21544795301905a208c03f52ff905241f497152db80a64b6a97ec57f230d4bee83f9084a5f3146405052f7806e3fda97ac55925e71f7c36852558cda4952951c66d25454bc628184d4a5df1a042b484e2a5db014c33d84d8a5d7202c40487ab0fed096e851825b01bd4ba623d87b70fed447e335911ea5cf1f7c40552e58cb623bc45c52e38ae649a2970c52d11f714ec36a43bd91f60ef296fc33707b54b7606c806d07b54b6e2aa867b247d4b66360871f0da9229e453884902814a262b99288a5af217429552d5896a017427b8817115613120d1c20303454b16360871b0da94afe92884c48347068c9608e9883473a6496181a31e0a03bc81e81ff24ff156439882e70cde1b6c1bf82a50fca43c2939c6c50d860cd62de85cb0ec9068e74c92c52062068c187903d1aba35847fb927f2586011438f810105ca0de4917837f066a0644939527f83a249fc4158e1b1fee40f46ad8d5f0616405438f92bf206e1a3c17392d38cde1aba95fc0390ada13dc91941a39d324afc960419183460642968c8ab106602d2967c81110b606d2966c4c5115a2282965c03909ee4844964c293098d4afe81f81d1257e40fc2b980c303a240f4185832d202a434417280450e6219bc1bc837f054e1264140834aa58f1cc433786d4a58b3a6481e92c525821b042aa867b0daa1c7c96152c59d32))) (q (ReplayFast.packedGroup 6 0x47402c804127724f5c78280e127b3156c0fb80baa7af04742ad811d00c64ee47aa93a5206200f40548fcd03ee18249b093d5906e228c9df53d391424f4683e93cca79f0f8c3cc53cd865a42129dccf9725de3c149e493b8a7970f541a153c9a74a40c425a8f5501523f342af857f207e4e6c300885d0d7e14aa9dcc05925de3c1408e918701c2019402093b902d2481a9dcc11d230e46f423e80e100ca01046ae8d610a46481405152ef9eaa3e5c0548fcd042615b403180c7106e121642c939a80b3121402c8015001a04742ad93b91c364e9481880ab1aba358427984f7206e15f427684eb0d1a177c9778f97278f07dc30493c1963a1522977c059001a4e948188e1b09ee40dc27993b90afa13ac2eb918d207e02a47e68f552736216446e92ee890b047402c80150022156c9dc80ab278240dc2be84851f2e07dc304938fa71e42fa242c11d00b2012c7fb80a91f9a3d5470d817f274a40c401e81172736121442d53c1823a156c0548fcd1eaa386c9d29031007a01749ac882111464f044108e1b00ba047402c804b1fee3d549d29031007a12d408b93c384f6203a0abc6bf060901669dc93c300e215f425d811d0ab602ac6ae8d6100b23e5c0fb86090a92055c27993c589da13ac34685df163b186c30b877f0f5a1d920abd3b9278601c40ab903f043b14348c64157a77204742ad80591f2e07dc05d93c30c1215f425d80ab0a92055c068811d0176039480a850d06422c720abc0710afa055c0e54059a7724f0c0388f5501523f3408b821d2736216c83d8823108e218402c84f3231908767aa811727724f0c038857d01523f3481f939b10b641ec42c8823108e218446e805909e613ac2eb92ee80b34e948188f55007a02a47e68e1b02fe04f42db813b1ab6357c03f808500b2016c148821ca78740dc0548fcd274a40c470d84f71eaa017401e93591042228c42c811d0ab64e6c9e0cf9703ee18249dfc617277b16cc26253b99c364ef4008800d1e0a15c478293bf206e04742ad805701523f347aa817f274a40c401e8d5d1ac24ee47cb81f70c1242fc0e6821108f249d441c882300fe13cc30b861b047616ec2e387b10bc61d9434684eea77f015c0548fcd1eaa4e94818803d023a15b427b93ad26b23e5c40f81f720fa42fc1089274a77b04742ad8e1b1e0a15c49dc93b51f2d4eee23c81cca77302a47e68f55022e084c93a93b7906e216489e53b5823a4ece0fb80c095cf2b6c57184dd15cd19de07b80bc8ccb199433b8764a4e3039493853b1a6d6207a9d7c2110195466602b9198a75b00bc02b93591042207c42c907d2331055e3dc815701bd4eae1099274a75317149d3c50109a54e9608e93a3809a155c2e2851709a54e86288918c8a0b14148ad46358c6a1b84420520585c248129cfc1a9032a0f6a99bc82b22b1047699b811ca72704840f99374920f036448390a29d330fd41d8411da72604720abc477081d04760ab8f05023a3fdc8438e9920294e762618a26a737045c90153998fbe186a9cbc5c326853a661858e98a72b01940759282a727148c08e490788fa241a843c04500ca03ac843539183e604840e6538f84624e362a481cd0f72103a990c821261b20ac93e4215853a00a208ec11d1c36055c7828e9901523f346ae8d61042a40dc2be807109d613b42f1930d03a207540ef8f971eaa18242e4928104621a4c1ed81a10bf14c3674c830f1d32055c7828e1b023a085481b80710afa13ac2eb802d015202d441488bb231a40fc9778f9709da1a4c7fb903d263e044c8b090a304620d0a977c56f01523f3410b86010c7a1fb481e872d10ff1f7c40044859046211c0428291027508760bf813b010a0f7c1cc887f110a2224438821d05a612141295203842e18040db43aba40601fa10ac215264240f210ac05d01523f3474c81571e0a4e3481883ab062a405481e87310ab2085402e802d016a20a441688ad1046229490884c70592194c97786b08757055c78280ad1d3202a47e68d5d1ac23fdc9868f970c124e3c0e881df1eaa17240278121250205540e6815b046208bc0d083ab07b601bc1408029097a12fc29787650f6218729c7c05d096e00b40548fcd225a02d42d9882d10464d6403f8f5502f2013c930530d9d32017425b802d01523f340ab8f0503aa44b405a8829105a22b441188a526b2131c986903ca71b3a6401680a91f9a456c7aa91f583be47d49ac5189867e46229c5c6990d5d4e262bf80d8a6bf01b403783daa41708c4905411d823a4d7a0bec12102fa4a02982c5b90cab23543a34405a686152208ec1571e0a3a640548fcd207a156408e821583a207540ef8f971eaa182409092810b9205f60e682312609047670d903d00ba12dc2798e99005a02a47e681571e0a356c6af8517206244b405a8829105a41ec4568823114a4d64908807f098e0fac0be8777261a1954165828d101a16942dc88cf103a04744448603042a10140dc530d8eee35746b08ff7261a40fc2b584e109c6168432185b90cb623bc46950c78566431c48b53878e621ada9c2c5552707173426951c1a3820952992c05726c14af60ce922aa2bb06840c783da82af02a4061903d22ba074474c8fcd03be3d540ea8f970c12048485f9357039a11e42e4823b078a063c0aa8157009e0eba8aece99257a40c481e9325007202a47e680b51052) (q (ReplayFast.packedGroup 6 0x3f3c7fc83010336013c8b6880e90a300cc428524383da490a973c73125cd180e01984f30c0639347ab873110a220ac45194010169504e2a186d490a3017441088af10a1180e02e80330c06231446188c72476228c45688231d36131c27180810e62504632994098d020b24357460380ba00cc25a94091146131c26287770b6616d445b8e6f0c06397ca07c1ed281b182430b46039d36305c6098653022e203c13d827f0cb64b644748e9d103a180c99748b78b6620ac05a81d1026a04c430b807f101e17ec4118301116d502648e858900ba00cc25a8821115e01fc04084e309c2060ca049405026a04b426292d511420c04a05c621108150263878e6f1d364b9e25892e6a80f1c2418d9084a80b0acc25a80b5225a20b42db88a5061e131c169905f10db22fc4365401898e13140e893f38ca616cc36a93e58a86185a91dc033118a231c41588a3104648ec05a4329a7ca0ca4279805927e6145c817901100ba1584a0094031ea242a40728f010c7e4d849eb8588a80700bc9ac54018ac24ffe41193fd918e4fd29fdc5bb0b8e4d0a9f6c731009a19b49f653f983de4a029fbc04d0cea0b9c26c82a502a203029f9c059065213cc28b902f20223a5402e91f51ea215842e493f327eb18fc2c453f3805a2314463882b104602d403f830f03a205e481993171fe54fc69e28588a7df080c47953ed8182136430886daa7d718240e643298652145c7e492ad20214ac60d3819307b54ab607d92b09a9b4ab440f4329a7ca353419493eb0a2e3a529f5c0590ac613cc28b8fc903364044016812b27d602d40e8830f20663fcc2e493178cde4c5a9f5c02d00ba20a441688ad1046214627084e32422214403f53418db61b543d69340a7cf19d493d485182ca0acc1f5818710a221c418782d286530ca49f2c5171c2d4f76173837ea4ff20444164d518cda4b12194c3291a9b145c8174329a7ba01642b184f30a2e3f248088f511d2a353c6a88d531a9a4f947c993e724fe03bc7808329123a1c3c819930b0c121b6c36a86170efe4fa62dd9342a4ff0c3c819927f1fe54f9e7c981ed1f914f966a68d5100ba12dc0ec8117016a20a4416907b115a203441184e104f609f403f8165110e100c30081baa7c71f7c30d85430da14f8631484e086571f7c7e7432980ba230c463907d115a208c93380c709c20c3c194832b02ce221a9efc4b104ed4f76016802f1c994f6e95688c2a7af20fc46653c5904e23329dfc30f1e714ed602e91f5805a47d295bc7df0c2945de33d84d924e61b5289cc8b1118d40fe0ba8029039a193c15f8479050e0f6c0ce9176a06f15c47e649438976250a818c69307b53f3610d80ca9f2f228483e92549c370064052411d878a0f0411d40a981ee4ada02cc05903a204740548e1b1eab01046b0c55b018102a608e855b0151357645184c48153047402c81d1279202a257dc5c90c2d02a60548fcd00b23d540e98f9715f640c4304857d00e212ec08e80ab0a9201640e88d5d1ac214349e250319eaa02a47e6903700ba4f5c81884f700664d6441088a300b2074c7cb860903a24efa57dc05903a204749e48afa9fef20fc4604f05806615b427b92752272131a57dcf0500ae02a47e693d7206200cc02c81d1023a3d540e9817f1f2e18249da903727b60044006804b217e07347fb847927ba13cc8c6823b26c20f141ea816910720eb4411807d207e3c141a5832d05222bea9eec0a91f9a05fc02b93d7206200cc9d8807ea7b701640e880c102394ed602c80a91f9a074c7cb817f1e0a015c9eb9031006607442b684f700fe207c83e9275042242fc00893b4a7af047402693d71ab63d529ebc05903a202a47e681d3249a3e5a942c11f07b5222e942888aa793012406053a7a5ae06ea581c21716054e9607290a8a40f067c90351e78f62479a8f5c19f23d54e0e1648378a65f15ac997537f8c8e1d9298ac0490aae356a02cc11d0ab6016292ac0630ada031a8d9c5e309d5468601984c500fe16cc8d051878a46029a02cc11d00b2425e0249015841203026afc51b24a9356e28b938296a3145c8ad428f8b9a4e9a02cc11d1aba358402c804116a213cc147806501c2028c0508195240a0c94296828f023a01646b08d5d00ca01045a884f301c2028c0508195240a0c9405d93c903ee3e5a192d18708fa46f2147c11d0ab63c141479037212e40541928f9700b2047402093b2928715ec8d9432581523f3402c806b16a213cc7aa93a5206200f425a8d5b1abe045c10985712736180442d907b10ba2164295884710c220ec46e937f262a4d1c9b084eb064e0c8c192805f0bae223c31e89430f461fba9dcc3270195425e02c806b16a213cc08e804101ee423a147d0971e0a018c08e80a91f9a07dc3049361106e185c30d85b3051e0454977c1cd26ce0722147c11d00b201047aa93a5206200f425a80871146203c0a084cb04f20a3a84bd2ef1e090a3e1c9828f0ca63fdc17682a896a3047402c80411aba4ee481b909716a203849eac50f126715f403584ed126613aa84bc55b02392d46782909716a14e8603593a0a12f047402c804101523f340fb8609017603dc80a85710436497c7aa93a5206200f49ea503d8ae6425a5a8cf0500b24ee481b8f55023a02a47e68f970426143c11a939b10ba20ec55180f7268e40541938353207e2d4438e903ca773) (ReplayFast.packedGroup 6 0x15b4a17549d8ace1622a4dc1e5016952662a984d0a92f082c0ae4b8d8eda1e6221cc55b041a0302219c4330872109c5c6549580ae3534040423987160e4411c54938d1e1c241a0949180e2467a22ac38d07161152a47d4671d2152363ed880aa917081422b5489a52a01faa43c169047952160199295290551a60a79468a90713ec019807ea903159c064547f8ace454602b9151019151f639086b6a5730e2c1c892b8a8f70814a3cc7e30c31115610284a90fc61152a3bc8c30b15488683d907d0ae24882a3ac85d119151ce41588c50b1551c638e8602a8df197c904546d80ae018c6d6512b807244aaa35c171005151a63c383b2a8cf519c80b83191fdd519e18b83151ff151961898e84818b015c06247af88be0d5415887aea8c7159c065546180c615b4066545f8ace162aa2ec03d09894f3e3b793cea8b7148c2fb54598ac2162aa2bc7930f221c12a2ac0570101514e03984eca8a3013c0a9544f8a7e15141e6807722c5513608b9448a89741f48425449a76e4d1aa23cc5d210a360a942c04f02ba05541c59284a88b48ac05244e78bca139c2fc51358aee44d2892c057224947a610885d70c7506de8f481b6a887010407a80a0a88316cc30c543f80c6138a30cc6190a62187aa1ec47d06854eb60e993aca84f20ac83e9427016950ee05080a305724e7a87ac04121e950e62bc8596a86f083405f5435a0f606d2a19c4a506f550c60f690bea85f018c270542d895209daa15d1470b1950a6016805724ce031c8b7807f08d6058c1a782b1110d06760ce83a102a5509e00080c6a84b01742705423a2961312a10c039016946660bf81d3022e04f4421907d20f64662a0fc00d27651ebe1f287aea83b15fc85150f58aba19da36dc76b0f2d1b4e36985330db5438e03d90f48f5f0b5c87184908313058c12381888f5b1eb43d78548a70b01442809384a837097c068823aa83311b43f74219801a006c155417b843205ec12a541789ea1622a0ac4b90aa61522a04c55b0406185aa03c76f0f315016038857d214550063cf87ee8ee71dcc1f3843122414ffe231848ca7fb118424653e9889e454a9ddc78122a510460e08410a65f118498ec3e90f324c4e87f848ca61f159c2c593d70191432e39790158a9e16527fbc21f0c023fdc0634ce38e3e15fc3844329a272247202dc4f300b20ca402d8e191c16432c671802b007a40546e74ce39c16338c45288c70ac24ab49fa8df099c7131c3298ce31c3948ee24087f6a2db02d483f93cca19736a470e8731007235646f890cb115620cc8ac80b51b9e07442e49312a19700e427984c7098a194c2d99097a8264ada72fc5b1268135669738e1c8657018c063405b80b6158c19590131aae356481c8e4d8e62338c335865f24121f7c36b93e90c29338e3988ce28e8f012c05e432b89e60cac3a388a527f91d1e02e8033096a131c262877727ea231446188c7115a208c27184e1280601fc040878d0c8616842dc81850566233c46988d511ea21c448b82d3265e09ec2ff880d07121d1a671c7df0db50cae279832b1a5234b47de820319c62294463891d0e1e405c98593e299c700cc26285b30c3e1f7c80b432b806612d42798ce3212e0caa671c05d09e6228445588a5114622b441388c709c6138403f80810b12247434085d702f20b243878ce30d7e502a671c05d0d5e13cc2f98e4d1cbe23cc6718f9599be4c2a72fcfcf1ad2359482080fb263a48c47834e4d840618447e88fcf0c071b0436b432b80ba00cc25a84c7098a0cac46288c7104639347ca432b806613142d984c70ca6017425a891d0e1e180c1958f951c9a207c83e88ad261e397a7cacf2d27de3d5a195c4b5265e17ec30a861704060caa72fce5f258a4fbc7e84e5f9f9e35a46b2904104064c7430b8f070a72150ca034e4d8eee01fc04083eb025e305e4078c1384f609fe13f827d10d9180e387865300ba208445780812812138a02dc6030ac613cc02d8e9700ba305c6098033096a4ffca01807f010239340bc85c91cbe228c26384c50eee4fd446188ad09c6138432185a10b72233c47a881d122e17fc9974e5f915e138445bc5d70be5016e01984f3116e016c7a985c90c7e1624462882b016a07440ea940d1f29016e01984b502fe45640ef91f5105a44b4002805b1046211c45285b70276021426383df052a0e64169888590e2221260cd3bb250122de02e803309e622dc2e488511056228c05a84c7098a07440ea830f0ca61ddc60c88c3118e22b441184e3242201fc1598643030a21b6169886d0cb5306648e870f0c2e150c30486d51f3122de27991f50066214441588a3016a13140e881d50b6650347904851918a4fd2301c5630c06404c74484f300ba00cc25a88511e8a48ec48e88b70e1e405c02e8d2d1a5200cc2798821115e484403f84e30592060c340940503a24c2c35746038ac6180c60c8fca916f228c45b84c498334b9c81c48558e4a4c72301c4f310aa180a06dc1ff01b521562e4812b00ba00cc25a88511832305473781ff01b6185c71e85fb0c12397c10f80c7106e20e4451932f104622c4263807f0102138c270816507d6061c865891690a304ac02e8033096a214441588a3016a131c26281d1061e194c3bb916d1186231c456882309c6138403f80810c86059442a516d8b92017448e870f0c2e150c2fd86d5111a)))) (q (q (ReplayFast.packedGroup 6 0x220c1878396ab3b1da43cc559b85620b4aaccc7750735565e3b78398ab2b0fc4ac9c781075d56460a4820eab1f05a4119558d85ca0a9aac5c477082956262b39125a24a49f244ac89522821fbaac3c7992b0b1f14ac1c8db12414c763b4931cab03187432985b3099555fe3f1861aa64300b402b9321010155f638f8602aaf70fcc3c2829f07654636329912a902714248c6405f80be018440945278a4e031aabcc31b06f955de97f927caaeb1e1c0a890f0aae3151429a8616aac3208c03e4967815e02ac4b3820ea7771fac36b49678292151429a83f5040a0ec49dd87870c2925964b38965005147461fc826723a1495e11381e924ae02ec00c852d01b1548e07c9522a8c317242f851238086448a17ac73905e944f610f913d20f25182a90c3fb07b54dd60218e1b26e93f360cb86ab8b9217e217ac7212092413417a86aa890b40cc18b8ea285eb1cec80f84851c4a0bd4a908fd685eb1cec80f84851c4a0bd478783270aca1c3c31f858d118641f47e646aba092413482286ab1e1e55c4ab084851c4a03d47eb856500c61cec80f8327019241f4461870f0c7e1632ab9c20d269d55c6824904d0e7641143558f0f2ac21594031901f064e032483e88c3090a38943878ea3021e0c54a2c900109e6011417681a5014a17dc2fc80672adf169c2f255618aca018c39d901f064e032483e88c3106e20ac2428e250e1e5584751831528b2400427982ed014e06940cf8fd722b23d72aa3c0412a6f156c05e46ab890a389403295471d46010407086ab2a6e06947eb5537890a3894070956f20020bb42919536aadf12147128523090a3894020806501c2028c35583fb051235dc6bc92071eba50ec29694b10c7e083481983ad2adb0e5456546ab81421aac04f5549862a4002242c4852a9155963ed9558aac701c4014554d81e250e2858d07d127907be0f790b0890b121439c873b2aca01e408895631f425534800804b27b15596ab18fa103d255942ad861b0fc640ccab6934f200155b639d8313203d5596ab186091f4151de49e907d28ed558e2428f0f2aca40ccab38f5d022e076c9db84851e1e558c82485670e76415c80f55638e76407c2428f0f2aca40ccab38f5d03b655ac9449562aad7045c9db492f83b6084c243817f125d49ae2b8926aaad3159c49e5567809208246b0492f925e094c9b19274aacb083439d84851e1e01e43f195651fae55a47ae80492152559c0885569805e51048cc55658fc612147879565041a156c254947b0c3617ec10f9275106e21642e48f5d022e06f41ff948aaacf154406055658ae6159c8268727209155461188121271912162ad956101c63f5c073955100961cec80f80c103a2083410481f720663d747d0848702fe559412c848510c5559631f9048aac3156cab055638e464132ab0c7472aa1557e31f8258aabb18fc2c7555ba78a163aaacc7cf0ec9549e02e84f92a4d555e2be807122c213ac10885d70c6d55561ea82f6aa4f549c48e555390562314a885551aa9a4002aa7c3f50759553639d954b860e407a17ac2f501c2552675195478e765516185901eaa87000c90142f580e215f46bb8d79280a458423e850f09d613b42f182c307b64e7c17a80a6aa8301ac05153d1a7a2230aa9fc57d120d54f619d80e5280954ee00880c0aa731504014553780820194051553584e6015c0bc82111a9b353403f5533842205e4138541d86765072a98cea3062240caa97c48304ad54b6459883f2799476e00691da921315aca76487d8de621f4484552b80d613b2041c083108a04eaa94c56700ae162ca93d3c50101549627c891d278a48422cfc0650b3d548e020887aaa43489ca8fc30b1d4545ce2529172aa3b080405c551b8ab607dca584225824a08940e4551987e60eb2a8bc3a705455456038918caa27158c2c655118ac6162aa87c32d28fd21462b08850a82714c4a09550d85661a263218688aa17086ca4a55098e5e153c2cc521d905a208c41488ad00ba15ac03f921d09c1541e2eb85f0aa0b153c3f582050db2186c33c8667241147c62a591f0aa0715942c555018d7a4b92a7fc66f0aba4b121d4c2a7054a0a0c1d48764a9fb157405f54fb8aa203fc3a354f9806613ec262543b80ca0384192d1bd064a50eaa7bc039098953d628b85c5293153ce02b9429052645baa78c54d0b291b2e2ac85430d961872a77c5750a0e165aa76c05d09c524160e88904a9d7209c04254e98a9a4462a73c66f0da513fe2a584ff09a55396083859ca9c744bc05a54e18fc21b4aa6fc559256d4d2e03a934aa6f701cc9bd54dd8aae134a8a3c035016a451ca2c540d83ee5032a6dc09907f606aaa6cd2211051535e2ba85e4a9ab175c0bc85f2a8e71c3ca3954d383ca077c7e754d180ae159c9f8d3f100fd533e0cf85f8a99b24b42f754cb80ba13dc03f54c98ad61382a63c023002605628ffc04f23fe0aaaa03c2d321e61e621cec39d1102501aa62c5a10b71501e4909406a9870a4480054c1a29202d2925c4bb249552fe0ef81e11d352bde1ca8af6a97b015c2b39275106a520aa5dc1e11eb952e60ea9420a96f01c42be84eaa53715ec94d54b586de1adaa59c8bf124152c602080baa95f140426854ad89f61622a50c117294152ae39e86b6a9531594388858aa94f1824a0454a5842606d2a51c17f04a5528620081b4a93f) (q (ReplayFast.packedGroup 6 0x36541c48387109232645d788111072149c10895be8a4f212464c8527199213fc61781bb1af600e425a8389070e02cc6ca8baf102220e440b81d1250217ec2b888c105fa0322293c4ff185e06ec6bd8039096a0e241c380b31b2a212464c8baf1022216c41c821f07120e1429381bc975f074427f8c2f175e0e0402a806300ae361c5f685750a1658144fb8cc903aa468c67e49f789d6010c25d80af0242182481f90be9093074427f8c2f016636540f281d91ad633242a686092c32186a0ddc1bb226e2fb20ddc0b31b2a06ecae18c988377015c27f8c2f07120e144248cfd13ee17ec3048cc903b206ec2b8821f2555212601681df2c222124417915893ef13fc61780b31b2a463c1028d6b0a26484c18c8d20816713fc61780b3193200d49ac8d7b13ee2314415939293ef13fc61791cd1a8e42e467e93591af6584c2b380b31932582c2c5870f20fa13fc6178c99006a0e241c38383226e17145f6805724ce203418d84b71b0e1404909949913ee55ec3c28377094a0ed2b09c4f32426584ab05c03510524e4e05a81d103b249346645359a17233f427f8c2f0166326401a91cd1a8e585c9ac88291142526c05a94f71ad60744b0d5359a39a351c85c8cfd096a13fc61780b3193200d41c48387101a015cb0550b989fe30bc0598c99006a47346a3856722b2077c414882d105e20ac83e884710ca2314b088bed0c7e086c2c6825701961c3c241831b099b0bcc1bb40b3a39a351c27f8c2f016620a445093931992133467e81d5016a508493e80371af62fb49ac8d20899b4e4c6648baf070207fcb0e8d7b097249ec2e9915b217249142a284cd1b355876a1081dd1ad6585ca7b961b8b661864b0cc7eb1b35585e27d960ba46e2fb29c9c1f30c12172430b85591b3502ce2b3907d272635ec8ad80b3199207cc304928104220cac2808d86816713fc61780b317da015c016821f2c1502ce9c98d7b09fe30bc1c483870a0a48846c380b3096e018c4065393a0f647346a384ff185e0e241c28387096a00e4406805717da4e4c0e89617199207540ee8cfd1ad604040cb84a504da084430081bcac2f07449bc539389fe30bc01c8389070e12d4406805717da010c91093931991545e0279516ac270c3c690535985ca0c446b583a7054a19ec6cd51cd89fe0c2c617493da39a20b2482d4f7120a508243dc4b52259210e2b384b507120e1c02b84fb0066162c40b88cc89ff13fc64c80491ac213fc1048c988a4b1ccc36b44ff89fe00bc01e8bed226e35ea27fc4ff1b2a159c1c483850a4a074442181f70406332467e8213255606d2005c8490015210e292884310c6015c5f6804103a221ec6a384ff1b2a10e40fb82031ad6332467e8487042618fc12b48438a4a07441c4838510b207dc1018cc9294a33f2292c52500ae3d545f6452589fe36549538d7b096a159c43d8d4707120e1c4088839127913fe43d8d4707120e1ca91855117da015c01784ff254e02fc0608d7b01fa012c25a8cfd1a4220340bf82cf103e01f227fd52317da00bc02b887b1a8e0e241c181d12c2612d429284b71af6361c02690a709fe03f42d98cfd028205fc421884920fa2094064834f00f921ee9ac8d952a4603fc2a88bed10f6429c05f8057005601246bd8c99096a584a9acd3590056585c64c8209254e02e46bd80f700662fb2b0bc02f007600f45f68d211af603dcb0ac5570e8d4d669ac80572c294d669ac961597da03dcaa353598ace559c64c935903a2584c25a8d7b214e03ec67e9611108641f49d581f71991584e1c48387101a210cb095359aace32642b38389070e4a9c6bd84b509f62034407881f26b233f407d9230ac270744b08820319f958461c483832c1f05fc09d518383e6460ab06c557235119963038664ac170e241c3907d101a1494063560980ba520ab03c56109f253b2b02c5752a5550e62a69438ac0718240fc861cac0316f42f255ff8a9a53baafec54f0e6e16628cbc043232d4a0e0cb9282abf71a6435855f98ace41f49ad55f7a73e02929bac19f26e957d6023851b211d57ce32992d8abe34fd4af7d4752bb9428685088c2abdb072429c80d8abd71474a84509d8a9e4272af4d3bd2489579e28e954cabcb41fc93555e380ae48c2af0c147005156de038821ca7eb158c9fa51a7ab6e469aaefc51d0b314fe62a4919d897a46729c7c011002a4e3a9b4c55b04120484304936927f14c1631c86450b421e8c98255dd83a64e6aaedc05523415766072941ca6cb074c9b255d7859e549a8f8c51523e14e0e18d9382a3e319d48f850818e564202aeac60903da463aae7c04d2b9d574e07f90a6aba319b4a7a55cf8aaa145433684d4ab9b1554280866d09a1572e07e92b2ab9319b4a4c52ed8aaa4bb29d4c5532751503645088ab114a41f441388c7019202041ab858aa55f156ca0641c5838a4abaae3c73d29e150be27b942eab8b01342e294dcab87144c8ad55c18e7a0422adfc571018d56f62d994f6ab771cf42ce538180ca03aca0e51a38206468a386c21b27011c1e386853b0e0d4e9e20086bf274d56e609081c6ab6f12ec03a867cab6b03ec85555b381fa166aad8c779073556be3b895a8ab5b1e1c0a78e9892cf05244b355ab87da1e62ad4c7a108521f0aad3c3ed0f35569644c89230f35568e3d087c4ab4305d411e559f882a11dc1bb43979132) (ReplayFast.packedGroup 6 0x312e3f5854f188307e48da4385824207c41c24bab82420e1602783a702b502ce620830b070a312c05983811756340e102930a9957365449ec5430c350e1662583850166340c18a83170cde341a1c2c7eb0ab202cc1858cd5127a32ac10b8384927b580c2d985c91279340e69383190cde340a8a5c63f2a25163e262914b0b1d31de0cd9450927b31dc66a81df1279312e3968c4aa93714c42a186d898975384620c0b306160c446934157815a460c0f995508167055c0598c410622312aa42d3970c3931060ab80b3217219bc1878c40a85750ac05a5469802a009c151438587120e1401c81d529c606d20abc73102ad513e1cf82a4a87f14b429d86d8a86f1e141d752dda2ae4b72a17c06d01b1507e2dd861ca8371e540ba83daa7ef1e4c357415782ae19bc9f6c7df0da5468e360870b0ff60dda0abc15706220c3c6834ca58ab24ce20abc157194a19bc17386d3054a112c1bb4ca582ae32942ac87eb1b2a1b4c29d85430ca6037c02a91a2994b4fb410887eb194a129c22b92e9100532961c48385007207440fc80b5105241ec0da830f19494fb63608d9482af0c6c1c283870ab2365435c85430fc21b4c329815706094fa6406881e917b22f446153e3a8ea161a9f0c03909ea327ca2c4acf956e1bbc5674c718a3e31c29eec3a705494eee07590a2872f10841cb4ff78ae23fda96ac03325a94e4e2b8950aa70f156ca0f535989f652129a6c55927c54cbe3b4932ea56f15b4a1752ab8aa256ca93fc03d293549c63b58798a33300bc8cc419d80860672937c3cb289d495e2ae93eca46b1cc49ee52078aae4fda671c33b19c5475623e941aa39b157405e510b87c6565a6adc0e324ad34e607d951c9a4315b4a1f4d118ab650da667c0511ab5322e2bf9270851f01441474bc78ab655ca2cfc0ed0b3d2ea6224957493ef112caca487d809a537243cc3f528d120563c093e885fb1b1c93741eb8a761b5a059c2fd102a1fac05981eb0da61c3c397830b1a71205605982fd0e622054329866f0ab21fac36b85432346015c1878bc6902b1cc4a7082fc82af00e443c8815114a20c4265942103a24752059c15703d60bf43f58559007212d436992c50db21c3c059853b0d7227dc02a80631a42144427686810ae60e141c3832d10fa0c124fbc573065a322a0f5c66f061e0c2c681415785fa0e0439882f31ad6442c29d85330a861fac63586d30ca6468c02a8063061e333c5d48d1103d6144465284ed02ae07e44fb51a3807212d41c48387101a212445081d123aa132a885c7311b2a0bf285cc73129c134e65e688431a7140fe83c81bc9b37327c2c54d958ab24eea6b5c1011a6712941bf41eb87120e140ea81ea9a430c2c6994cc9901a207c0404cb1a46a0a9264fd14b098d322e1c48387102220e40644c6b85e61cc43378bb98a461ada17ec31105f921a6398861f820a47ba266c1f326f10bf61858d2705fa32c430480af0ab200e425a8389070a0e1c39884cd1aaa4d3405985730d7e0cb41828879102a204441e805717aa14440ab81f3275e4a02266c559096a0e241c38063101a204445088790c3e194c26684c709ee2f5230fc385070e1b5496c86b9199202ca295c1690475133625a8389070e018c40688a1098e13cc27a8059020a167217ec4b507120e142b8821f0c0206f442e883b0a560bf49a34299820e42720f5c213284244bc0da415782ae2ee40f584cd0532077c0f28cdc8533030c5dc8c6b02ae07ac266806b007202c41c48383284224f44168847027605e49be829919ba0c646674299a84220ac46285b30532130c9fa4299a84220ac462882f10ca20a483e883110d2159c01c8387070618fc10d858d0196095c387831b09060d6430f829905920c641bb8d268c3f15646528609256d13362b3861f03a207e4a108c9f105220bc415907d10ca231431f821b0b1a032c12b870f0636120c1ac84cd1955187e3f585591916077c49e85b30c3d322e3f58559236a327a0f5cbb9246e322c0f5830b195507ae0f58c878ab2321a65fc60903da186a645cc8b19560c5c6584c8b8ab218240f686170b6624f40f2830b1a4d055e6358bb90ab20e141c38c8b284220c44148815244232fc0578609269a055c0594c8b8ab207440ec81e5197e0164643c6090fd6186a49ec03907120e0c49e942098e30414afe4c658aea53c25dccd21177232446b58c8718ca31c46454d7b88e20d22638c50b18d715d48654c659af634845dc8d6b190e01ac648830f18e2011405880c30b0631942798c6b05da043c0514c6b8cde0b949c34c659af631ac6488c6518ff23149fa4c658ab200e441588a3284213140f181d50b6631fc6328d878fd6580a6bdcd21177235ac643806b061e31c4022830b18ee0b9408085110145055e19681569ad700e425a8389070e018c4088839192215641858311279a31dc63f80b30fd655f2195c32b27c25272690c30b18ee12d401c8389070e015c40888391922156497180b32afa1fac1888c7e99fb1b8c0644cc9865a0c1264cc811107130be0cd810704dd2fb60219206975f0bf4460484987120e1c01c927f2841149e885870489ff0114ac641bb8452126413940b3816636540dd8d7b096a13fc617803907120e1c2939421105220340318d870aea015c5f6850b1b365424082830b1a8d149e27f8c2f037635ec01c84b50166))) (q (ReplayFast.packedGroup 6 0x47e74881c31b6239dc08988bd0afe047c006804f2146036472a833f2aba1c3c542431da2724fd2156c8d511f9047e74881c31b6239dc08988bd0b1e1c3c18e833f150a5634906857f074e0ab4036811f01b205a49fa8159118a16cc45194f8855b0e9c61482ad07b6128c0d083fc950b48342bf8e911b6239dc6148e5515822a14ac64ac1a85e08441178e6725fa4fd2542c7e307b6128c405431d9d2215fc36e8289038636c408988bd2146501400d805500da3aa42b0831d15822a14ac68289082e0e9c8758ab6950b36c473b8e5502fe2a149ac81ab07f60fd48f6431d80660d5c18e80811042207c45188ad098a131ca7691bd8eee23a682f890111ea23a22c7c57f1d2246f419f858f2b1b0c2474d458fa41a15fc0198c290b1e458406c8ea9003601b448e952707b62314164839f11464cc4154458f806639dcaae8e552b1a0e142d9863f0b1d56361d3820b2b1a08daaaec211006605fcb228e670c7e55742c788cd0b66219cb3b5645aaba4bf60e9817f118e23344118867010a0d6c12951bd8066428ca02801b1d522474a9388c50592228c2638653054d070e0e1968d237a4bf4070951b07a60f6411b51bd87ae0f4c1a1804101c259148de568d985a070ab45c5230d6506fe1ea83cf050206fa92ec06517d90c96022852324b9070e0e18ead008203846c785230649070eaa381c2a7970f449e556898c024e9ab43c5232d0b0bb48dc5683886243aa092c12500515a061c5838f0551551e0709546acff148c8dc567d8e2225b205cc207017159ee879879aacf3231c9fa418d8086063408f8154acef0954b2894be8387070cb3ac9111d0959a63878bb883870bb474888bd03863ac4a5488cb11c2231445187112cd23aa42b080650a4659c472a803d098e194c35991898d0258f20e1c045185201948c4833d067e0bb40e151898afe39dcb348ea91852019445e906b04220bb486096750a524fd446288590a4659c48c48e5523a2399ab3ac2ed008a15846148065096a4fd4461960b1cce08c40e142e985d20b6c1ed567387fe0c12b38c52321a559be0f881ccabef05a41ed41c38a4657da0b7c16f038559b610b96648fbb1f8c3ee566b807a131ab34c065015a12ecb3480e10082458c9ea56698afa019445e8e912742144475884ed0aca1c44a54868111962384b1e50318a22246481884ecaccf11dc1a1563d8d7e58f2a4bc3a7292d59960eb91aea34f02b40f991830242056c1178231234d594eb29926308e61204402565388fe11c440248bd917a594cb129661acc22f9c27b8d80acc313ec27a8be2ac4b15f4b125653917a364c3ca879309e6019427784f51b0947460e9913a917b22f46c784fb09ea2fa46c18065015a12ec8b18041185122f645e91d12ca65982b31c3210de9598682784f71c5d597e00c855b03ee42fc06780baacbb482c8c15643ac861f3c3ed9111255d4da62e49368acb705a409290beacb3012cb2bc55b276559562d992aeaca713ccb2980e100820c92b29d1d11d5959460fc9478855b0b7415651d189ea13ec45e91d11c55593e0fb96498c1218728e8d1d101c201042798325864a591629680bcac7f582c46155efabde452a8e8c4f5117a3aa28c4c065008a0294176806523120cf4860c691218146260d4939f2416462245ec8bd2c7e59142be84f300e213b4346868109d6545425d85df23a1215e0bf95dd03a6045c42b51d19fc2415481484f3096a0c8435f96491f52180482a856f1182222c42f870f2bba3d942e491d0ac9b085c3008636aacb180496b95dca3a317e4ab2855b2c6e202c106820923a1592e09081f128a1592605693c6ac8f18240e553c78ab64f1ab22c57d09e601c427686932a2a044ca1e563f917a15f427983251d5922f6b1f84fb1c2613ec2be84f300e213b434095151bf222f471956438ab607dcb1b543da2c250f4a0256418fb61d92b1fc4f30afa0c9474884f30afa0c9403884ed0d02545473b8eb1117b159438886bf064222f2b1ec3210de506fe11b81bf0051070e23c81c3046d0c9603280e100820c9245ec6f3117a452ab1dd6370c2e1fa49045639ac6e1f6c90456378c3618642e39208ac6b078c12b41578c12055a9c8c609272158ce0568065008a458a06ec33701ba11cc1bd421585420852b18c2a5220e0dfa961c011258558beaca962f039943be0f181df21dd58be0939342a77701949dd4433886632040ec8cb2ac5b129422d562b8a62150c36b562980de241ab13c0ef00e245841158906ac4b1e4c3ca807109e1588e11381ca8d97156436986cb0db1371e0ee81e51b8d3fee18783111ff558860778337045a035ab0fc5650ac23f7ab0ec55919571fac655561b8f2613c2999c559266547a62be831b0dd201c427591e924c558662ac86d10a86185284bc559212d07ae29681eaac2f15aca124c9f993e4fd2b09c30f1e7d58462b1960b8c0221028ffc3a723fe0a94b02c179059202121b3c2a504320dc41b390a2827705fca018005027557f639894e6a89f0b8ca2755b38c02085c0dc508f80ca03ac021908eab2f0e2c1c68458ab2b0e441c681ccab1b05bc0b49450aaeb4944a7c557381b208bc48351b58fbe46d2aa8c72f0a421adaa8ec4f50b15544e47381cc9227244c38a550b89ea5162643c1f9190d54260f68227217e006406c54dd8af257aa683c72d0da9) (q (ReplayFast.packedGroup 6 0x581c908960907d60a4c86350d1a1a253dab5cc6812c0d43462d9831128f6405a343c8c5118e434434356b3807202c4b5c902d0aca162c46288c71056228c41180b529ee131c32996a723ff16ccb598f4d03ce47fc7c781dd202d5ace09a81d92d655ae636e96b9164d5ace04296b31f1d5ae69f094592a4a0a4c34343a1823e070cb5080b102260e847e28e13205a1594b5c96ad20495ae6a6a93f4ad4f24447f743a1a41a35046a28fc52d4e07440f181d503be405c7c78f4d2cba17240d083a0ad6f081430c56b583da37a2307c60f0a1a1a4c27585e322ce202c40487ab0fee48ec23f9262ad670b249619696ad6312a4a1656af862a401ab56c50d0c7e2b6ab55c3f107b5070eb5096ab023e070c7f780b112215aae08f96a100723f14b5196a983a207540ef8f8f26f23d32b53cfc52d4b00e4b51d69f01695a86185811ea1070114841569f905631fab4ec6530d6d57b6038857d09da5636a0282c328790e861d0815ca35b07b41384d5ba35a356aa80c56f2c154fe60cd833f83f6054a08fc11f23760cfc75653078bf6502289dc1db227546b6006801101c6089c0f495eca33f16cc2f9506b83f60552615c3a302b923562008a92867f047c8dd833e917b01c446a9404867f047c19f84f309f613d445e4c27a40a064405348bd9b623aa407481a5014e4e84170943c867f0cfc74848b783fe055219fc8bd067e047a156d4c5055a245a307c57d233d0cfe6168c291856309c19f801900da01bc03896971d52399c300860f0e223ac48b3969c8e03424c410881f0c8b228c45694f9284a16cc45b460f8ac600cc25a858b2a4e231446182cf11462234456868729f2131c32294250eee1764a80433fa60e1c44758857f0e1e30a461680ad20d60cfc19e92b10e0203648d682690c1e45a28d6c27109525632380c33d0afe02b411580d122ce46b413b860f9012523430987cf0c1e1c049fc506b9d6215fc83590a304c65a768b487e32b194c1e2b1858b118a231c451882329f216cc9838e85059e424c0428ea92d3705e4b4cc50d0bf14c1e2b1858b118a228ca7c85b310b2230c25a93071caa079c0ff819b234e399c74d960b0c025a6435f8eb0ad3305741d1804f02aa30b4b4c833f067a4a12b4cc11520d6084420081bca60f0a2401985630b16231445184c729f21ddc2d988c3184e30ac25a85b52d323ac4b4d86bb2c16399c0f686092c46594498386188d771aeca80569b918a228ca7c85b5051200cc26387770b66230c4568563184e30ac25a969b01be498c9228ea903da01742718e670c865404b05569b9186089c73386bf2c155a662b1858b0dba1a1cadb8ea8ad2f089ca1848bd917a36c2b4ac6230b0d5a4ead683b10f021862a16c7e310154ad63ad87f6917b22f408f92b528595a3630c959302b950b674283131d354ad60d280e9040a50b245ec11f038703a403281a52569047e0e1811f2d1a22f28d2c1d702fe0e548d2568da0525a347f05655842e5952433c1d710cd5a36717968d2d230c1c805568dad1a559c7b24867acda218c42c8866ad1f05e40ae568d809605fc2ad8bc700b2121c0f091c327663ea28e1c21723865772b2ac1d704a5525e34e84f0a8a3008ca2851a78b92525a45ec11f1d59195602791a6823f070c45e8655023d5916b2a94f8a78f1ee420946558caa59147e2968d204a4fd42be8071097640b42b280ad118622ec28684eb09da18fc2eb85df0d1a59347c78d411a8a4f1ab46c6552c8a3f1470993f5205a1594a6ac8c51186231c45188ad104653e4a1296090b665352b3bc2170c0218e2b22c6551f8a384c59393f500ba158401988c51186231c45188ad1046131ca76955d8102194c34082c911d52c9eadb9024962b075c433c4012b651a1e02e85610066231446188c7114622b441194f9098e53b434380808cab219c32a955d1f722c54a548fe5164e56dc7ee4b279f722c54a548fe50afe0b3c01980ad0ac2424ca938821103e1c3c45188ad29f2131ca1294ed0b66194c2eb868111d617cc1fd82f707aa0f3c19e806f056e06ac06f8709009215040148121046d2c561678033118e208c84980811fba0154b2288c71046424c7ee857d00660b3c0408055010a231445194f9059e559c7998135062614347e784ed041a2c9c3508b14ac8b1c44b22555d90ce5572b22c21d1fc955765e383091f9d23ae39086ae90cf219c32a88eb27e92b06560904091d700cc25a88c51196231c45188e1104653e426387772aba159438883212c7a1afc37a888d0f4a168cb2284db11d602140bf83072ace3d02475c6430f1a0b3ca868d1911d55916b3b817f2c8959deb048085059e401aaaed55d060e403aaaed55d2b6e231c4119645aace3d048498f60aabb231c411817f280658240428055059e087480354918592549a466c2830ca1219e9fa8655118a228ca7c85b3119a219c42c955d178e18fcab39490aabb2f1caee92af06123e62a48cf572cda4abc793542f8fb61852560c21d20711956560942e8b43168432a94c4a85f0c1c70352fd82b6008c15551ed825e2032560cbc70612387208fcc2d023d2a162be949091ab15f4a1e82c3233d047eb3a81c31b6200cc74888bd096a0a2408f8eb10aca1c44a5488c51196230c45188e1098a131c3bb8eb11d22309c61586bf064258f4420858f8dea190c2d187a525c9) (ReplayFast.packedGroup 6 0x4d32b71c30f1ff131de1878ee8836706cc1d3828900720b9c15286530cde131c45088ab114a41f441388c718ee5b8cb838cf91bf23f8467a856728515c1e1d3804f05ce0a8c14081fd1a665c4c25284510e4a5c1ab71c2e71dc63c6468e8d3298ef0e9c173804f0546008c058810b03fa31daa99d45f0e1e4e0aa42d35d0ace54cc063493d8fd6156449e88878fd6156436c41b383665b8ca429771110d5dce1878fb6aee31cc4253976f8fc2202a9c1d4552706499abb6c30f1c09221e01c84c7114a231c4558827114241f44438df91fc2422e02b94550ace517c06482c92115221e01c84c71156209c450907d03fa1294443976b861e381aa42d765290a5da61878ed6adc700e426380b102165b8cbb4873103fa5872bb4c8a3061e3462062d35d2a66031268cd00b0ace3462b71c0b102165d94a42c30f188a1cc40fe84a52df242e46ca87eb0ab219ac2a194849a3b1c3c39295031e3906cebb3865321720c3c0d98fb89a33347468c96fb1c0d0c0639892e0818b015c062808106360b241bb41b38072347468c8e072016159cb7141af80ae02044139495035e06cc18088c0aecf194c85c9764adc75b8cb7d5765861e3bc29f4c0810b664afa0d7c057292a02040d793e8aec71fac36552bd8086028c95e80a6aec31a04bafc5230d615d763298bb8aeb7527c3149254aeb31444035937c8cfb19f4b2e5757898e131432985b326215a76b4e84c6aeab0ccc19b939eaea701acb3846bd87221af2a67c523299d4976075925caea3125491551eb81d647aaba7c523210d5d361c5838f05455c562539714ae971e4c35a542d894e50b2ba4d51700365812ba3c1df03c6373aba1c4c7098a194c2d99742ae8b42143738d20ae87013c1d3820b25f95d0628e855f29e15cfe39e8c658a123192b5fc51d2d7d5cf60799734ae77416c1bc5739a0c61abab9bd05b0d6d5cd628e96c2ac9314242ba8598a6cf460c9c893672c915aae1c596aaae6714242ca57318482517ab97c1f9258642fab96d3dd2722170c2ea86632e57102c3b257298e765c7ab93c73b0d5d5c9685692eaa18301bc86057238e761adab90d12f24f95c7e2538376a663228c99842418ace231446188c7105641f4411927d24ea09049ae571d82f2592ab8dc16903555c664569424ae2f5404461571585ce1cec1bf540787da501ab89c4a506e933366658ccd07b55c462b88840ae1f19fc3594e998f0a3a62b86c60125ae4cf23f4c7d70fd248243b285bb0bbe49142d8970b803213aab84c1a5020245ca197c32f01694a0e0809282ae0f11dc1a557058a9a186a443c05726ba45bc0bc82c904da221c1ba4d4d80ae3532b81c7910e0d5c0676881d91d7d51461d39450adff11140e656fd8046004c0ad56fb904220dca1456f987160e3422856f78ace517c9eb80caad1b066c0ff85c92d194d4e2849352a8a35144a8b55138022544ab7ac1ff24515bce39e91d2ade3143456f56ef824222da948c4f302020b9494856ed8f222022197c57300ae20a4416907d1046031c064832f00fd5bae39f94e4add315ec2e385bb23621c2c38487f10d2a1d92b73c48110115b8639d857b0d1e5b84a2996d520b55b962d9947aadc7228c9ded3bd28f51be640486b50fda1be2b70c73b2dad5b7e3d5847f0fed5b762d99423a846162aaa0c5112a815b6eb69877d0d6d5b66339878105495b5e34786b4adab0ce43fa8706ada71adc35a86470cfd221e108831b01890cbe0b1846b065e221ab68c68f0d5d1be634086f8ad9f20ac4518904aaf30b24abc56cd822e5a22b65c73b2d93041c8e956c78a6e14bc2cd51118b8e4442b62c07109d55b0e39c859cad8307e430d56bf8e721adab25c3a72c955af603280ed210505f60f9860902f9478e2a691e2a38f15348e3564983e65922b5dc1d90169576e00c95daad6707cc30c56a984161862b50c1dd03aa3f3aa3cc20b28f1047e08f96a12051588e2919082ac0b067c192415d8b920572a97c1ed2c8d538e28686ab83361aaaa6ac5c90c311106237844111cd21360c3884d11a216e2a05c1ff0c3147fe0cd81ff0c3209c44fb815ca3db07b43049622916f066c2e488b6a3d3194c356517f89ee4842868d1ed00fd17fe2ff881c91e3190c3bb88198cb6206447850c783aa538c0e14b27897e0a0c014493b8bca17d235ec38b02b118d635e85ff108114a618a900a845b18240e741c383aa480a08fc1c309f65a8470996a1038613cc0328b270afa589427585e3023e03a40d2917f014e08b46a09204823f047c0e196a1127612d401c84f3164e15f403284ed0d0213ac2eb902d1f8a159431f96a9016a20c4414882f1056238445d8865118a452c38791e90c6a14a437c87ed0c6254bc4044b27ad42070c27a90249277070c27a96a1164d244e3be867e92231e6c49d87ee8c43067c8d3460f833e1aaa1d0c5f92c0a1ada0e1c11f03865a841d085631c265acc3878d411a8a188481280710afa56dc3074621ad661c3c01c84b5122240b4a6a85890c42244c26388a1115a581ca1286df2815188625a8821103e22b4b0394250dbe188444649138ca600e490882c905261abc7f786812c0e22bc41588a3016a47fca7b4911ad66017401c80b10dba431c2639359114222ac45688272c0e48441f582b312262444169491390ea244a863c6dd21a2228445588ad104e))))) (q (q (q (ReplayFast.packedGroup 6 0x198c339831b098e228483e80cb042242fca9781272e55454609a813126ba45449dec82105f2203a6c8c039094a08149de8057114222ac83e88272909363601c870f0e4a5dfc89580b5105220b4415907d10462314a2f8d911b1a38bc82a857329e55dfe39280392efe36446c68e2f1eca41542b9830f065a5bec8a89781914604d4262577f8e4a1c3c01c856728be231446188c7114641f441184c7098a194c3f481d9026a4d747198de9061e0cb470380cb05ce5d96108972e8fd3375c6488c9529e51f5e3eb83111e0d1f5e6e18f19013e3b0462f8c5d007212943f48653098e44ac45081d9115a3b4cbb286630ce65dfc3b2840b0fae522abbfc609024e16ec2d885d70bbe158ca128f148fd3370c78c87e91a3a12d4bbf8ed303b25b96b72912caeff317c62e9765250718241028225094a0b9ca27972f06ee08a494183da8fd3317c62e8039118a231c41588a3104649fc05a84c51e0e074409a85b32d6e5824a418f1500aa491428684ed0d1a1fa2b99c5752e655df62a7977b8aea4462bbcc51d0bf15dde1bb977387820d2ab4cc19b2d312b061f5805724ce031c1588ac0aedb131c32990b8ae934d0409181b2ae6307240e68229081e239c36286d0900f1f7c403572d8a861872b7ac68d266552ae91b8fdca7e70bccba952bda0fa22b4bad4ffb88de0df2627c04302025bd2560c16308d6438204fc311013e2b0439b861f1582027c2a7873727e600e425a92bd189e44b489580b50b66194c41492d90da641f44568ffb009e0b9c961974d2db24fdc0d985d7293e5cb428494aaae5b3864971903a9ff73fec9718d0a989f4af42a78737007212d46dd8c4f189a44b489580b50b66194c41492d90da61b544568f0918ee1b0c36282e725865b643b281b30bae585c2ef8f02a57b074439b937895834fcc04f834d1ad23c1c6b2873d1582387408282f325792b066b18d6700725bdc89580b52642194c41582c905263fe4b7d832f23b615b456056f783a24de2b51c5711a9946360e8918ca99f42e43f58d950cd6565cb15861d0b864d0c1878bcaa7e7027c39e820b26f314742e49375a48a53c295ec52106f20dfc23892bca5070b0c3574e5f861e37b2136c653252906cea098e5e8317041c699409f831606cc136809ea453194c64f426d80720bcc136805924524a0c0e896a2a5071cc425a8c6b0ab2494c91a81d5225a4fcc89552538ab246d291ac30f1ef548a601c922903a207cc05a94d91f3148a601c93791f324dc4914903884db0bcc02184b504da1cc492981d1225a44ac2d986530da6113c0cf8159003259c268bc73121721fac2ac8d950cbe19acacb962b03d6151c2a0861d0b864ccc1878d1684db12d413681d1225a16cca67426d85e600e4136937103aa44ac32993dd175648a6288937484db18849bc826c9ad714442754bab861e401a136c30f1f0506762919374813f06cc0c582f3033a01642b3826d0e62027c6359774813f010c01c8101032e0de404f831b00aa032441b882b114602d426281d10b6648a2136d2371f9d06761798bab033a1cc491a8d6b2ee506760218fe11b1e364c0fe8101032e12941ba809f04da0064034806708fa06741ed4bab97561cc4b988bab03a248e6398961c97572eac89582f30ca64f7401c80b510562314a2f870f1ad634625d5c2f32e920bcc0e88d1902022eaa68cc30f1f712eae0cb84a51ad609b41ba870f04220c6cb7b41b38316346417981b31e0e31dc33791db2c0906ce1798bab036648d633793dc97570bcc5d5912b0ca64f74bb24bab98be31740e881d51da65d94b968baa9a33062c02182f31a323b6c6278f07189a04040cb8731013e48e41bf4d19a46a0bcc68c9765246b0bcc9ee95170cde006c9418ee29a331cc46b597689097194c16493dc8bc320acb7d418b8162062c11f810b1096016468c8289009e0b9cba6976d2eee1cc433795fd246a0a9c9fb96d905020a0c85687cd0eca17840c785bf0be55dde2b380391ace38746b1931724325beabb6cf072d1f1f7cafe4d198316212c02c80b1047e042c63b8d190e625a3cbb3d12b2eaf194c9f6568f9a164c5e2b380390482090ca564d1980b2338470e484b816208fc0859715016208fc085884b1a32445cbb68731007212d498b912b016a44b49908653105a16cc16486d310460dfc9ae844d08965a3a68ccd190e624c5cb98d12b0ca6538298bc1d124a71cc43f58559229f58ac8a74d19aed633862b380392e620904387949d2706131c12180b5264220ac1498d188487090c66ec24d1a99212ebb281b383665d9c89541b383aa0c3c3988c4518863b1c85c87eb0ab2365433593972c05062e0d98059007202c4425828905ce062c76d810b1f9e37c466e8ce10ace1cc4b7d8379270620ac18d84c5016a51fc2d981d102f24c5a0c5d77905ce0164bbb8567009e0b9cba68289007235a46b38e1d1ac65bec41588a3016a131c0e886532eae0a9c961817903160a04a87947f24a6410418d84990e4a0ddabbcc2e71e0e5dde027866f258622dabbac30f1f614e0e45088ab20fa209c9c1484b8366016463b96e31096342e1878dfe909702cc2b3812b0072015cbba84c726b22284455907d104e499c0639455056211ac0b183eb030e212c444830f1a155dd6059856700725dd40e880b5264220ac1498d0b2df55dd632997078e62) (q (ReplayFast.packedGroup 6 0x5d2c9cf838b15ba1adc32984c7115620cc8ac934918e52b761878cd09567029c9df939f07161d443b08d1b0cfe2b7455982951591534e07582f329a61cc41bc54d38d9a03ac03290a30abe5014179908f210e445c5d58d1906f21c3c55993e124360a4c0ef8f40a95703acadd54858fc631029dfc7930e921d54b8753b1852a43aa366c4f301d60bcc053908709821b349d8962522c25014199847d05e64e7c3a8873b2da543363a990cca76303ac9d8873b277b0bcc1bc53b189e60bcc9c083330e764ebeba591f88d9b13cc075806505e6028c00a80a7246e02b439893af0afa4584a0296c508fa05a42f482370d6e156430485490d9a18529d7c73101d613cc179837927070bcc398974b27020ccc8fc5151ae8e45446e45353862237c29a5c5c30246055297ec3a719c1371e6e38de103b2373a670c04f19c107f60fe87eb29a94a0eb508f9903c63dda91cc0572805463618896e29f2b534c79981e31ead36462dd85b085c70b8c16c83da881308a4204952e99f30c447e74ce1898e131432985b325f92e760cd91a695b715343048afa84ff131c26281318ca616cc36540c58a464e7c053409f84fe04c4062809f05e61cc456d85232e964fb4329912b03a2077c0f28f9496f70c44bba409f818a04c4635809f19f231da2f0cf3903c63ca2197c561282d09fe91b813199c204c4062832f0a9e027c13f85e10ca619bc89581df173a2dec72f4b9dad9645422f0c73129c21b4c96c8d0b0fca178213fc731007212d41a6805704fe2e7432984c7114222ac83e882726ba04b440b82f92e82499a68ec5772321338604f80c5065e153c67086532256074491c854f19c219bc63b4ce18e62538436992d90fca178463bc311277d04c604f80c502620cba5cec73106024642098c131173a31dc329912b2d96338263bc54f0e621b4c96c87e50bc20c4463b41b38da61f9436a93430a1a177cb8581b2992b194c648c73127d90cbe1978d1d11510cbe197809f018a32540588d1d1922042c67a8d911a170c446855151ae8e07946f84d91869a015c13f91f503ca5dd213fc039096a09fa648c0c50e623644bb385590e6207440ec81e51bc2342c3048c909b2300e425a834d04fe015c2b38039096a07446c88653098e4d64450812d20fa203417c92669b235c1c06245e185ce0a9488385e1076134760628cf98e622b6a67ac73105ce19bcb1895fc992b1cc45ce8c952ece33860ef81e51db532565ce87312ece15640e881d903ca3b2c304873118ee3246173866f25865cc25cecb7b0e621faca7095fd0ca644ac0ef976896f7129439885590fd6538410295fd0c0619acb16957b076617861bb83c32ee50cbe19780c5013e02c4973810b0bc222a43f595fd2c2517863988adb0ace1cc401c85e127065d5c2634adba9c2463491c47d7854a4b0ca0996fe8df31564369962b231a186a2f0c3111b9d0cbe062809f026304c41888eb882631facafe830f1d690316062824b013e0314098832f0bc212d437c8fe103be44b42d987d711530c4402c47d7a2b220a483d95dd2ca23ea237cc09f018a04c419785e10df21f5a3f4d69f22b11f5e17980390e0e20b441588a5118a131ca2f86532cd11c1e8ac927f1f9d1be604f80c502620cbc2f082f30fae1be4bae912a8df30bcc09885e10fae159c05881d103be07647bb86090fd222a445088a511c241f445688c728be3464b2885bb0b8e1be4a5597451a4249548428fe50d02084418d82fd0396435438346f98a4633dc67d82f327425d647f285e92cb61afc196934b215a1be23f4c52300725a723ebc56700721c3c392945f118a230c41588a320fa456405a84c71fca07643298f771a325cbc19693ae8bc33ccc7b2856727ea0bcc01c88c5118620ac451907d016a131c0f181d50ca63d5c793830f0bc23d047b4972f2742084492a8f608bc30c3c1968f412eca032a197d237018904c676081311e32092e39e861e826348dc77181df05e64564415912b118a194c2918d1d0d6d031604f80c50fae04c46eb8df922b220a4415907d118a4fd4717873d18ca4dcc7154131813e03143eb81310e7a015c01c84b5069a092c8fa8cf519f21474a78827f0abe00e40e892832bd1092e39e834d1e66092c64a8c91007244ac99080b50ca60a4c164882b065e5bec7b4856d26a63d82125c54d00ae00e49d8807f049a092c28e8adb226a2e741b48f69065a2dea098c09f0162042c02b8039096a0d342f091f51fc209fc2b3805723ea33e467a8039096a4a0c262813502624d749de947e8bc33ccc6488f65192a33842b3931724fa0a242f047d79d82370c77191f500ba456478a882b118a4fd4b9f8f18818b5b2c04f87d7007212d41a680c50fd238bc7b2805903ca09fe895827f22591fa601c84b5069a159c6c8912b225a02d4414882d20fa208c3f4827f0622387213fc0b5105a208c414877700ae4c849ae90d1052609fa6c8cd911c3a07946eb4d918ace00e425a80571b2207946b18d6725064544262528380ae00e425a88ab1146209cb7d935d28aa0a2c09688169b230c447ab4d8d89624baa062c4b5018a5b9213fc18304fd03166c68205094a5be401c8d911b2638bc7b281d91f520c3c80592830ca6131c45088ab20fa209c0624d919b1a081425296f90072159c6c88beb1bae07641878de91c0e0b9c94183770ca6) (ReplayFast.packedGroup 6 0x441c96383770d865ce2af4c5870e0e5a3c73b4f218e6a5862383d77501d6161c3838f212d1e375a790c4f50fd203ac6fc866f21724d4a383c03909ea017438391f510a220ac451927d29f2131c0e881e303aa16cc3298f212bd259447ca4f2185ce4b0c1528cf50e6257f4a09910706ee03440e490b91e411c1e38397591e651c1e17384f50ad65e0c2c597590e1e50b47ca8707225620a432988ad2d721ababc1c8c5118e20ac451882324fa53e409a9608aeeb5dd42c3968f2eca3a8abbfc8c712395dd62c385e12eea03acb4797651c495dd627c93b52eea5d3c7ae577585ce19bc39882a527ee0e2cb7d866f0e625384bb3c3111ea15d96173972b8e765caa2f0c5870bc23f5cba7c67529e95cae33a85170d6d1786b47858781d6161cb9585e11e7e3edc70295f51d05178607584f50bc236947248e6b127b0174ba745e181d65d942f08e072bea3d022f0c4f50e6217845e48dcb1796077cb97912a8bc300e427a95f510a220ac451927d098e07442f0865312795d967dc97598e6213d4ba0c7df0df15cae2c384c101d65caca9f8be719e6323cafa8c24ae575cac18785872e825d62baec73b28595d660758db12e8f017427a974f1ca95d0639884f5007e03acba09746aeaf0c346d457418e6200fcba0575580ba13d4ba7d67928055d1e5d88bb324525862ba0c4f52e634fd4a08c05d09ea231446188c7114622b441184c72c0e5044040572b861e39dcb95970eae5f194cb0cc7df0ab258649fd86d0ae571cc46028c032d3959e64119678ae1f0c3473757078a2e1ac2b7dc5c50e6a5a563ef94df2c32199630286648b0f161c28b86dd01d61714b4a56e5842e577430096faad2b1cec2fc85ef02da06ac1e083f925d559fe1da8785076a0eb41f986af0e9a0f0c34c563f8c7e47aaae4c73b1015557e28b95c8904b19b485c458781d6161c7008fff1e763eccb018e7e8b0f161cb1f967f00ba002c27c96951c9e39c40bf807f104a1cc443287df1016120c2538e9503c2557ab4ac1bf09f24ed46428c830e625a54b4ec7eb21723654b15866b268616eca6f569589f24ed418c8f50acff03ac1878daaac7f3f5c0758e2520923d74751960389f24ed2afac4f7276954fe9de94ab81ca3444b7f53bda77a02b4b7f820b222e1facacb9438a22f445c75654398fd6082c2ac873121723654b1581eb0cbe19ac2a0861d0b864cca9dec00b277a13dc02e93bf2dfe50e41878e74a8731fac056830f1ca6308c39890b91b2a07ac32f866b0a824ccc13d805d09ee00fc25b94391cca045c406881f280550e63f585590b76580a9dfcfe11d5a47d47b253bd81d60c3c6d7400b896e03ac8248fd51c4601749de80e50aba02fc05e827b00923d6c0188d1103ee01647cf91a5022e002a9dec30f1d414eee2d993958c12537a9c7c68105921ad29c1d6db1001001e0038304a703156c05693d90c1207dc9c745998aa2147439e8598a5bf1474a1c4c7187da0b4a483d343110d03aeba780eb00ca57d448380c525be31c460e52df920e03141878d0e96430e542008b20906320c4aee4907920e02b403292df267712e40239162a5bf031403280eb1a1a0c3c60d804124bb459405e51eb8c02085c0ea856f218e02d40048829105622ecb0888c50c721b848a550918a32448a471c6bf2c7d114e3f584529063593442f88e28de3159441888291056238442088c52d2a1bc2843c53b0a5a4cea483c73b01d60bcc2918907014d1b36188830f1fe5161e2c38e4f007639fa2c3c037006a3cea0dfc30f1f65031692e974f2702161c06286cd18e23a1a062d237295631c406241a985e6433a062c0c50b0e1b347568e851852395461693952eaa01149ca90870aca03143668e77185a30a425a806501d602b485180d70a6e17b40d486bf248a55940df920b1ccd422664b8c9307b5161e2c38c7185e659fa2c3c58727021b340628eb0920f5a749cf83332779161e91b94ab05e603143668ead0b0e13d407584f3014e06a40ca8289018a13049df80c50d9a01940758c292a7e3aa22c3c0c50d9a3ab414480c5098203ac29193bf014e42440ca81a9018a1b3403280eb1852241c2be8e550d9a158c06284b5185239dc754863f0d7e5594733858706664b7a2c3c4b500ca03ac06b920b058e1a048448587118a232c461888d11c222b4378862d09bd300635f9500818b48dc06242ef98022ffc1ed40c585e647acb728c7127065b949dd833700ca03ac06c90f50d9a031417282ef181a3024ab99706ae170114ba657078d9a12d49c0823702d24e547248e871d0639ac72d85632d4103169c196e527760cdc19990f50d9a03ac67a8c0d18120312b7fc30d00b15bee42c88dd0c715be61868c14a7070bcc03280eb2dca03649dd8337066643d436693832c4a14440538169273e08dc1868c8718294e0eb7293bb0a464e0ab72c0eb0afa4e04179873106f20c0432f90632dc7148c35a56c585e6461ab50c6bf2ac95a7603280eb066e035c239837c8d9b52ac36656698a3e50e2a55c521295558c62f986050bc9584e3ca85f2a6ef082c9bb55e983aa077c79354f3861e346a67dccf719f60f6a098c0391056228c05a84c7098a074409854d38b92537a9a4c169046d1b3629186cca11f1c3c2c54ab38fd63102366d23701d60bcc053908f210e1b3401c84c129a60ccc19b8ab30e62))) (q (ReplayFast.packedGroup 6 0x2fba227c2e70cde57f422782a4a4a315649a087e50da548d63f595fca44719ac999520b8cde1ada8e2c1d52389480e4308254a38b41eca8080092405453e090840b2cdd445e8b0836d24c5345e02993a89a171e143b24cf9a0b647e2670d2eb10120cdc5bdc48124c520660be90ad07824baa273c4b90aa653d42e2867109ce06ac1df92090eca1eb430a467d8bbe36421d2c3a50ce60a920bed20b07b60cdc06f400b80164e9405c817d00162dec0758bc3178a02b4a1c8df882fb05f433e84f90172002c36e80ad16f633e440c8d1904161cc43f586f92b2e339ca1c4819805a082c26d8819074e1f747eb925119c133e66018c05287239da5bdc0b90016136c36e8d0b16f6206467c4d0b9cde39dc40c830d1cd519f605c8fe119e633c400584db0dba02b4a1c88192dfe3eda05cc00b274a03ac36e84db001602e433e88191a2e342c2ac87310416533a68bc0eb015a2ecc5d88da528725d5a49ec5b30ca6425a469d61929a6233e335946e90331564398804f05ce4b1c33786c3054e0a049c5467d81d636c4bb580eb0622206470e40b981724e9400540b982fa002c05c88cf0cfa1cc42ac820b0fd6453a33ec00b0172233c46980b9001603ac2ac86cd0e62136c36e834d009e0b9c33792c7062219f2469c0ad183a306ca1c968f1cfe0c3474a48cf9d460c442e49479206521262eb85b09033082c1d3804f0b920b9c0ad80232a2d1f7601683a7009e0174908807f059205e48e2951682fb2d4400540b9801605f43ee80e5009202e23eec17d0016206435f856b096e212445088410bf61f72424d4f90b6651e240cc4c1001605f440c88490416345c88b4849984a4ef47414819806613dcba188ab104e0c7601984f700ba01fc0bc91a682fb002c9d2817c83430a9c141948882fb00cc27b800b03420c7440c8851062246344158559016a17240be81d52469206600581a1063a488c74d830d1d090c7635f803309ee04ac2b584b705122144451888d29f2131c3bb85a30b72234c477865b0c860c74b03467d854e016c36182812bf517fe173974c89cb1cc4337961883431afc27b805d001604ac2b584b700b2068427281e3109244b4a10912b10521ddc456884129da585c2d1878d0d0653142ff88ce89cb5bfc74141a18512016427b800b025615ac25b81a123b213948969421225620a43bb88ad29da585c341881889cb068402c86bf0ad612dc49e8e648343016427b84b723064e440f9847911ce06840f19441225906862728c23184a013c05681212306033c2e4936724c214bc0d0867ca44700cc27b87312e6124f6200860125ae56ca272cc23184a013c090918303e608bc2e4936702b614b41d196292cb9002e07584e501ca488c005893d1a2241666f6830d1be124f6005922309ca039449e90591a220c3479656938a921f949a1505989ca039468884e52446002c49e827b0d7e017401880e50ad612dc2ad80bf03ee0c347b78117102e41629f1c55b03ee4f8c9ec4935802224d249ec0e51e523ee42ae893ca7c700449f1493d9a2202fc49e8fb0a7c7182449ac1cd217e11e449a493d8ad612dc0e881f72d9a3daa370c6c50829002e911800b09ca039407586e109ea13e49f18d11127a495cb3fc30d1c2d24f61868e1c8dc31394072922301d624f43708dcb1a220c346e746e1927a13942ad800b01ca59fc05f80eb03ee1b84b4956b9a74638929f1ce0124ae381a370c56b0c7e1b849f195dcad27378c92b8de8acff1394072855b017e24f4272922309b603ac0fb9739118a228ca2e85b32d725a4c01e88a3098e194c0728d1101d61cecbac839501ca344436e967f15995a4e0fb9692ad7303ac38796b8aeb3425c70e573989ca24f4911800b0ad654740fb80e51a2203acb49863f0dc20c346f046e18ad612dcab286e12dc95ae601e8859114657742638de9177e2f04b9756938ad612dcb508ddcabd3197c33585bb266550460fb80be927b1394911893d01ca3444a0895e924ae3cec1868f50a82313940059223127a039468880332d2657a43989410ad274fd400555e99eae54fe1868f40a9570b24b93493d927a002aa44c281210f1a64b93400b8016488c27280e51f6e33cc8434c8f89e65712005c4e501ca002c64792231e7e421e853953e8017488c27280e5210e429c0058ffea10f1394072855b017e139491180e51a220164a4481e103ee1cc42ad80e5017a00342608d1100b215ac25b908701ba036411b83d92a7e5b347c05489a4461394a55900aa4471394383c0e50b0f156c3a344e58e0e03ac2728daf1ca600bc02e8e7502fe161cba78ea109ee488c32994889b23049c6c852238b0e1394383974f1d4203ac6d784f7244639d29dfc3f52d25488e17380eb1b5e394c0bf802f00ba5c9c340922312111786883837689cb1c1c2c384db0dba03ac2728e2f05ce5ae2272c4e50b0e1c1c27b805d277e19bc85c88a889cb161c38380eb09ca5d9471144e58b0e0b9c38395e909e613947ad86752e4513962c387072bd21784279805d05ce15ac36e80eb22b220a445697390cea35d426d873b0d6a47e434083d5078613940d585d70bed5d1e279931eae7313cc1739722abd3161c17387072bd25cac7ad55e9a76a1782383c7070b0e03acaf497391b6157a638397750b0e57a4ba3973985ce136c36e96b98cde1cc4afe8559054a) (q (ReplayFast.packedGroup 6 0x60c44e90f50346249426783bf079a0e341c58add025605fc0d58b49275a074c5cb8c4d08022be45438afd016e0e542168c4315fe0dbcba64b49a1ea133c0bf80330aba2b5c61c80572a1e4d64af98cca95bb2b74ab38ad718cd2b7656e83c9079a06b4119956700660e3c1c6838b186a159c10993ab172e525441b8c810592228c20082a3098e443c5a44add8092012c6398b9715070c3464044cf976a2e5c5eb84cf2ace2eec01e8b9717ae07841c7838b00964d4415581f70ca62efc2638213022e1004a1a88a0924b068c87a84f309f61cc45cb931917ae133e1868bc88347133c27981a309e61cc45cb931911af353c403c30d1a19133e87a84cf18a22f742b38057043649d441c88232ace500c6414603a6d6230a267d0f507960f3402680ab0972201c8b14183899e33dc0c192a319c9060e26781832ace31b20c1c4cf113a046467b90f5178630f402b855d0ace060c064832d19fe1c7c3ef8602830700cc27d84b500ae20dc41c88a3104653e4263948328aa16dc0978183182d08e602482090471201e03b8757809a4ea2273c38f07164782267c89d0232133c672838f0716139c66880530cea0b9c15446bd805a159c414882d105641f441188c52a65133e2678cd109cf0c3c60144cf899e13ec1b38bc2899f027c601436785ca5c2a08cc89d0232139c0758bc3099e339427d80ad0b060f241c783cd07160e441b38c0301ca507467f800b19d612ec8b08029046e01240258c6d19a233dc286855d159202fc1ca81f519bd0d9e35e8add099e33940758bc309f61d5c675857d19ee12d41c5804f18da2324895912d0ca616cc1b390968eaf03ac5e184cf19ca13ec67b80330b06002c67f86c119c61a04b0388af116620ac451882724fa53e4263917f2c124b2c0e888c90b66194c164817919a24c4463646bd81d62f0c2678ce519ee02b42c1916322ca12ec2a08ceb001633fc67186812c0e4b1c45788b319a2228c41392ca89cf227407581191786133c67284fb0b060e44006805500e233ac0058cff067615fc2738c0319ee1b0438f87090d02581c45788b31056228c413927d03a223248d08c6c89cf046444e800d01ca473467b44cfa74603ac5e1838b0722300c01684cf001a01540388ceb09f2139c63685cd100e1af2273c4f90ac223248a3927d0e1e20a441688ad1046145c271938f22dd133e60184b901d62f0c05683bf071e0f341c8802900a206ac63688c924fa20a441688ad1046139c675856109f22494b03942524221c3c34085d70592145cb8384cf0be1139e07584b9015a0e3c1c8802900a215f428094b709da1d843b18757079a139a464c1d103b22e7c650480782b605e40e893008f5318e45ee84f91add18e627d90d884af0e341c58bbf17922f5c08dc39508022b1208cc89d0b060f241e688c9046e04640728c8b22c242a408d8217199602e465d411ba2c22e5407583bf079a06ac541817f171d04661e483cd046e18fc2b180eb015a160c1c78391199a04645d8811b172a2e6c25d8071005600a208dc1d50c02085c31f856301d60cec2bf926317c212dc08d82570e161fb431c88dd10b2223418195b284af1b045f4411b8e3e2fa208cc2170c7e160c0048119183e02e4618838d0e522d34200942d182904663ae83c922c2445c931833b06d21fdc4038c288013180410b863f0ac600b48f590c703aa002408d811924fa20a4417882b20f622ecb058865118a56ccb2686390f52095c9fa845d0fde13e449f88d70bb933360758bff177e333463381df15da13ec65b85c52abe3312666c0eb177e2ffc1e583c9077e0f3494b8ccd067615fc93180df1976003427c8589047223140e8930ca52f2ffc0568583071e0e4405c8cbb097601c4014804f22930c3c6534b9b8c7e2fbc8f58bb0972b03ac5f780b917c12e3e64d80b919112326464889c95d70cec2bf86c10e3e1c22464c0eb077e0f341c68391272218245cf81ab039e07440fb81f9042223242798aeb171e2eec64084fb1906484c18c8c72971f074431f8035016a20bc432825504ae05fc2418bd7172a18442fc4aeb81d62ec427d8c1b0b8a557c61448c98c7e158c5758aed176205fc12a886511924fd2576c03529812bae5dd8bfb229249f256cc38f072212ec94b4ad783ee2e7a56ac4bb071e0e440219296812b172404a4ac780ca4cea559c1f9173d0256021819f0d790236046809522c5227666b8ab3113a18fc5634acb8eea568a563c3c9077e12cc20b838d07162b5456587e315da1e843ba87c3126e248c1c58acb279e2baa44eccd715662e3c5638d29071a0e2c31f8ad515962b5c3d08775113a23b256bc7e315d92b1e694838d07162b4456387e315b21e843ba87c5126e248c9e78ad6971f2acc1c6838b171e2b442108ac6971f335c559863f071a0e2c56a841915952ace5c78cd70c7e2acc1068b9f195a2e6c0e98c790b924ae25cfc6092b292e6e66b83c9079a32b411b821716192e5e1068b918fd6565a559ccd70c7e2e3c2c183c9079a303c5c88559156632b411b81d5042e18045869131041631e25c7ccd70c7e2e3a5c8c10f0226047c89b8d2e971f34a41e483bf09660e341c58b8f172210845cb4b8f871a0e2c20d842d171d2e561c6838b173e4d045cd841917294d061c6838b083e10c45c74b9f871a0e2c5c88b97084a2e7a96bcbcf0e22) (ReplayFast.packedGroup 6 0x49f46144397899e06bc6a0808d244e2b420d7c1af158e4ea20d7c4cf011a06bc66282ff83da2e7a0d7cac7035e0e2c17f838d158a133c0468403185234e41cb4403899e06bc1c582ff07960f3408c80c3158e12e41c7839112a600a457c8076872f10046b241af8232133c6c184b70ace030c56384b9011a0f2c1e6810101f62fa403b8c2909f200b48b180af29e63314ba682c9035e4c8217fc11901862b1c25c83cb071e0f341c882ff005201dc26790a706ce252a17fc119099e360c03184b7069a030c046823f071a02ac05789571852331420084031aca12944ad83dd09120bec1cb82ff288e00d408b8c98899f15545638cd088a70e341c5845282332b1c621811918ba133c6af8bb4899f01e42678bf5199a24925a6c555199504665638cdf0231133e2678b908347068c69a425784ae2eea556cd2918f2046c6564119823202341e583c9077e0f341c58be91a822d3468d82f7059e0c5461480e30aae4a3455690b3040242241ca8d64969b2b1c1c7838b1699310e563838f0716310c66f8ce31a360b9c1514d51905220b4456882309c201fc28b8cf78bae05e42fb4ce3958e337c144808d01de429c4a54cdf8aaa3346336923e98872b1c62e8cd1099e310a668c08d216e0c3c5fa4ccd8aaa0f2c1e68077199719b49784c81811a30561c6838b182931b6252845098cf527c3148588987b15546a84c17871a0e2c3f5820508b12b1eae88ac682370e341c5811a982b12942294be183b25c848b84b9186160c3c6824b79844e071a57ac3cd0bc92b1e029804d129753cc6144119815a2b1a046c94b011a0464568c30b18512ade1908ab695771fdc4004097812e023c0144ab9a0ca1ad255bc31f18c12ac627d93f48e3b1c74a49494b811a04644a5830b061230524a5c08d02320e2c55b830718122ac460d894b09f62abc5d8494b811a2ac460d84b502322e442ac820b0fd62feca388c310aca1c44a8186bf118a230c42088a30bf6252ca2e4ab786160462558c053099d2abe33791f6880f1cb4405408d955e2bd40468cd1157233da046c407172e101c08c834d07960f249d18aaf15ea2ac41a083bf09662adc046831f06123132046cadd01562ae46898d0909ea121c4f18b79011a2aea55cc041071e0e2c33782aa956f0c246a74407955e2bd468d8041071e0e2c2034ab180820194070925c955f2abc08c8ab7060e2e5c68d4aaf82322adc55783071a112abe08c8ab715722f841df83cb069a0bdc1c6838b1562121c66882cf155a10645574ab182322adc55c8be1069a0f241df84b307960bdc1c68ad1156210041678ad7194d2f865e48b9b86262f5a55cc119156e2ae457a83090872342257ac30702312ae608c834d0b06044455c8ab7009202dc5c88b9b15ea337c1898cd097370c1c5e44b958fc2116257ac119156e2bd41678b970612342257ac119156e0f341df81ab07960d3417b830718e605fc57a8ad703a6329a55cc119069a4e8c5ca4ab7a74604641a68583071e0e2c0258ab702220aac3378b9a956f04641a683c9077e2f1c25993a3071a2adc6728d4f090e2b4456b8401196d2ade8558119069a160c1e583c9023e0d048558bc702320d342c1811f07920efc2598ab7063e317255bc38d07162adc55c8abb083235925cdc119069a2e562c1811f1aed2d3633a82aa913b13e4a01423997de0b3c69141a397c20b3c6894183809a133a08cc89d0232060c0d1823895bb02ac56e4925815612e402691628473317411c892504260754ac48b9509e62be45a6915928422eec8ad8bdc972b159c11c8925042607549fa8b8f918a509c4614b4d924a08e40ea94d8960f13d404f4af986ce53ca35ec0b10ace160c03c802d09f2042c12086bd0b12090c93e4925998a1fa61e483cd047608b61c68391045908e649287e915ae156c11c8c6715f2207c5838bbf01ee2d2602080bc960f2b5c02b817f2806520c27995c5196d2be656b856720fa086c055925524ea32ec56e8bbe924b1fa41e483cd071a0e444928bfe95bb010456c47e987920f340d6823304260f2c1df838d185208e484487e917d203dc55084011a2235923f4d3ad233213cc27d85b310fa35da2ffc04b0bfd068e0c18119113a0f241e6838d0716068c3f481ad04662be45fa821316922b740d6838d182a10040eb8b07012a083a5a4caf917ea084c1e483cd079606b41198583071a042c5508401182a0bec54f834b15ff1b0438f8d9495f32be457f800917692bfe0ea8367188600dc05a882f10ba0254aee8c3495f32be41b382130ace075457f882920fa41ec90b4affa2b202d401b831118e6342457ec20b17212be60ea82132b120f241e681ad0466160c1c6838b02162a842008bd715bb129c2294a8784362fd2540c23b038d1fa644e81190306068c1e483cd071a0e443f489258c1208ec0e747e9924a04ac2c183cb07920efc1e682ef18724564414907d0fd22a1c66586c10e3e36541078add07920f2c1e683bf05de077c095810b03562a045df4adda26e32dc27a93a119752a1e971830f177e0d9c653492587960f241df83cd071a24949c882ef150e32dc2e992ed22912a1e543838d272230e41e483cb079a0efc1778583012a042c5df93170d7a5082543c38d272213cc8ad8cb709f602545df492597f6319c5cf81f906223202267c38f071619ec15541a38232)))) (q (q (ReplayFast.packedGroup 6 0x56fa194c08d1ae50aa6194960684bb014c17384e6835f05e428b85f882bb01c42be84ec823707fc0cd815c8233046c0d78119011a09741548c1a816f19bc05b42a9855234bc18383091a1a353c1009350855323ccada820111ad097608d81af0232023418583111a5e30546a7411b835e046c640825d0716071c188830f1a110316062809e84bb02341c6838b055231b411c825d2df23022154c23904ba302404682052df109769f7808c84730e2c0e3c2e70cde0a9208dc1af038e046c387823904ba1c44154866f016e10cc61840b7871e0e2c05b44338d824bd2154c30b04bb06bc0e3811b04720e3c1c5866f04ba303c05bd0ab26a202dc155425d84ae023212dc50d0741095e1888c171a5108e612d83bf07960bdc387808d0472066c12b825d0e2210cc046819b04ae13ec5c88c3104da307c2b0870084db1434b6b425d811a066c12b825c8473096c27d83bf07960bdc387808d071a0e2c136850d05521c4435a868f0472326c6918b5b072a2e446b688fd18610aa6286870f006613ec04683cb07921adc35a86530d1e131c6a488a10aca41f45c88c0f068649a462380e3280909b612d803309f60efc1e582f70e1e02343b082a90d3209b46a48d051a6a1abc32984c7114241f445697451722311c6078d5b01c6188c556426d8ec20f2c34c803309f61c3c3888d231b12424c13686ae867f1facb5b42a98d821c3c652425b811a2f3c5e492d70fbe45a42548b9a84af0e2c1c88049067d046e0d7811b0552095c12d843397223022154c66f071e0e2c154804f05550aa604681fd011a0efcb46425b9722119212bc08d07160e4402493f883470e3c1c5804f055104de2ae80e32165046e0e381af0346096c31c811b08661c746188c1f17ea4f44a81411b838e06bc0d1825b023604dc2ed866f04ad176e31c84b518622ec46078c1f0aca540c19086bf118a232c461888d11c222b437a862d2c2d095e4a9894a826f254c5c88ac482370f2c0d183c90686071c0d7825b0c72254c046875d0716038c6ad90ab0fee158c2c588c51186231c45188ad1046131431182570236176cb0396090c6204dc5674631950631ca311c20129f9096e04683cb04b6188c071943c8c4712d438e84fb179e2fbc5da8ab70aca1afc318858d0c46223441b8903251e032a311c6bf11c620f447086230de9238e31280ca8c631afc46288cb11862234470907d0dea18c4065471d92a612d404688e3179e2fbca5485650e39238e4718c61158e3522471c4b5011a1594a81871d918a230c45184c50b661afc983884084b7096c2198c311762303c5fa845189f652a49eb92888867254c219845106163522228c4fb0716540c46288c7172220ac45188230cde02d426282a5059254a40428135186910ce1858bce84b7254c04683cb079201c42be8343287a096c9318263086613ec5e7830b176110ce04682270e3a554c1c6838b016a1144219471d811a089c25a8c310ac62ffc47195028347071c4a981af0e3a068a563c56712af015ca3b4953806600f45dd41a3838e06bc4a9808d071a0e2c4ab8ac5034623f61008b948347071c0d7895312ae2b141df83cb05ee18e41c588fd1a2632240d18d570e360e545ae48fd835e1b740e3808d07161584a8e88c320fa176c5e78bbb17922f5c38d9061072a2b340718bb48bb71584a8e88c5114613142638777118e208c46188ad096a023411f805d2a4e581ca12960907d6245c15985db11fa23a4429828d21a2061a562cbb1181e307caeb8c0892af071c0d7895312ad256e2db88e892af0e2c33794ff054a2ec4a488c1e92a700e45c8871d0cde252e1c582a505920c2c5e795271a691c762bd86c107960f2438e48d5815a0e3c1c884bb2ac5133e2ac865325e512260d285f6880717942fb43978a72537a0e3c1af038e0e5c2018c0908cb0c1c607440397220e5e1c58aae87030694943425d9a0a0c3c60741c7a44e023208dcd571a26322408d8cba835f02340e38be9035e489c61441af838e2fa40469237016206ba0fdc0eb023d071e0e38c29023235dc0d7808d09f6027c07781fb03a25084414907b07020e5c108825d0c0245c48618c92872f071c61481191aee06bc04684fb013e03bc0fd81d1284220b4411912b0ca61d841e5926d22c21a646c194ab24210e0604683912d2e33120fdc1c7185204646bb84fb011a0e341c8809f03f62de466241fb838e30a4046838d04ea35940ee88d4838f02341cb8d4101f617fc68d81c718ba356c66281fb04ea359408d90a9192509d61c6838b18d907ee1e583c9077e0f340fd82012112046c6b241c7811a0e5c6a080fb023235dc2b38057038e2284455907d104e031ca41821102f209d20e3c0570ace0e5c6a0808d01f617fc68d81191aee00cc27d8bad29f2131c2018381018e08440e3821f1989071e1c6839103d2071a1c0c057006613ec25a808d047e0e041c6838b1072208ca41945505620fac14a828d158a20442328161025e4382201c1191aee13ec01984c700ae159c1cb8d410bfe346c064883910460a4ca2a4397823235dc01984fb0b060e3c1c5834d023e31742b38057063e032441b88391146208c26394550ca60b2416792011a3506be5688d408233046426781af1a820c7c2b380c3158e0f2c1e68553072e2fa402b80c9106e4ea42e2882b00ee49bc30b892503a2) (q (ReplayFast.packedGroup 6 0x36c7e785831ace027c6b48d651f2a4fd446288a329f216cc32a918c87431afcb0840db8b06065c70e8d6709f607a474d809f01de35a46b292431f32036c3008f57159e34e41089161207107be02b832d290107a61d08f071f2e15942c181971c3a359c0f78fcf01f607a47cc84fb0066087c6a6820302f24f7a1d0cf97032e387401984fb03de3f3c2c18d670aca1b741a6906b103e228446194f9098e162c2d986530e1e12c41d08ce10ab6016a835cf970d7e07a47cc84b52c213e5e2c181971c3a359c0f78fcf1ad235948208f9710aa3c1a7cbc1971c3a13ec2c18d67208200cc83584c70e4a3e5a835c1971c3a015c27d81ef1f9e160c6b3904121423fe40f48f99006612d43928f9729f216cc8ee926b1072208c9ae945502f20a34835880ea3bb20dc9354f97832e38742c18d6703de3f3c07d84fb00662284455907d104e12c47cb50b1906e22bcbad506b822a045c7ab804920d507be0f48f990b06065c70e8d6709f600cc31f81ef1e0e44b4858904106765764a02805520721584a0b88c51186231c45188ad1046131caae9606a163065c70e81e91f3218fc27d84b50aca1afcb8b858883df084c90041e983d23f3c31f81f7032e38740f48fcf0b06359c27d81ef01ca3c1c8fb949c83df065c70e81e91f9e13ec9fa81971c3a07a47e785831ace13ec0198d691aca231446388a3104653e42d991f71e0e07bc7ab94032162017481c41ef809204848ee81ef2bb6055429683f52ae547de461907d032e4c9470e41e9832e38746ad8f0700ae159c0f485831ace03ec27d80332462228cb22491980724dc20cbc919032e424e8cc8e9a832f160c0fd8f071232405c0cb88c320fa159c9138fcf0436497a48cc197118a216448c858303f6027c74d80f7244e3f3c854951b1eae57747cc4ac58a1e448a0cbc58303f63c1c48c93f51f9e065c7ab803d0ace162c9138e9b013e405c849871120724e8482049198b0607ec783856709ea40e49d090411232405c8fb8fcf04362b1441b935a958b13d481c8919202e0bccba98f5723ee3f3c415885922b2577474d8ac51f31246627a9039274241042c181fb1e0e159c38889191f9e086c8a593d72771246627a9039069a01ac27981a5064a510ca338e9a832f160c0fd92271232065c74d809f207200e4849c58303f6424c78341978b0607ec74d8919013e065c021806b0a2202941769466923307fc27984f5207201aca6a811b12325814ac952018ace015c9ed94aca3ef13ec91b8e1ca16342c45628e1ca163160c0bf90b11e0e47862b3821b1a9942c62be912d27014286025917aa127405c2b390932142505a849d0930c7e3f3a849c52309ea0694a2d85f90bae16cc966949e9acf405c02c811f1e0e359c6b190389acf405c02c811f1e0e13ec0198d67295241042b3858b0e1e015cab488371072228c41184c70102194c16496d09acf015c2b390b11185358e02b84fb0066358cb038d67118a230c46388a320fa208c26384c5290249648498777064623a26b3c03309f6358cb0386810ace5094a0b891d0c521c3c93a9495106e0b2499886ae9ac7015c45988b1104e20fc463808129020d5c48e4d3980b200cc27c85691ad2359c6b18d652f06505c48e91171f324784783809f202e47dc3148d39256d47de01984f906ba52528f0d243023d445e27c85690c025aec56788290c525c62343c05909f215a402e8fcf0c7e445c8198033295a047c6b6800b02fe1a1c7ab8e9b225a42a288bc05900ba2d4488b8f56a38303fcb9a51a1abba18fc0e9817f238140c60359030a3330c2c80b518582f20c928b4c06b2105459628d9184a2af42b4916514f80620b3c04051498cbe488a8a3c735120544b6072811ea22f00bc0bf8d6ca21f162c9e2935ca1c3145c35a50d989625722868d41d00da0cec39280dd2e7542ce28696e0a11300cc41188a5259251527cbc56700ae0324abc94549adb158427c93f09aaf149c1a04d399166209c41f8315285134263478d0924ed348e2bb91189a130d9435a4ce3807245b266fc54d2bcd3376284913499a315cc9dc4ccd81ce4b7a665c5132b8933162bc94e8997703e4a8d4ca58aea14248e34c9389ea53da644c04725f1320608185212d8531b6008929e98c30e2c1f99156988711f4a434c1f8036004c0514c1788fa506a60ac03925a2132a5ffc559179318240f69398963b08447cb464d897602ac0fb86090cfa15249c38b1d0c9a13b25d6c08115824d725cfc8391162208c41b88a309ee4adca7b922526b92e6e99b8836972b128413b4b798c1207cc30b4b5d81da59a257cc60d229d2b3e01a9171225e5aea566c1df21ce4562563c0e12a352b1607b951a956f430c0ff811b13ee5352556c777118622ec46288590c025934aee960b042e4c12541c02f21a1254e0e8817f0e19252e2e2969492071f7cb15861a91fb047c08648e381de002a46bc837115e2314ba2945e910b41e40da483d8e2215942c6471d8426495216ac399110a0b52380c701062e0c547f94701a0220c647f4416b82d205ac06c46398d861942318d0a308fa0362174c35b0915049602282a707e60ba491581248c5b15643ef94708bb715f4b134241805a159cac4824119ba52722cdc0fb1a2105c62d78171025106ee0fb86090ab645ec07d861b0376544a273c55b01ce15e42cd446580ae) (ReplayFast.packedGroup 6 0x4d40968f8725aa19f41458b9f1dea047c98592509927467c64952179056228c7838c931f0e16cca07855901b52b0602c856109ee516438780331a5a34a45608821103e228c4568c93098e50942d986530bae502c06d85590fca5d22560c05d09ee00cc040807f03fe04ac02c856128b21c3c11f8d2d1a5634a46938d69023617243c09217098e228483e88ad1582509477a85d7023e15649859748a42f017427b803301020b2403f81790ca60a4c8ff520d89ee00cc02e88c5118e5e0c45188231e8a131c04092cb03fe066c2e48653059247fe9888fe69abb382c7de91ff1e8a016401984f70b9235747448851105602d4a5c93171f0e3bd430494df023d35768ff8f4500b200cc2b084f7096e34ac69393691f0e18fc64f93f5118a2ab46ae51ffaeaa01628fbc6c10ab607dc304871f22be4bbc36b51dd8082038405e509f843633420b5c57f00ca483405080a30c6205aca904c678ace2284452907d115a231c633925497b7197432c82890e860eb420b87c2856f0adc014464b8c9600a25ebc20b2ec52ee63968bb891171cb48b845258a9e14922ccc0ad0afe427a0d9c0ad17b62f5c07280db0aba47340068015009a576470b8e1f096a1afc2cc805923ba06cc2fd888b23d6002c70c857d22c25014a5b86310a920ccca0d82f10e621adc33585df268547ae9f780da9117036c9f780e50b32036c2ae834d00b601648ee91cd009a385c00695d90092373c6f8857d1c3e1afc25a93812aca3782383c0e5214d06ce02c81b31c32036c07291cd001a576470f93ef001506ce42088a1111a237407280710afa5014aec831b1c3e429c70b87071bfe036c2ae81b309e613b434095570b0a222a0d9c03f17b62f5c26284c70b66194c39881b2a3bb15942b08e1f2a7a38628eac20323a71f7c30c51a1a5ea233c30d51998a664f928bbc76f2b0a4f3a8b8d17126861f6433586d2a2e31b5436b866b0cbe4c0a7fdc03100f9166607f85790b312d1e10d8ed2850f192c1434b4381b610047bb4b418e961d6433f4941865a2d1c5a086e516851c5e37487ef0e2e243c4a04477a17611dc7fd513d840e4302896d0bb081e048430683a8a1d30f3c1e082f682f720ac0bd88c5065d3a6e0708e9a927f075449f50e78e4631926b6c63f007247aa49fd221105252e246ccc011051217610b81d521ce52e23d1c0630c051bb699e907924d518ee02e8d6c880b01fcb678820830315643049697281e009409385c70809017e1098567022e074c31f95dd24425594b72944910ba21843d1846d0dda20ec12a941926c2060402f893e8bfb1a3431c45dd8ace00f405a817b15d90cc639791d282f74af44144061a2b220bc43281df0c7e05ec41588c52296158c41488bb20fa4d8410d8061159a032c0c083310dc61ba444788410c7623642fe85dca193029c0518069273d43062ae93c8a1430a54b41509385620d3c8644c178eb21d6c2f283d50d311f1e1f9959289270ae460b448f8f8e1d043e543b789260edc247506b8af21652820c76f21d24f3a81cc3c307aa40ceae181aaa02f018c9b0907d118613cc9fa46038c064fd2664c4b700ba13e46644ff9a1564d4410181109f9f4f5c8a545578aae0384a584f99842e46827cbc31123313d5e2ac93989597109456541bb8b3606ea783c0352d753a6e46a93d4817308fc05c42dd85ba430270ec5c923fd215e01788568bb758942ed493391aa24ca6c8c0e7225909d610082749833048460c48c983be2322229c4a708a519f63028d90874b0bac1d2460b8c1619f26c7c5212d7935a60ff94d49acf0034b2f4d6587da56726a8c16923a933c60468cf09a7304646c74b9f8ada48ca1d4c0af2719020e017808283d35a041d441978aaa45da06dc0db00b2331406d80590a3a036c02c854d032e424c0cb8e9b1e0e036c02c81e91a7240e45cf96eb1f9d2e7e70e802d00ae036c02c823f26c220dc4158b9f2066570c7ca80b49a73036cb9f805883d3036c02c81052b75065e78380db00b2065c81c81e91c3a03e4a5881d1197642a47cc85971eae045c2bb913d065a41020f4c0630ada4e8c819803309ee07a47e7821b26c2353441c817902fe22c47ab949f19c3175ca3041e981b6016407e96c2832f036c652805881b7036c819819703d2387402393a883d307a47e7819701b640cc2808ce11e0e18fca5b85df0afa02b46b48d65249217149d495c51eae52640088e9b02fe00245668f99042218240e794150f724902670c19701b640cc28081e91f9e4924ae28f571d3652fc558c21b2b111a1e8d8828f8fe21c120f4c0db2066154c0cb81e91d362ac483d86871e0e0a3c28085c51eae484ca078ff91f3218048b8821122c203bc18a9016956307a474d882901b640cc2a98197051e17149d48f57281e00acb5d8f988d0f07a474d80db2066154c0cb907b051e17147ab940f267a3e620f4c19701b61d5c819419781b640cc0cb93a31d35065e81c80db2066065c7e786871c3a13e49da81e88d0f036c89b9032832f065c81c86871c3a48dc8cc46878ac2036c81984f9005a017432acd5124f9065e06d9033032e3e640ec81e98aa6333c7ab419783a2493206dc583032e387427d8d6703d23a6c04f80db0caa1a1c81c465581b607a474d8ab1118a20aca10865525052ac606d8fcf032e2ac470e4655832e387427d81e91d36))) (q (q (ReplayFast.packedGroup 6 0x465c7a290111926047a049c06b00ce023c04985f70bca169c2fc406180b6489c7de405b80c2404c02d901102ae016427a813b0f463bd209dc0f100b64044030901302ae04b43718e892a363e1c02090a91e8a01642b0813b096e34b4694816b2d424062371c0612026016c808815700b213d4096813b01e21b8c77a80652d4a448c0ef8f448dc7016c808803902ae0164030901309ea04b49b88f87099a3d140ef85dc82af055c70582418dc6036a0abc05b02ad04ee02d901109e604ec28f82411c1504ee02d901100c2404c291812c80b701842a991370276144c02d413ba26e382c2e2855300c2404c07895c522b652647448f452c0601642ce85970a72185436780da80c303c4aff805900c240442e291372492140443e8e0b1e8a3a2431f817f159a084410d91611de9018609d8e0b0a1e018209dc0f12bfe016427d813b1d1224cc77a8833023d24ce07895ff00b213ec09d8e8921523d140bf803323c1018607895ff00b201ac8918f450c7e018474480412a3624cc0508f871dea05e40e982132442480a030c0f12bfe016425a84db1a5a34ac6948d2722b220a483d95dd27423e1c80c86090c16018406d8ef51fce171ca6f46e381e20a2a0c0c6bf1fed03c60788e890dc6404402691d50dc640440788e892b8a136c0788e890302156c02d818100b203c474480f501c23ef480b8ef4929713d43d146e381e23a2437180e11dea06045f680588dc7060402c856301e23a24705812d09f600cc809894b1f7a038c77a86e3255e3e1c10f969b1a991b8e4a58fbd1c1603c474480e31dea015c0c0812d2026016427d8563096a34b469485b329f22284452907d118e520406394ad0b160c6c387862510821b8cb7490189297060409690131c1601640788e89047e04446c888338afa12ec01984fb096a156c0558d2d1a5634a469393f5193e231445194f90b6620cc7c3860903ee182cb49861c830303c474480fd01f23ef47058ccb02af4044560824081e303c489b815681e302c4705818101e240444a58ef5021257547c3851322b61bb47a2494b998a060670580b11a5a34a402c8113021a252c0569011025a23f42b184fb20262b1c2be8f4503023e1c0ec8f0710f644ac41585b30ca62314847909681e3382c058854d01e204248ffc579223103c607882f882af40440ab810301da3ef477a8039194a404c9b880631f0e13347a28aeda6da45620abd01100b22bb480984f502ae3d1464980da95db404402c8aed1e8a13348ff93a11f0e3ef46b6901895db404402c8563016234b4694850f23fe3ef4087863f22b2047ca5b88290bae177c45d964d1fce3e1c2e39394929701647e691371e8a01647058113021a3a2401a8d2d1a522bb4aea85c51f0e445c809850102ba526434d894b01b52bb67448aed09f2404c2e295cd01b52bb62b18aed03b257547c3512d8a6244b2563c7df1ad1055e7e690110b0602c45639013242e3ef40ab810ea42f3f3480891ff81d23bd45f6cbed01b52b1e7e69011158e03a477a8bed1f2d3f3689b80511f9a47569d490129f9b160c8ad855309b6016a563d01109ea160c058810f2022047c2ac8fbd022644dc80893f5118a20ac42c8ac71d1252e48ac8f87099a3d12563c04101c22b1c05d90a91f0e07449cd8f4497db2fb4291901309ea018c3018fbd244e3f347448c931e892fb6061858309b64754705806b2742431c8ff8f4517da559c08751d580ae13ec3018fbd29c63d148ea85b329f2228483e926b241b2ffc7c351d589f6015c3018fbd0ab2503c7c386ed23aa3a228ffcfbd2032156425a8d2b1a4e0184744804100be4ecc7c3405f896a017a863c50d244e3f347448f4517fe3e1c300821f159d3f9e25d80ad023e15f4b7a8a849abb13e45764c939926357c8084c93992607440ec92531f0d324e27a8563243621ec895870f12790be674482f9192635747c342f99d120be427984f7202615d48658f9685f300cca1081d11dea0be440f88a126ba515426284c702f20b242d981350ca60a4c8ff8f4485f315c401984b500ae41f4935846501923e1c1089431022a0be44064d5dabca3bd2649c54d105a2294a0785b329ee2b0627b8ca520252ab62a891189067158c31f8aad27e90eae10d96a285171cbc8f7424182763a242a880330482404c28e913520320a2c6668ef4851715a4992821b10723534458817902fe585c6708f44848304ec744803304823bd42b8821b1a9a05e40bf8f450b92141c2fc424181ce57fa09dc3ab202604ec1d5901300b2055c77a8057048247d410882130515055e02c84bb023e15f42ac96a503aa077c7c381571e890eae9da8f4500f204b4019854d0a3a172489a8b7920323e1c90e94b8827704ec7a28507006615342e48b791f0e52e4863882d000a208c1d5413b8066077c0bf9159225620b43298823108e021409d82c907260a541528fe685173d148c18f86825b357402c8e0b05162474387812d1d12080c02c84f7006634b4694883318ce3bd408f930b269920ce38784c5098e16cc329909701b50a2e7058d5d025a3a242ad80590ac213dc019805d09b6231446188c7114622b441184c5284a01fc2d985d702f2016c2f8412d80b2483402c856109ee00cc02e8d2d1a5634a469394590e1e2b047a29217104222bc03f8081284a05e42eb8c93115620cc05a8f0703a2) (ReplayFast.packedGroup 6 0x2ddcad78b888f8f2d3c59e8b390f4f0d3c54a436b8ab604ec06a847301e2245404895ad277e186430b90a90c0a09ac3ff82b70bca067c93181110aa25cca1b1c0591c2e13e481742c181aa11cc0ab82c10a62072c0e79153029217743c2954f05da4b0a160d5ad0582205417c434ba9b602f217cc6090c290b060ab80d508e6591a0a6ca97151618ac54e41478aba1b4209dc1d101aa11cc0ab95ad0276051cadc814d0c321f7c120c24101b5098604c86b282d71cb4400414daace051e0e893be8277127406a412d959e04b45558627154904b6314862b15c903561fa809101a903c604883f508e2035625982f92d55033e1a093890685024606a8b35028e14bc29a83f5012204ec067812d2a9e05340b580f12e4d04b606780d5166a051c048852f0a6a0a04258812c819f259c2f5815719262cd40a380cf05361f1c587412d87ea04b4014954f008a06aa0b7c64f0a1a1a62067c0d5166a0244296816f2146037c13580ce82df0354297853507ea2cd40a3809102760dac1b1887d0d5d02464b385eb19262cd43e3809100de245415b8261019f11cc11b409181aa14cc296809108e20dac16087a728ae0d2a048cc93128e0244144816f0f8e0d34ad68a8c8123259c2f5815719262cd40a380cf0536024413595ad069a1f1c0b7894705120fd40d5850d00ee0abc4cc82b70ff626343b6940716362c643148b00819f1f1c64989670bd601bc0678b0e928f05bc1fa838b286e0ebc3a490ad058a5c9a3d3c47105825aaa0b7cc932b5a0b9c4fb8618828f0fd40a3816e853709843d340d58e7603544fb880107ea0ebc3a4838b215a126c3a5943720b65c9c34887f681ab0a2464987c7069a56b44d180d505ce266a06ac9471536066c0ab814719261e9c05680d507ea0e2c096813b05360a04856873b27ed251e06a8a9b12ce17ac4d18289028e324c3e3834d2b5a0b9c4cd8947131204b41408b0e928f0da41b5887d0d5e251c10a40d585ce2a6c0cd89670bd6051c64987c702ae26941608915056e03543d349a5ab5a1f1c649828902ae2a6c0cf819b12ce17ac0a38bed134a2c5c06787a6962f1474085806f161f245415b49a5869a2a324cdc98b133626943b6887d280e0acc4d049a5931e262c371899a93472a6c64987c712ce17ac5998b2f133224543138b3693331f1c0ab8c9312ce26944d185eb165e2ccc0cd8147050204b403787a70c522c3a4c6cb29162e071459549899332268c4c486e31319324e59a896704ce05242ee820f2a9e156c04d87468bbb0fd42ee4beda69e553c0a680c0966b055c9c88a9b92ce0fd42588a9a8f8f1cec3e34b3185020a9a3e3c3f50f8e2cc4a1b878507622cd433781572722559c258928318592f86297853f0c2d2cd61c583f50f8e2cc4a1b86630f0a48241d8814712ce0744ad685eb0c3216c4aac4241a50609023e3c1d12b5a0b9c3e3861896634fdc1fa81d12b5a0e2c30c87812b2632c414090ac958356b430c4a9b8a4606aa4b3cac12b5a14d44b385450c2d2a561589406951b2a3454a8a8f15361b8e15886e2965b002c6fa4b139cf2002c7394b0d8f261aca585c6990d652b0639d8ac095df14ccb964ae3a3b20162560cac10f0a1d241c586b70936416a560c3f50762066c1fa83af15820b9c35a887d06f12b3e5778ae30c662a9a560c3f5075e0b9cad6915315824dd41d883692ace042cad6915323324914ba583f50762051c1d7838b0d6e1ad433192090c2e14bc09d816b00e2245438591f895830fd40cf83b094e71e444004933ab4e43cc63847a788e61e9a48ac79108ea5aaa43ec4710f260b0cb55483394e629d410a47a7950208ca2eec267029206aa17cc74903360ec2120ce6703ae39da0b7c3b10e9e04a20b5c2bf02d5055e1fa846f02ae05bc1d7416b858a04b20abc46f122a0fd417c8241081e43340ab801d02d5071663887690bb9055e48a83f508de103c17c82410e960ec447381c502ae56b4096852f0c391b8e3b694068bbb43cc3cb42f982de454a120c24108de0be494090ba85f314e429f912c857711bc20742b7856e0aec596863316690aee315862916610ade5868b0b0c4e2c4a120c3f508de0ec40b7c74b081d05ae237815704c208ec0b784b300de03ac014804f0355055e14090bc82770854a1b412d829a5782078c2bb056d024e1fd94db01325552030c7a722820c84a0c405b81e2016c7de80932022487c049901100c2382c02d8fbd1d1200b409d8f4502ae01642b195d51f0e1bb430081d91dea04b480991171ab9055e09d8f45012640442a98e8900c2382c02d8fbd2baa144caa68f870dda3bd209dc0932022456c09d851500b104ee0498fcd202104b60308e0b00b63ef407891610422089c5f08f868127024c744805b1f7a03c4959409380c2016c7de80f1012604b4809813b1dea047c8b08ac70422089c0b58f448277036c02d8fbd241a0184705805b1f7a1bb45638f44812702c40308e0b00b63ef417c80f125bd0186030805b1f7a03c40d2918680c30bb4291809300b63ef40788061008e4452030c0f10126016c7de91971e8a0184744813b2026055c77a91610422089c0b5cf870c022b3a0abc05b1f7a431c06d413ba02203c4049805b1f7a465ca8c8f4500c23a24120805909ea04ec77a85dd18ce2b2409c94f682770184744824100b203c4049805b1f7a)) (q (ReplayFast.packedGroup 6 0xf243fb83cb0ec21a641c78ceb034636221b3c09f09ee0c3c6894275871e464204ac119012a02dc1c783c9079a2f945f4854f0a3a09d45da96c9178608ec10d9191071e1d843ae83cb079215d42bb909b0d322fbc3fb894085df02dc1c796c884af17fc05b4095816e0d9c04a82ef0232095c6114095812a1b7405b80770ec21d441e5836721ea2b7433f8699071e0bccbaf4095812a48dc05b4095812a02341778d97274235fa177c2ef016d025605b809519fe33c408283910a9a42021c8c51f19e1025605b808d012a0bbc61190f51a710bbe1c7861e812b02dc075808d071e025430f8c56812b018c9b088371056025404680b7071e456430f8c8c80ef44dc03b425d84362a2a03bc077016e0e3c081807704ba0efc1e6903284bb01dc28a838f0ec60f348c885c529ae17c203bc0b70232097468a830f00ed095e1878d14845b07541098a8a8207041c0814077823201dc6118513023201dc611854b071e0f2c1e483bf079a09d45fa915b17f6095c08281071762300c11d9325150e08b441b82ef10b218048e8427581e6425212bc11900ee308c1c7859c8207144c2ce40778e0e1d5c49283cb079a01dc07b90a681db4ea4006821c816f09d42338d05071e1d843ae83cb07920f3405b8bcf008a040c66b853d15b203b42bc85770476311c6a487f706921a640d1c21b128103b6076854d071e577a076c0b7179e119c68280450206335c29e8ad91a6a135469783c9079a0e341c880f901da303c623803926e2018c6569361150220dc0e89218820702dc5e78103071e47ba05bc1a319ae119c6828d41016e095c60741a388ce34146a080b7181e1354697838d0a6a31e49c88cad03aa52e441688230b3e34d427b921122560b240d1459f871e319229ac4671a0a350405b8c0f09aa34bc1c795f518ca34d226ac46723e23412233c2891a822e441868c0f172e016a1c7c73b071e350439d838f0e5e09d21c7c30708ce04641c7872f1a29119e1c783071a350e3e1c780b702321cbc1858c22871f0e3c0588ad0871f0e3c1c584d50d4e119c15544d5871e0e2c1518467809630a2225c0fd0c450fd64639502858f13eca9441a38ca6068a150c38b02350a76ad2848c85374f3c49088db159509d608c8d3a83970ca413a8d4e829f227c0068503253614cc36484d309aa169c920409b88d6058c444409180ae4d62047c54f2231022604480910892112c1fa8619029e026a044c1a50122112404780890a6a1514abf408f8a5e14fcabf408981120fd4048899b074e023c150829d132a125c2538449087a112c014829d053e1e141c5866f0cea198cb1185230536119cba582c702e2072c2cf81fb20923f5c31f88b48397049c3b2860d03950b1e163891501da08ea48ac5ab10fb3d7475181df1fad119e39c85ab05e90a6e43e86b50e72043c06886190b76591c094408987ea02444cd83a7011e0a8414f8995092e112421e844b07160064034808900ca48ac48a829b15021e5423382b6932b0b6c04841cb8476072a163c2c7025216ec30c42c7824e072c306974b0f0a0e2c9bf82c688cf18642f680a3219201a44cc899486d714bc30d421585420a743c2838b042a119c1b587bc9337023c1fa819f21bd0b1e1c596ab24560b1a3dec7bd233926664cc81d503b231ba4cccc6903be328a4cbc7310cfd26561778c0503a62ff24c6c4b90a5e1b5c33f498995de36524b3cd6507da44024a3d583091d22d659282fb163d21c6806830f1d5d1f1e2b384fb1a991e9eb4890288bbb11cc11d45ab822607ec08741b185ca06c227fc567221d13f608f901e88cf151ca9c436b8a8a14fc0144125824a1ada16dc041087107a618596a6824b41cc356408f8122112422583f50c32053c047809b895206aa047c0910892112c30c8879008a023c16d8b30811f024425480910892112c30c8879008a053c2dd85ed0136151429f86090c0e04a404781e881370244224844b0c320fd40a785ed0b7617142f4891510f2026c21e838b0c3614b429a852f0a6615343de836b039a072c00c8023258611cc11d84eb09fe0494a6d90a5023e35d46b88ce70c7e2b9a1b5c045012204a41b581e9961a07a21b5c52f0a6a023e022808f26890b06020906884cf15c4b86417182e204a42d585ee8363476c841413b87ae58a204dc0910896055a048c3f50122026c1e784b30276066c883413b87ea024404d83cf0966099c56040f188ce06c206ac995132e00a204dc09106d6441c160809b01e204ec06a847307a62454ad6838b22ce1ffc0a682b7033e044c2f5937486d70b0404d80f115810d2e7cb8e9082af1cb436940f184ce564204dc0d508e603c448a81572b5a0fd42ad836b04ce20548a981490bba1d3c3b387852a9e01e40229137051218541a588010a861b6405e809b0bde179426d8871128e259c4c487970f4e249c49088b511b613f431587c72b5e2d1227ecb8109fa2e0a4c4c98d0c562e844c48ba2931b2d4c5aa898989860bd24b3c9670db62cec3158b7292cf249c49088ef116a236c4b395af17b62d7c2618b6092cf2d9c5b584fd898613f24a3c9470f2e248446d89670f4e2dc45b28b690f4210a483a4967967e18ac5c5494796b218ac5d3487190e22e945b687a7170921c64388b8705f62e62438c797124e248443888db128e259c5b795a916c5259e1f69092928f) (ReplayFast.packedGroup 6 0x2f046f487eb06ea1cbc98586c30da1095e29c970480df077c0ec82e303ca074412b806f0532337c76542998532337c769455fa5ba4ac45ca42998fd65c1429c82990a86337c61d8c391d92541418a8ec680df095c03781df03b20b8c0f2812b03a25c0402c8fa91656330c660855f16352cae3f596b701de2cf4b16887922e5095e03781df03b20b8c0f2812b03a2095c02c8b2b06163e32595ccc31982030c2528b3d1f5215643f583752d6e58b43a683b310f22caa59eccc319823ea42afc5590fd64c24a4d861a84af077c0ec82e303ca07445a28257196a32cc185805b020e036c84e93090e6e4b821bad6372c7616ec3e84257861614740e881d9006a077c1718b4523e2095c59e8b530a9a015c061855f169e041c252917304e605e41088c43018e0dd441c82c92ac12d3e7c484f71f152cf62a68b530abe2d3c6578b3d1f1d2d4e2ba973f21963e3a5a7c107094a54d48b9455f8abe15b42cb81071f152d160ef81d905c607941878f7b168a3df42e296b70fd63e0a5a2c1d9061e07947bd8ca9194e02c40e88b4509e613dc7bf84ff2e7e07a25a2c1d9061e2cfc1858f78967f030c04f4b3d8fd654142a19704967748249e04b398f2a1e4c27446658cca526a59bc4a92edd01be0f2806f01b607640f2806f03a232cc65a8b35a6161cb49a64b33a31e18143038b3280df077c0ec82e300de1714a3d4b33a48253d2037c1d903a201bc27984fb09f232dc65c8f9d1f4213fe2ac87eb261658dc30d868d0a7218e400d84ec80df01bc0ef81d905c600d40e884ff0fd604645978f890ab2186c65c831529364c247be4b2f8fd61564b5b861b0b66150c6ca870f0ac6508a594c131118913fe03781d916523e3c01a81d91f423b4c55294f9026a13fc1a9947e9653160c08f8fa080df077c0ec82e3006a04ac0e887e3094a202c252962d16521c3c5978b33166a0cec93c926d01de0dd4a02806f05923184a938cbc966b027c7d04b339f423eb42b296dd2d6d2cbe59484fb1f412cae8a68270965312943f58b25ac5a522c3988d9529c21b14abd959e87eb1c3c1fa4b21894a03bc1bf41578fc2055a1cdc13907352c7e3f5898896373e3418a8f808a8b18142a2853922912c662a0852f0dad1f562a0852f0faa1b5a58bc3e320810a3e2a084bf097a14dc339869d051e1d923f3c7cd0fb246723eac7d50fce4672587c78107612c061678031113d188e071862295df0834bb14ae785620d5c6384ae5856a1bbc4804add8292553a56cc8e724b6201206bc45f263900660779697044e006406b44d18a961342568c8a5118e22ac41388a120fa422a567c1d313ed06c617281b1183e029c151878522a5028639282f3020248bc0504ac183e618248c18c1904752abe035851101492aae1968998954b015c2b3803309f65032174c3e505d103c63d080f0953b034487b4a9b9a3239da54ac21f24d6180481f4a8da76e49aa543c9a515030c2406d49f7aad649aa4d2c30b1cee0c1c5e38fb88247048c027820b074e170c0ad49a38a264b024cdc54326ae4e5a4ccc4fb00ae422441c948085c70b8c7b683071ed60c2c72c804b061210e47b749958c6208da4a0c033252a515234bc0750d2e13b2492d4a911d2581a48acd8f023d240e0849734899f228c26784c6919313d463348b58e5a4ce244fc05728aa20d481e48698a96348a171c2e31cb221a488242e385c6376c87a8f769113146c909486985c6376c6358f768ec303dc2c347458afe4342171c2e31eed1d062ad934e8a6b194c63384c685c71cc41718e590aba559c3a0820d1ede0c347b590ab05ce19bcafe81c725b2012c29a80e52db20ec459897728e830b8c72c87310156328c650906926a200547b5830d1ede1fac85c898903d657a2171cf770e620b8c93e81d10db3156448142e38db23dc41718f7509f620b4452802d098e194c7bb873119463284b0c46d9aba23dda171cf7705c621a46ed42e38db23dac1718f712ba60c3c72c46d98db214ec2a792c685c71b642ba8f7309ee15e476282e32382396236cd09d0e6e405436c85131ee11b6639b901509e603cc07f809f1cb10b8e061809f062a3db206ec3a7155d01b6851806d06f2037417140bb809602ea099c133030e43e49e746c98ed2561a306c3e9049e4c4c5c645ff88fa57da2f0c77508620e622dcc2510919167e3a087450b7115ae049828921d505de0bb946a888f111c8f34535838e0b9c2f095fc89ab03943a34467a6a2156c33d92ed24e6184436c445385e65502177c20d29f9064600881c8814302840348067184d028605080a305c2064212bc077012a072c672838d119207546419391196d072e03b80950716072c08d8c828397025403b81cb08aa353a0e5c09500ee072c60d82ff196e3c1c414907b03b2100430091ca8397025403b82ff196e0bbc05b838d0716072c12b820303b62c84686439189ee027a1b3c4f729d909d635f856b1181025608c80951a7202dc1c581c71a2a114cb7f4095816e0e3cb648094834713cc04f4095816e5cf428e8095016e0f2c1e483bf079a09d42ba823b0346360c62e8cfb09ee086c04f8aa301fe30a20d1c3c90aee15d428e83cb0716071c84d8367034647045fa41a38eba0f243fb83cb0ec21a641e6823b071e068c27b8391186233fc07f821b15450e461968b8116fe1b945be41a38eba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x740138015004a25444b2896f17621da44b685410a6e1b7438486a30f2e257c4938585121e1c4a5d8d2e905f62562572c5850e25261e25f84bb17610e761f1839c92ff29f43138a5e892725fc4c3897d0926260a4bdc3ef0f3125de1f783e714591dd63ba8769140d124e3b491fd0f3e18ac4ba8ae512ee124c313897a95cb1bbca0c49618d4e25841fb87fd12e61a841c78027002a0074012896b12de25a44b286db123e23d4572862b12a2189c4a6849312c5258616f852f002a1cb44b080bd169d2e9e1f484911132248c3cc87690ed629a25d1c2b921d20d222e0c4bd097617024b0c2890d4e1a844b8896b12de25a44ae876907d2190c3cc94b30cb5167e21d90ea85bf167c1a689710e760b7c4b787690f2e249c487896117461a7c4b582e712da150425f87150dba2e9c373895108fe1fdc3a5898c974725b425f84bb0d5a1a6455cc6dd0e2925862cf897112de1da43cb892111b6249c487873b12da0d3435486a312d21c5436e8ba72b5e4ba44ac45eb897e12ec1dd82b1056632dc4a8896b12e6418c36e94008b3f25c44a7873b12da25bc6b28769069a202c40084a7095a17ac4a28ab912be32dca03828917461a744b4829512aa0ebc3c3859f12c12e8e4b8873b100225bc3b4834d129e32dca038ba312a225b46b28927121e25ac373871497470a2439d894f0a8214bc25f84b90976419436b86af05222e8c33f4cb7897e12ec15882b312a241944b54ab992de253c1a684f321c62ae415889508bd725c439d880b096212b40138025002a00744b2894f12da25bc6b2892111a21da465b85eb12be16146b28927121e0d3438c45eb8bda17ac4b089630c5253144a6812b2e3532de00a801d219d32d60b485dc94af18a452b4cb38dce29c24f4c6e513d11c5e218841f13e50d861f2845d083e0d8235ec45d083e122a236c46d0e2d08e611f86bc832f08e40cb485189ee21423dec4750f792d5601994ca953b1b145aa477b840a55fa1cdc77b07352456075891486db0db454e446787c2448213ac4b704e9060e0c18466836703ac0d9442b8072131a19ec663264503c621580f082df0afc0b742dd867a0b724cec09513391a5e2bd8696973f00b45cf464d8a0e1932658c7251a1132b62b79688995314c4b1c4ca78c0a507a35ec0c30d79234e39688d2832f014c0cb4ca38ac2486a650c559228d324e017960e8c6b15bc31a4c8d80624692641c1d3238531e656b964298d3150cb174c6185fe490a5fdc11f02212ae625f84bb1571274e5fd89d3052e271a532ca651489311e10f82e28f7b150429f83d308de1ef24dac9bb098626d2532c4c314b1291e53284c3148d310e4ff8139148930c6618806f1d2a076c7304c319ea23c8c0ee8e4e98531e1433f4c27aa3e407a60fc2e728d12e2e92d8b8a983714bc00a80c0981f005400e80a304d602925fec52f002a2ff2601cea3061e40025fec0c104d202f237dc4bf09761bec8314bfb85220a4c5004befa4b6286a5f6c015003a4372460c8c1065a0c8477b4bdb823235ca5e7c7910f5646722f0c3dd0bc12efe51687fd14f926c680d830b1d3d1c063808e951d160c4c73f49a194f610d4516499d83960ca2122c245137209444d844dd934213744ce4bb5a0fa22b4ba24bb1857a1a625d3c96b0dca25ca5d2c35f06b628f435489d697471e144aa4ba193ea10945064b99a73a288a5cac41b085228ba122c247048a28925c8cb8b141210a44f94b8b884210ec50e4b898a5e005405e4b878e2254720bdc4f502f650821fed2b107f92e1613d82cf19912e0e0358d6a970357e44614b7f865a518a5bec5530b8a52ba592c5bb0c2916c62b480630436031c9b191ae89d7003400885df0b6214e427548c1a0420c7c788464b897e192a3e5c4b511811f061fd8b248b3f248446d88d1124e23bc387880b0f961f041f884170e86167c32d812b05120eb25bbc1cb012a01dc6724b7388e20da44d2c26b2335238e4d28fc481e703cc4714b71889243c21b0c36109152dbe0e08414888f070423c844696db117c2454b6b85660b5a5b4c34f2b352d9e1348263056d2d8e1f78b6296cb4d7c06f477990a6061a16ac779052a0b525b1d0fb0f312d8601f942295b707cc56d4afb8a9a2bea5afc31701b52d6639693ec96ab1cb43e686d096a71e848bb4b4f83d259d25a2c7950bed2cf629c85310b2d2cbe2a285989657027c39b84f329c92c9615c85fe8a371fac28d4669a4f6048c334499b8c0e1eb430e49898b9251e228dcd951336262214cc6070c3907665e08bbf03a22cd46f4406f83a204ac0ef81d905c601bc14c8dc70a360c2c6ef451b8fc6146c6f44b1b8b8a5ada28dc4a516490a6614c81df03b20b8c0f281d10a36016458d8cc319822cbc2ac87eb16552cbe89b8f9f023e2cba28dc51b1637077c0ec923705c5146e14c81df03b20b8c0f281d11636146c08f80db165f1f8c25481a50a4617dc88988050902568228dcb1b03b207940e8851a8b8305d42f2451b8232036c6638fa10aa6011c28d91a909a6198433885c124121f4430d4b1b83be076417181e503a22c6c59791371f252cbe0e881e503b2077c1718b1b0fd644dc65c81190ab22cae30d930b29352c6e08c80350616016c59784f309ea3e2c2ac87eb06eb186c29c8b3909fd0a660ef81d905c632042a681d900de04ac0e88bbf1b8e) (q (ReplayFast.packedGroup 6 0x35e5108a37147e0fa40138015003a009440280d7049e092412880d5136625e440a844713f225a450790ff11d9035e5218463146e28fc1f4838f097e12f4248889912462e3451980d712b21e543e8873b00b5035e21782b080c303c40998061144228dc51f83e90ff2290406b836d0f3624ac872860d04be26cc9fe8417086256b44fc425f81e2288409980610ff2035c1b6853f0a5e186c0b480cf04be052c14e460d819e009c00a801d004a08fc127824901aa26cc0a58169053b536c4e6835505390db625e84bb2999035e2fc8a210ff2290425f84bd01ae10c420f89f9141e1e1c86a40d7946e28fc51087f9148225e412880cf265e035c4d9829d86da2792030ca21146e290c2318a3f100a0fa43ea806112f2094414e4061946e290c0308a330bd22562030c3e908c6033c0138015003a00945c6860d123e24ac06a90e527fe09244d98447141e01846a889e48fab290c1c784bd09760ac42178be1102a27e420c8a0f088e26cc4968633146910be20b8027002a007401286112b5a035421789f8856312fc0138015097a007401285f90efe2d143b287b1141e107430880d4826703c4404813301e2202a0b1c90b0e2904ce09980f114425bb425f84bd179e1f9c3e8878113f225bc20c80da826703c45108a3d06be0252078c0f10ff603c43ff87d501e2033c2978027002a007429b80250b2a28fc4b382b107160efc1e489f9134a12cc1f18979047e098c13489b301aa058c09942b1948628f4158886b06a62792435c0f10faa14dc2978595146e259c4ae83f710d5259e067852f002a11343f084a912c703042d5495d81e228dc29b852f0b2a1f5406784bf002a12f400e8966856303c45218a37147a14dc29785950faa033c25f8015097a0074158896312ba259eba587e70fa2047c5b9886b014a12bc0884963897e12ec36e86e520c628ea4aec3f70a8212fc25e853710d61f44a2b8d4a90d711c406784b304c618ac4d942b181e2290c51e85370a5e16543c587d50a8212fc25c84bd13ca1c2c3748d4b1a8e1f9c3e8811f1dfe0ac416489870d5a194c3be89410cfe0bb470a42b1947e28f406784b9097627349d796db05620fb41e183cf051212cc4d28ae704c625e4435809b13651f5607880cf06d2279422082fb141d03c6067895d01e20da44b840f18faa29044ae8a3f0ed211d40678963134a25e44bd891f112203c44b384b281e3033c29f8027002a0074012826304d226cc06a81c901e241bc5074967897a12ec1e285e492c7290451f8769082e258c4bc894712f5258e3ea852f0a7e17a430a47d59482257451f87fd147a14dc297859508ea1e4406784bf0976258c51d906513ca17dc135896b139a0d5c158809512ce01e44b8811123361f5408f497193ca129c17d896fa4b6283a4b1c95d0ffa14dc297859512c617dc4b5c0cf06de1504297809904d6044436b811e92c71a044ae87fd0d69257651b8a4312b2290c51b862b0b8226ca4acc627146925563878800929b29244a4ca3f0986299a1a5c38b0f021d92067c34b12ba033c3ef80cf129212fc25e87db0f9e25ac4aa896f083225641c6844721aa1d944a689730f2a258a4b7c0cf0fc6036a4a4c0cf12921f8c3ef896b12aa10bc06d496d9416189c4fe496b819e1f3c3ed87e3097e12f41c58765078e2c3c4b585c92c2525ae29f852f102a42324b4c611279e1e643b689fa92c718cc4b149658836287a4b0c46308ba287a4afc4bf09721b3c33f4951937618cc527494f92561e6a4a2c3c707a612ca474c77f179d1bbe621899e8bd70b240138015054612fc25c89d30efa19fc367829114090d2e0678027002a007401287fb06950e761ce8cb314f10e7637486ef14d90736188805a838b296452f89ff0ed60e72067c0cf129e07140e6835b12b907360e68027002a007401287fd069725cc1a5896486c318ac31389c10b82295216fc4f711d107164b880cf129e07340138015003a00944b783ed0f36247c495914121ca17ac0e2896505be1ff44b9834b8c56253431385c112c50b7e0138025002a00744b280cf129e25bc1f6897105be257435e8959086a016c1db824f1292110c4a841cd819e257c0e6894f12e225b44ae83e5100625bc3cd89271256243c872836112b22ae497441cd8a5e15044a2834b0dae10f4012853f089207345c4895f05be12a44a48fc51d2207547c7434b9632257c16f852f002a02f41a54945928a257e067894f06ba25b24a2c0cf128a253c4a8c29112a92516067894f12e225bc4aa93cf123e45042f581c491d313d470848bf8ede0e723e0c43b14091c5e25f84b91851167e25f84bd0716342a1f3c7171741033e16f80cf12c2150429786d717122d3a1dcc0db28ce5194a4740cf92e20a24067829f12de167c4aa40cf92e225444b084bf0976033c1dc83e720ca200a1f3c289128a25744b4896b07ce1dc482f88bf124249c44b743b98a82258429786d11762254415c82df09720ee46bd811f203e4134b3e904887732544144897112c212fc25d89690772419440040cf976215044b0852f0da234e44a882df12be11c406743b98ee21b744b5905f12de23a445f83b912421e6a067c2b90a82007429b80cf2392515c3e0495f976215044b0852f0da234e44a882b905be0074401879108fe257a5d8c9612d8d257e3e080ce92a32584400896112e2) (ReplayFast.packedGroup 6 0x28620e0c093029203441c985410a5e1b5c3e080da8293024c29b852f0b2a034403085850292070402c842517dd070640584a70952033c2a0852f002a1b5c21c85aa8293034403093cf124216140a488db082e123a06ac2890a8212fc06a898c8293024c29b852f0b2a034406bcb8b00b103563c185f881a3024c03085410a5e12fc25e853701aa035c2ca80d1140a1dd44ff8a070b0a1e5c4938921121e236c0a480590dae10a438c89f306264354339900a829312a42538417019e150429780150dae16ac06087c3087e1e844f940d18a6e024c29780d70b2a1e440678541002a167c3f880d107e21e1425d83af053e05249d78c1707aa02242fb414b87860fcc9d740d78126202a06ac0930f2212fc25d8a7714f628242cf80d5145e1fc41f480d7082e0524832898713de276c1ac8b6d21fe569a06bc0d702931e142a084bf131a0a7c35a40d78f22167c3f88a2f0f6e287453b84bf097641944c389ef06b20ddc5ca805a81ab1e442cf87b7143a1e140498a7714f612fc25d83f101aa105c1d78289053e276c35a842706ba41944d389ef17521b8c52540d5812629dc03080cf0a8214bc00a853714c216542c2805901a3129c25484490dae258a049c7fd01ae035421a81c101ae05243ba80d501a20d343c884bf097a094414e8a5f140e08cc50d90d50f06299c124814b0126123a124c47b0f6e03542308b6f137d08ce22e824914ce052cad1809387ba033c49b8939110643942f0848d04660a2414a823f1306024c4ec414b87ba04ac0a595b11306220444b823284930e3c25f84b9097a1e0c3b282490512178440d89392b450a7606b81490eea03541f487991242035c46d848e84a314bc29f87f90c2909263968b408293035c030838f01aa03440a481c104a2299414e8a4907d21da43cc89211256236c87295a304be1edc124429d80c225243b683e90f32248449588db21ca568c83a825f0f3a09262218411136a09249fe425f9422130c50a42518f2212fc25e878721aa1d943ce87f30fe204cc1a68027002a297c50d8a6708ba1dc43e2893921ca08cc4c18879054e47241a889ec846725dc2dc41c18ff2054629f836a82931fe429f852f0c3603543c8859f0fe21edc3ce80d701a207040a881492af60d6c4ec41519436117452f834d097a12ec4c1897704a2123444b88db20ea29240a8957b0bee27642f28355279627b20e0c7910b3e1e74099c3e90d91035e06a87f901a21e4453d8a6107d21e6c48f89211256224444090e50266070412f8a1d08ba123411f824904a227044c28481046628242cf879d01ad08ce1a680cf22162c5c144812b012608ca12fc3e90ff20d343c880cf097e12f43db90d50b3e1d9c3c18a0914962c5c1cd84670256269c4c282650ad608ce1ad89da83831fe420b8b95143a11ec56c413380c20e3c3fc8a7b14c20fa43cd892b21ca2484440891f11221e4425f84bd097629a42618a4b20ba28243c390d50eca28743ce87f301ae105c20e95ad134e05441d883c50805035e22e913f091a06b411f824904a227049a4898481ab0e3c03080d5145e23a41278b9881ab28b43b487bf0f2e248446d80d70f6e11ec2478417081d03461c7853f0a5e12fc25e80d1145a03541278a2f0ed21e5c49088db01ae4354078c7830c29035e5178769141a2e54ad140d581a201845168a270986288c39086db1242236c06b838f0986288c47480d481af0e3c4748a2f097e12f43c390d52b5e283206aca2f25d227d450683e716a5034603080cf097e12f406a823f0ff2035c52f8a6107d21da4068872114b21e64261892b148a439435e8a1321aa1e1c4ff843121422db44e889e706e20ae4b3340d194be1fe4530876907d20e3c3c880cf01e21e6452289211256220487286bd14261edc23d859f13fe10c4acc877309162db4377897d08c2279c4dc80d10382563a06bc0d5047e1e4406784bf0492094406b89bf130612040b4873b0e5a1ce408f85ab18f208ca06bc0d504a2092411f83e90f3624ac872836d01ae04cc240873b0e5a1ce408f823b02d217da099c3e90ff2270435e89af0e424ba206bc5c10bd225d206ac38f00c2035452f83e901ae03c4522876d0f3224ac8728132849f1df45e74133876e124420b845d24b6284a078ca5f07d212fc25e88e90f06298486a876914261e6487f86bc81af297c1f4838f14b2130c3b58a4511d22e9c3cc83bb08c2117c48f89b913ce23d42e086fb149a0d1c52d40d58ff203541f283e912ee0f744ec8a7b1306281c06b8a1b0f42107c1db889711b641d45248879053e56bc53340d78f2212fc25e87b721aa167c3c3894c81ab1fe406a83b720ce124420b845f08ba035c4f789ab13c210dc3db8411131d035e3fc80d50922117483380cf0dfa4ba44d785c11aa217da06ac061113223e4491886f0f3603540308a67097e12ec06b8a6f0d4241944ec873b0e5a1ce44f687af09f640a206bc0f109ee543406b40f196d6035e4ec80cf06e21cb439c811f221a27b415a868909ea40a206ac89912461e6c44d88e510de1a6c53786a713b20acc16b84fb0c81018651b80f1144204cc0308a3f07d2035c3fc8a41049e56940138015003a009435e83b720ce283c20b843713661edc20880d4849f29045108a3f07d2009c00a801d004a093c12480d5136612043cd892b21ca1af450787b716dd))) (q (ReplayFast.packedGroup 6 0x10d42168a0880c3263c17d89908043033c2978015003a04940af873b00421b3c353873901e201840528149102a258a0a4c15f024a1a9c5f6406182be049439d8021097e1df439c838f00c212f425d824881e3057c092873b00421df4353946912bd008629785372232057c3968020812707d48344021824a00840c480150a7e14bc25f84b9004e0a8c078867e80430624092809300c2033c00a8021003a009425d82610e2e052410a9661014a2fb486985ab05b63a620a4c12504c21c5c3c2815f071e024c067801d100a1ef421e83f1134a12cc192814884c31cb40af418982be1a9c092415f812620042a0829d024a1df4158946924161ad40c4815f0126007429b84bb05721c2c0a583b12ce2098215cc52f0a6e446408f82c3068211c440442b1853a5d2c29784b90a6e5b6c3f38095023244641838d14855f0f4c1e487e6853b0a740928093097e12e4400877d0fbe19fa14ec189024a024c33782ed04c32024067852f0a6e165408f88fd17fa04420e0c3c90f7906261a680950a5e15040c486d70fce033cba5809306de20220c4c34d012a049404984bf097a12ec14e818904c21e1438b974b0d6a0a243b2879d0382200c1bb87b120c61b7415783ed129e439443a8c7105620eec518896505d10ac61f68c7107762442157ca7d145a286c4b0841b0fde450c17441c1824a06241308785069a025425f84bd01260a74ba587650f3a1c5c14486b500c2033c2a08015003a14dc01284bb06d21c2c34c83d5055e02240528933106629f44f689830dd211b403d84f51c5906260498125053a0d3404a8061019e150425f84bd0a6e06244ec89dd13ae1e14ba586b50eca0ac440183690e16271437481c085631e744eb834d019e1ec44e482b106d227444e2858508d90ac6234834d097e12ec1bb89cb20c60fa420d86dd112a122a14ec0cf097e12e41b788030efa0b9c33f41898972009c00a82a313b2271cb6d89db08760622130c0930972009c00a82c905464e0a0afc09302be20020e0c52f0a6e12ec88c81c08313276c4ee89c70f3e45da0afc093101214bc29b84a70b2a259a092c1250e7214dc092852f0b2904961b6809300c212fc25e84bb024a1dfc0c4815f10120e3c124d6612ab106261248189019d097e3bf84bf097a5562124c36d024a1dfc25f84bd2ab2033c1c786b701320f3425e84bb080506263c982611689057e04981250fbe033c2a085370ffe1adc068836f04910496092809306da033c25f84bb100220141b9872d0e42047c12f815f00f206242f480990d6632d434c83d5055e022414e82b90562254215cc9ff0c5626b2158c2b113a218ac4d442b187be0b5214eca7d14d6282c9d889dc852b09445318a571385094612889b90c4e26da128c62b0c6629320c4c093100a200412f81890126201440081250e5a097c128849701b5097e067853f0a5e440a128c093100a033c40083730e5a0fdc29f85ab096608341b54249823e4474385423393b22c5c4e341c1a0aa13d48294189802a0074052972302bd0496092841701260db40678015097a007425d8801100a0e3c1b9815f0312033c4d285c70f79062605283f709660f44201415f819e044c088872d1b2104960498801100a0494530836114fd049606782630906057c0928bbf14be18ac4df415f819e0dcc396814997fa23f2092c4af071e01e460786a10ed212ec25e8093019e09ac2fb85e502be08fc5b1849281ab1e542f740d18d6e261c356409381a2024c06a852f0a6e1654119880b12d617e2068c0d10a82024c29780d50da21e4403084bf097a14dc25d85951016052423a81c1023e08cc1fb896b0d5a049483289870dba1fc43b287670f0e035c2fb807902ea062452f8a5d13fe279c4dc897d0f121e5c1c183e3123e249c04d890f0e261c5427a83231e2906261248a75140e26fc4c18ae507c20624427890c84931e5c4938929121e214c5728981137a0fbc0c4423381a2024c35b41c18126035440580d1296a033a06bc0d709ee13d471740d79c5613ec82740d581aa0344049879100c214bc25f84bd0a6e165406b814911d21f445238a650b0a016420c925b04bd052629b80930a5e16540688061097212f425d83cd0d6e17940a4808d09121ea20a4c061019e12ec6bf84f717ca02642fb40d781aa1e443d580d701a2024c03084bf0976280450284c313f623a404a83590d5a41944ef40d58f221eac06b80d50ff627d206bc4bf097a0d2a06ac0d100c2035447487fb17310356030809301a214bc29b838d0ff616545128a0d14562e642c2814881a3024c06880d701aa1fec51540d581a2093c1c6809301ae28643c887ab0b3e281406a852f0a6e106408c85950381035e068824f012a0d7c06b41c18efa12fc25c90eb00b20a243f0867e81af035c030809301a2093c1c687910f56167c29784bd0a6e12ec4fa8a0d0b2a28942c294cd029318443f189930846016206bc7fb01a10356068824f012a024c53a87fb06be28b2068c0d10126018429785370b2a052453b8a610b0a035c53d876f279e248444083e3082e0e6440585370a5e165487689db12d603520a4c093101603440a48a5f0382150429786d70876036a0e0c41702a210fc5a98a1282930344049880b0a6e14bc2ca814914ea0f8c3cd892111b6070425384a9019e150429780150dae16ac060843f1596) (q (ReplayFast.packedGroup 6 0x9609982c9004214bc25c8015031204e40789469004a05240af880b0892129c120415f804212fc25c84bd1af21f42012c02502660b2409c81890d0200842a084bf097212f429b8a7506ba057c127870514fa1b946be87d12069057e01084b901b6407c253880a804b03c409982c90272062400e8021019e12e420b814914ea0d7401289a11af2407c1478369209a1b9c4f640258312105c0a48a7502660b2409c86810042150425c8537049e1c140128a7c829304cc16480f128d20a2415983ed2cf6062400e84f3004212e41698b69069a2e941ae848513d628ac5fe8471235503c609984bf097205245a0867f0e2e1d9c0af841701e20aec5c8415f82be008425c94c3140d057e87695ab128e282209cc4bf097200543a8974d0cfd04ce00e8541097e00540af8215031204cc3a8898d0d525d32099c01d0d52057c10a84bf0972276c4ec81cf01b604cc33f87170f06271c11989cf22ee04e43d0898b139210fc405413393ae08544ed81cf01b6008425c8d79003a033c297801528d20a3c2cf904d0f3a1b9c09989c513960da422482418182309a0e7c0210972275c10a89db1af2007425f84bd087610a44e389c90f0a1c5c86a828f039d0856340801d0042150425c80150a6e1a940a486a92e9a275c1278705039f00944ee415f803a062435485410a5e1b5c0e0801502be5d340e2415f93ae1a040108541097214dc12787e70e0a057c4ee41c5804212e440341c180421f8425c8d4f1aa61f9a0c4c6a500390546106957e824b13e4862401d803a008425c872d05e9034601b936e81130e744f5839d13d227c200ec01d06d90096372904c803b00842a0852f0972007401287670efe1e0c3c385cf148228fc3688a3913f20f8c3cc892712423d7447788db0cba19641ca87430f8500960448125031200948ce40898a5e14dc2ca40258b921f3c00e8a410a7e0dac25f84bd147e202c4008b7121aa27e414d8a0e803b171c25d80210972034429785372232410c6b78189233a054404485f70972008425d8fd3019e14fc25e801d0a6e00942e085e5078a0f4431f897d1372091410d82171e163e7406f81cf08160da425940898972034401084bb02a23f4c6b78189233a14bc29b91192086033c04481c5130e411c31f8a5d14b61c44373901b06ca279a0a8c021097612e40688d6f0312097c0a840d18a5e14dc0688595004212e40e0808906522fb413040898d6e1e0c25d81890a8212fc0138015233a07149d783d5079e4bac044825f054626320e0c52f0a6e03442ca8189019e12f404c826122e214bc29b80d10b2a033c04c81c0838b033c25f84bd0a6e1fc40e2891b0fa22dcc40441c1804212e40e040d18b8e03420e0ce2509f24122068c52f0a6e165412082610bee06248ce87cf031214bc29b859504c2467425d84bf097a202c4008215038243540688c1704921ad2130c021097212ec3d48d728493033c1b783f7004212e425e801d0a6e12ec2e085e507aa0bdc14f8b9123920d8c06f84a90221090629785370b2a062401084bf097212f400e945b064a171c120867f17b645c2120c189097a12ec06882150bca0f3412f4215897a12ec0e28af5233907163f891be82a3033c0a88269101506260c484b9097600846b887910f261e5406785c92dda20045a28611190a1f8c13584dd1aa607846734189947a00842a084b90a6e1e4c3c894571476290c0afc6e51af9049601084b917b50086010812480c31584197913909c500860308021019e164c396852304921cec0af853f0a5e080c30d412580c2049440541698522280a092c12502d2008406787fd06e61cb42f3815f04c60a520b4c12500c2033c2a0852f004220040c4826917520714368816902bd0716092802103122ea403087830a8212fc0138015131a1aa415141898a7e01841b5416986de0da4b8f80db24b62e420afc0cf0a5e14dc88c82b8824b018429f852f0c290186030851d004103d610a89d706be272a030c15f01ea2024030872d024a0924101829c81eb05a43ff80f482d3018422680cf04d2008404e836f07ee2fec15784b281eb018422680cf04d203d41a6894502d20abc13087e682d3033c030826901ea0d3415c802081eb018422680cf04d2008404a80f5128a1f9c15c40f58fbe033c0af806104d212fc25c80f51b2205a43be867f28d2559c88341698a8214dc06783690e1612fc25e84bb2e4e1a641ea85e50bba0a5207ac53702be033c1b484ad00c209a400e80f501d6037c2e081890be609040b488150356307c095814913a6071445f896c848325fc52941898c22018207ac0cf00c209a40c4802080c3057c067853f004a03d43ef82b110120b0c60d8369094e4bbc220824100c10b0e07a8021019e1f7c15cc52317f50ac63ef80f5024a0a76067873b17f509861df8095069a12ca07ac0cf04c203d400a80fb01c600945f088b702be008425d85e70b6613cc3e787df053a0ac416184c5057234dc6338c48858712ec6c08c59098a2c7414a42b9898a0ae45528c5e857312ec5f18c67176d0ac6019803d17790a7625f911118f20f341e4823d0529098609280cf04c21f7c25888fc84c3057c40487df0493033c39d88fc842b0d6c1a789e28313148c085415f82be1fe43fd948c82bf1f7c69c8bce829312fc25c8912824b148c01040f181e228bc21d89f481e3) (ReplayFast.packedGroup 6 0x97e0ed89f6827f18b400a81470e62156c0b180310136158427c808d027e0a540b3858b04be2ed44508b590ca6131c673826084bf1cc427c8fd90a6a340412f4167806201742b084f9096e231446188c7114641f445680f11046421492a9607284a020415a846b02ce1e34168888f11fe0a6c375926485373f6448b84c6852b00540468c3f16b209863ef826122e104fe0a38163027e0394177830d1fa1093e314942482c7058c1279765028d0a3e188971501b509a697b8cf4849f051c0b1808d1f72334cb7d416382c63f5c0b182691f65058e1278147013613e42c1828f02c6002c04f8e7682c7093c0b1828f028e026c7f284f91cee027c19d82e72e520a4618880da851f058c134d68f028d058e1278147013613e40468cd31cd6027c7dc813f0e62058c7dd424f828e09a4025965705c6156c9a781d10e8e0394ab3824f1e6627dc7714269849e3ee20b7c2e7054e1abc0b79722849f051c127870f04d20706025931f05ce53fc33781c1054d09a600a8cd30aba023479087df111609862a28b24849f15740a3834d0136093cab382511f663cbc3a3804b26a20394b2b81d104c23b72128c56109f2366ca11950b0552549c3218777118e0acc411886d07d62d520a3c14704a23f12130c9f705c509460a38a86848b0b8c0e889f6828f091404d814704a20c3c736425184a24a8c7df4251802a336c018855909f202341288fc704d21c3c1308653098e319c5978ed884d300c402e856109f212dc48e82a92a4e366ca1188c3118e245c32b828d115a208c47b942511a22a0ca624251802a336c018855909f212dc04682510e1e1f7c13086530a8a131c45088ad2c0e1b7c30d81f72a020b8a130ccdb04bf0234b0c425180ba00c42b084f9096e247415495271b36508c46188c70d06195c14688ad1046509466c8cd51506092631a85a0848b0c1c0a3c147042b3ebc0adc66f16b1051e04d814702b60c2c96d8e6a82b7056c27c866f042a1c3c21987110e1e073cba08e78842b085402e856109f2247446188c7115a208ca12807f0bae05e418582451ce1056e1858e6a828f026c95184f9049e092438787110fbe539c127808d19a63ecc7dd86c1028e194c32f84c702b62a9476b424f806600bcab38f2e84932474462805d096e549c164824900962f1cab3965705c6012c33782a704f2203c08b83091e59092627c8561123a230c456942500ba231c411807f02f2175c7d98245a33e508a120cd9b237a508a119c7111fc9085601680331ce108061668924839f0c2c73841c182de1aba04dcfdd013657447e9409b813639cc0e781c10e4a33bc04684fb013e3f740b1caeb02bf1a2c0adc0150d8215fc0568559165e4c6a04dcfdd039e070439286dd069a056c7da803119de33b4674808d0aba1b0436a815f187a194c76f8fd30122159c02b84fb1b36131c4a088a105960b4483e80c70192026c0b141cf82b63ed40e7830f1ce5073e7ee92a31fa63f7c0e0813f1dbe056c5558fb4838b16642a296188383056c7da83071f81056e0e0974f1fa613ec0ad8e731fba0b9cafe866f0e62027c180813f1fbe0cec8d141c182b60626739816b86163f020b4c7cd2131033e2fc80cf0bed056eba78fd3006613ec0ad8fdc82bf03943a2415b8096157433794ff2c3e3f7c0ad82e7258e2cc4361908682b712d41448ced19d23f04a548711118a232c6cd942311c21ddc19086bf2c7a163c446413f8dba160c09f815b162504fe2c1800b01ca04fa0adc5830016050c2c1800b1fba19bc18890b91f95050e1878fb4827f161c7da830d1a223f2a09cc0eb165a37ea099c7032dbd03d692d880881e30e1c1c4880c819f1e0c8ef409d85be408c27d8e0e8007050c001813e8113175c28e946081074f5c84f402983be18fca154027802a0afc1628028804b434c02a936e80430154576401d821257fa00ac021003a101c00a4021803a005401281c1004228a4013838b071a280c20c8a16804f00940108a5b002a1f643f38bcf0f2a29c43138a508043009c00a401d802a007401080278f26009a010c01d0ff600543ff80cf00420da404480f1013a1f9a010c01d0ff6009453880150fc20084013c0f10fcd00860678795128a098c128401d803a00543fe8b18803b05ac00ac133003a005435486a301050056012801d002a1a7409c89d5003a1a74536835d09e6008406784b9097635e4822901f004e0a3c82680f31e1e54b46904027804212e438b81692001005601084b9004e005435782a702b640044e980f510020fc425c8021200214fc29784bf09764194183901f2e3e4cfc30a40f582b61abc01084bf097212ec401906501ea0ddc80f415b802a009c15393f7004212fc25c84bd1aee40043e88153861a036a0a4c0570c0503c6010852f097214dc88c8bda8183056c2f68152813b00842a084b90a6e515c6be40258d0200940788083804212e400a82f50d5e020c800830d01b610e460140838972008400e80cf013a38941648027002a0aac17384b90042407c1c984bb208a017400e84f30a5e005461383090182036c0e883a7040207d47ae8fd71f4205fc08b80828267008425c82f481e315042978d06804b009409980f10cde070401087e10f9a00743528541097212f429b81c5223e093c1e394571afa343cac982910bd61b9450540f1803a150429786a50dad)))) (q (q (ReplayFast.packedGroup 6 0x47a208cef1201e4e8c005811f2001101e2b084f5007e366a1f7c55b07dd0fde31f886687e73bdc1848f0087df013433692bb254d0fb6ab3855b00824774b2b8eb52bba3b1a1f4c08d0fbe156c396880b100229cc23a87f70eb645c21f3c7df0ab61cd4b1586d714e64fec30a43e58d8644421f1c03f0c7e0f8627a8561065e18ec46288c302f219121efc63f00c10f769518eba855b453c388955a80c300c402e84f90ac218ec030832f02fe231446188c7114622b44118c9f29f25094040865705590eee1848ff284ff1fac21c820d005609fa1dbc05d09f21584019832f00c218ec46288c302fe228c45694f9098e23c427043a9a006002c775439d90b257721cdceeb01d63fa21cccf0f01d6407a1c4c0411e1e35e4a1d43879de207ec80043838a462b7a1b9c4f50c050dc619d816286db1e343c784de86d7048460c834686d305fc1d543659b86091e0058e3281233c14123809086534af440f43018022386a14fc033193d09a627c805d0c0508560bf950e83131a2c31c415983c216c209cc55d23b9026e09c8fdd0272056410a8e73013637d46358142814f146402380a682b3085409c818882af076c171413982ae44dc0ab83010272056417386750a2e51f20acc3290136397a09cc157226e0c0404d8583027208540858df9013608546d1830102ae09a472f40a78b9a067c26b80a718da0a7c0ac43618a32067c636916a86bf0bb4586430181360d7c1808dee86bf055c04d8329226e5d3c18a8dec802b00544cd435b802a2cea0b9c01502e505de00a8176812f005404b4359802a45221aac0152c650d4600a9332869700548b14349802a1eb21a3c01507510cae00a85488653026c10a8da3060344dc0ab42618a324b020e7c0630ac220dc45788c50655055e04d858302ae073c13083011fad098604d82611be6073c0ab830f18d63eca16fc7eb053909860ab81cf04c22bfc16f41cf84c2238c10a826102ae073c27a82d6839f1fac14e81cf1f7d0b5e1858fbe853b04c4462950b0e1e1be20abc261042a026c2c18da3221239c473b81570ab21facabe8e7901d638dc2b08c6b217239ac329803f1b362ed4450976c82af085416b8e6b0cde055a130c09b04c20a746f98fd705da0bee3378bb8853b098404d8583053a0ae417d83019bf207ec58342fb85be0ba63608559258d0b7e27a809b0b0604e404f42b986160732157c30b1bdd0a7613082151cee0a7410a809b18d6368a14ec2151cde0c247364261842a0a7416f8261042a026c15c82af09ea031417442af9bda3ec479480eb03ca0aba16fc21505be0c3c1858fae838b005438d855903890b7e73582d7860e39b2130c21504c20a76738829d1f650986130809b05ae0b7c27a80c501360ba618c8df085bf37b47d880eb1dae05ec0ee84cd05c50b5e10a82b9ae1e39aa157c17b1dad098610a8261061a39bc185805a84c30ae47d74215842a026c130804d239a44dc6fc4261842a0abc130809b05ae37d487a8fdc85af34442ad874721524164a8d90f505c612dc7eb8ee31e663ee427a806304f600f408b880f106e22bc462975b065d0abe10a90a7055d0b1638882c485ab3cbc08b82cc855f156c10a8b49055d0b369db9246855f08548548261013602346da8bc51bea37246f78df3007a13d41558dfb1bf2319c263871b2e5d0aae2b382aa842b098404d821501ee36d46fa82af041a10e4953802b1be60b3427a8dfb1bf21fac9e9827e855f085407b809b055e37c2166cdf909ea156c96c95671192194cb358dc8855f026c10a80f71bf21cc418681c11bd9085613085830222010421c82af042a3f12165d63719521f3c8888616842b016c1868214855f09842c18111008210e415742c5864e4c3a157c2610b06044489b82ae857f07dc8da42af855e0afa161c3b515ba171c2fc42bf86123f2a157c2af0c5a2a1a157c2610ac20c2415742b9860e0c247d842b188fa44a41a442af9db63f447e482aba4b24f5c5c342618136160c130813901ca5764006953685471eec209426184c2026caa382a2854f045c65642a39bde37e485582a284c3026c0708def04c20a8e1838dec85371cb497a426181c2012c21c83091be1093e00a86c10aba166438d854525e9059e83e88ad049e49520b1c7932e0504feaec800d0afe03943928745017a14cca2b409b827e058c04d8260828f509428b85c52a0d026e0b18147013613e4046873102ce1b046ca815f0536027cae8829d86323f2214dc13f011a051c0b3815f0e6238dcae8813f02c600c404d84f91ce214d4219415f8d821cc42bf8aeb28ae057a0b3c13f02c6051c04d829b061e160c03c810b1c6e39e4398803109f22b440b386530cda131c738429b828e04fc0b18583061e2c4a130c2891535059e018805d09f21b4c0b38bb5103e0204164837906fe0c6c3fd9481107222c4b0386e505262bca0b3c0312a4e0a4c578413fa746058c01881470136017425b813f1fae059c1308ee309f2158425b805d2ace3ccc14a85890062319c26392bd103e4cb214ac031118a230c46388a31046131c2628081051a2a0a130c0e50afe322c8548d112702084479980db05c62d0c13d81db022e4b3a0b3d5670b063f940058ee31fae00c402e856109f212dc79981670b162ed440f88a1010201fc26384c50592194c146812f2e4e203c34088af2c0d) (q (ReplayFast.packedGroup 6 0xec2308117244e086401e83dd170a080477843dd8862370a01dc03b0c460f7418383ba88272f7c59a43dd8232080c1a685610b0612dc1ee8307082604646928b3488271afcb8b8b868077118408c8203082600ec6228b348077045c101922700762e145db8b348827045c08c84130862343c59a441380c6045c25b803b0825118610192272ace1184144804b26a245f46eb844388863d72230c34d2ace160c2308463023e3d72231c4612ace188c18383091e71118608c82032ace118461b8b351d8111869139567060e3cec1008dca88bf038c855445d805e045c5c2844d861a016a224c1b31b75110601d8440888f00ec9e1444384023b0213ac27b102e09d2220c1db022e09ec200881110b6472a09ac11700660b34633821f29f204d43e342cd80c60b32218c03d0556018c25b9061106e20e4451880f11625174263827b04fa256c6904413a0c209ec64c43ef89b6021a100c033154a4184a7c84c7107241f43bb88231162230c100945487b31f7c5398b34878f38748a6968c876304645e08b3486870c4c06d423798564a1210cc3072001071e01982a92a4e0b3c1ef41a18b060f8c7588ea31d220aac7224183811a109a048d3a3012105be02e802f02fe104c44e40bd8ba22f1c33a804b24f6160c0c181c707b20f1c1e983d72cae0fbc1d88343046e14ec10c80de81232f1c025855b017a13549a795672cae07440e0809b01b605bc0d084f901223d749d68fa0834338cc6f48dd7279a10041098117110902461738289076e024432981a082df0d341448dc31e1e3b0402e803302fe09449ac870f02dd070639881c0817b012c2ad858302b610c408880bc887b13d427c8dbc8863108c218443b9c4a3d747cc8fa08863160c27e4423978e2a02209c84526c9071e8b28675009642ac9a88111240e1cc4afe81c705ce113c8838b0f16625dda1f6c70f2dc505be329816e87c70fb475143df806613e42b09527056609021c4c11f209909e613c967280c3026c043806104290ab6b69874f0b8e5332030c061011a091c15683891d4639142a99137199e36c472a84f900620da2156c57f015a15840e28c2d1d46154c2e291370a2e333ca7a8db109a63954330867109f20174008889d2412207ca0a88ad07be46c20e2c57f0389091e1f18e8480c318fc04682470dba160c4a58061055a104c1348e44882715fc0fd81c58d821c6ca2b81c4855b36c46ce8bb30389091e1348e84842b0ab412380870136104c2118e851d46154c89b8ccf1b62395427c80310429108e04382ad048e02341f183070876574439880c30b060c3474a8d950a8e1062209c4371d610ab621182478862026c04382470b06104c7588e451d46002c89b863f1d2236c427c82ac8827021c21e8412887f1cb415f443d810e160c21b800b060e10eeae88e8a855b01741564437aba23a92218c09b010e091c04684f5007e10c464f84358ca6109c7224431810e160c1f6809b010e091c01f84f5011a327c32984278e5a104220fc81d12621f22209d5d11c7d0fb61f48eb0848f02342c18e871c72002c73d8e85048e0f8eae88e7e848f3a142b084f5170e231442c88a3048e3924aee945d2776396a123cc0d11a5021e043824687370e6c7004399873238921efc84928490f7620e811e831b03dca5841598a460bccb6d40878136021c0c6894b071210bc9d180630c7e4dcc41b883910b2208caee889d08625ae4304951b01ee407c0a8815901b50e2604682698e361f7c5398268857f586446794de84d358648df865f119e1fc4127d11129bd0636043809b0b9201241048269084604fc0c696b8827f08248604087811a0f7c043862d08265ae42bf91370a460e22043c09b049e0f7cab3808d09f2017415f813f082610bc07295d9280634446b3882101b6021c218413f8d8204fc38f8d9507ba47dc9518f991d990afe02e84f90136093c1ef95670ac2023415f841307c610bc8a7881f115a50942eb93a30afe156c0558d791f3210c4304867d18f20cac3a691b0857f026c046855b2746107475d8f99057e3b321efc09b049e12dc27a83ed07be107c01f85830e4a109c21a8dc30082148c07b82f327b2344423b8ed301b610045694435807e36440fd857f2bb2322c6888dd72702015410880db04f637a40f0811708024b3a213c55b24524b1220fc24f007e107c31f8583023e3b0401f84f5065e231442c88a3098a16ccaee92af1da5107e31f871b0d8213d419784cf11890fb604d83df041242a402485c907da0636291819f031a4d2c49d43ed883e41a40728dc287bf1b741ef424f811a4e8c1f684271dd6343c12743ed811a13d4219843527ea231442c83ec886b381c6db8bcb049d10ce31f83b6883f02342c18bfb02221076360871b049e15fca2b42478136091c20e841f0ab6109c21996b900820c1c33b83e2886713e4018956706d210ba218d3a31f4110be9d18f5c884f4e8c80044239296026a20fc09b1296091a0a8c55b02a10ca627a80630652500a20ec247018602ac046858308331f7c3968a730b02202c208880108ea4ad41ac44118fbe29ccb0c4087810e32321f4c00b023d0f8e9d1901e848f160c1f48411048e0f8c209d3a31e1d0f8e2c183e300161c1c82643e3a746552a123c58307d210442ad83e3048e370c16d815287c7026c1f4858307c61042123d1dd048e) (ReplayFast.packedGroup 6 0x136c030802b1cf609a401f8c11016e13d416f870f166a07440ff81ed040a392c72e805b072a045c21382bf0ca616cc45384c685bf00ac73d826909ea15842038b610ca616cc20e426980563a4210ac4f505bd071610a824709ea0a72074c24709ea00ac1858307085e03a46d2803304d23a1c38d81c51c722a94a7c893d098d071660481c484d300ac0748da5006601746038c0b09ea158425b8711170e0aa4a118d9b11861a0c3bb88ad0cb6138447785d90c6a22e2074c02b09b601840748e87181209a2074c02b0e220aac71c80e909ea1cb41c1442f860e0c2c0158e84883b1cb484b4323823e391214ec7df0539090627a85612a16230c83e88ad210a34841918240859b321c02d4247859a091a1b1ce8b061e3fa2123c24706c50fce15f83ef8b76222a1b1cfe900560c3c74542478616091a1a7d1371b6d091e183802b048d0b36ae8821580562d3a0c6ca9d0ec905be2ac87eb040a46820a6c06309b6381c7a084f923ea1bb404d95d51f0503eea92891d11860d3ca254091abc6026a015d5670ab6024420e80fb009613543a3934f2cae03dc0e8802b09f213d421e8de3059a374207dc0b109b603ec05884db0406018207dc0610122156c0c6841d2ace160c26d80fb0b3606ec01584f921ae13d41b18de3029a3742048c0ab0162160c26d816f09e613e427a8091016e1074706922700c20bb410a91b90832407a10ac091083a05bc27a84db016213e4706922700c253fc80f409182de13d427980b109b61074048922700c22f1c10a84db01620244913806107de489c5e380c3011a02ac2c183090832036a10ad68507e502461f784db042a012c04884138406358210ac16f09f20fbc20e84f509b61ea405882150406104c712441d991e05ba1f7c0b109b60fbc913806129fe0fbc26d92270162108c03043ef82de136c64787a904d205bc27c84f5191e38921f6c0412cad0eb6a5d80da8313186c985877f0b761f4c9778765004606220e0c1f724a505be01581f70c12156c30d87e32a764bba043d56f0bed00ee2ad92ac8057021c2ad803b005605bc26a81c11da505be015803b02de01740439567016212dc26d806122f64fbc85b800d1f063b4c7938fa12bb2588414a950b0e1e3632015c4db0056026c0b7808700760eb40178368875b559c1f68f26805700ec0b7805d010e156cab38561096e080c8bd93ef01f642dc9a7802b1f063c9c7d082950b12578c451844728ba4af4097881f16a900ee0b7805d010e00ecab384db1e3e0eb404d967911390eb6043803b1f1e080c657827d82322cd20b7c27d0076021c0b7855b075a1d1c07b84611bd10eb601d808702de0fba13ec03b010e05bc13e8f8e82df489c1018ddf11e637a20a6c1db072a2a44aa783ad07e209da05ec6c72221021e043823f0ab602c426d80610096053405e87072c2a03dc96d842f083a370c0b78675253110769d68430817b0534043823f09b602c4030804b0076156cab380bd1e9a459433a843109b216cc0b7414d810e08fc26d80b100c2156cab3814d09aa1d1c07b841d07da3b047cc8dc2883b156c11f84db016201843a380f7269e07445e3871d042620dc42c83ed01b6528411f84db0162018414495671eba10cc6eb43ed89b608fc05881c100c1053601d8583029a0ca4043823f04fb136c058815b00c1053601d8087047e136c05880610ab6160c061871d107241f445888c31a421a043a38111029a407ca8582ed07d9053638e88391162348434082ed0cde5a2a043d3a309b6026c043813584061d02043c4db0136046401d8583029a0ec402d8087026a0ca4101803b0c46312459a4135a44e00ec13e8e13026a407a13ec203244e046401d8063022e12dc9238837087604d42238fe8810f00ec1d8805b2ace021c7a6827d0c463ada1d8c59b23d509f601d95671e9a016c633827e829b136c04d814d04f90ca627e8efc829b076c20b8203065203ec2008a9320e210340a643298652105c913811900760ec40ed8601022e105c10192270ac212dc21d845d1dce10749d38ff088772f4c59a43b19c2611747f7432983b60b3608b82cc84fb136c04d9567007609f49f7953e84fb080c08c8f4d18fa2cd2043cf5d27de3d1a01dd3a3010e2f1c14483b109b600ec04d956702b6036c21d827d1e4e3e847698329076d10ee1d8808702b601e401d84db01360d34ab38583023e10ea13ec28900ba136c04d84b70886045c017817f02de22744978821103e208c787880f115a231c9ac85b704fa2492221c2892ace110a1d8c03b069a0ec42318087017a44dc6f44463810e0ec426d803b0136056c6f48fa1122a1e8c769446189b653fc048443189825ae205ec04d0ab64d4433d92bb0d8202f2043c4db0076021a1d8c03b07de2f1c26d809b076210c404690ab01c2107426d8090876300ec1f78bc709b6026c1d8843187ee036a1d8c03b0b060d34855811109b6012c05582ed29fe19bc2918b312586476c5938b0a84031c741ce88368077080c953803b0232080c913834d0ab6160c1d88de91f42331c08f8ed305563eb416582fd04010ec68dd83b104064d4401d8119040230ec59a4201860e08047be43b1840600ec91383b080774e8c01d442f8982559c217403b84061d0401d43dd85fa0b2a01dc461022e489c1a6858300760f748be811f005638945c2900087bb))) (q (q (ReplayFast.packedGroup 6 0x18426d829d01e63d346a2806f03ca077c06d826901350a7607480a500c202344449545011a160c651817b0e220ca214dc72d29cd088e17282f51eba21f40f281011a66036a052d137014a088c04680eb160e0a6c030802b0c4254c214dd137014a136c14d809b0202018404680eb04462c1c172802b05ea34cca98429ba26e023405280eb04462c1c03c834d07323d74146c06315d909062e48c4e814b44dc05280e9053506866bc887d03aa073c7d040a5811a04940c181a1205a3e5c03082fd1a8a02340bd80390232136c120809b014a3d34037826988120bb40228523034a0c94a22806909420e7c1fe42419a8a4dc40ef8f8f039e3d320d0c08d007213d403082ed051209043878353210a20dc41c88a3116210ac69086532ec1060e2c1812501e60ca2092c4f5053a0232079c30b011902963108060811b0184ba7802b011a04940c180630c0603ca046c0610306018c079802b011a31ac1b98ea2811b0294079823f011a018401581890341088e635806083971f3c30a4183839600ac1118e4500c219bc079823f0305088e0528583005603cc11f83e3011a06ba110c5591b0d051e2ea9396814b072c052802b028e13d4751414781e61e8c05280f300c20a2401585831c8a051c75180eb0c7e0edc6d841cf82460e1457c91fa838f545c10583a72df9059e2e980150cd104be3f5820b074e116422d846f0829011e28b804681e7088c27a8269006608840e3834d01e6232426394f90dba13d40e7877700c20a24019825100c6158425b83e102ce207cb04945507d61c54609890d101e213c097841c84d3071c26d809b005609a491b8db0844700ac0308269044508860e380f300c20ba40e3834d16ee03cc26d809b0056101472241c7838e00ac1348e90838f072c01582691d4613d414680f30dba15841558db1154a00cc0e384c70ca60f840b3881f2c1251540bc8357224e0882155c4db0136021c030429b8056309a146c5830056072c0a3826981e6029636080610cde0a6a043c04505da069429180a500ce148c0d2808707010886019805d09f21584a7694250d02175c47585f3059216ccaba8080828f0c8c7514115adbe0df2079c0e901e600ac75840f381d2136c04d822101e601840158e452e9e3a8c27a802b00c25d3c7518063069a0a2425b92371b6200cc0a3825128aa4d745da83eb11420f84a7c84c721621ddc609880f022a04bc72a804f116d03ce03082e701e603ac1a68289005636c40e58ea30066094438784b106fa0cdc6c6422181d2088413441258b06136c092426980c200ac7488e450556088eba78ea28443160c08f802b1d46072eba78060835f01840c4c66f084d05be36188cc82c31afcb3140e980c219bc08c8426818b15642e48b79078d02e6583839880c300ac05c80c509b6018407492e71d09051e27c881f10462ed4bbf40c5818a136c05c8061047e09a40a3803100ba13e42b084b718ce131c0b0907d115a03c40b3908524aa53b4a12832f044608843c682b50c5e2314463888d10461bac040890105a20ef20b0c4f90062319c26394f90eee017425b881f11865824040832f05a20a34858880f02c204bc2d2884c828f0ea413480c501d2136c05c80610056051c39880c3069a072cae88437183a1b040b781891cc20f1c7278c3113ed0626398834d03961b040b7855903da18240c4940e828f09a426d80b900c20314018805d09f203a401585610962051c0b3881f1d4601fc2e281ae828f017427c802b0ac253442c48179118641f4456814724aa491c10891ad1cc10ea626d80b900c203a497383a8875f181c19543a989b602e403086dd04d2031427c80e900561cec25896b110123634a4692e907821204a97968d075e3a8c06d8e671caa145c1ca821f169509a613483a8880b30b442a426981d21cec13443a981d2136c05c806100560e6e9738e4484d303a41a684db017201840e584b12dda215413440c589b602e403080e9018a00ac0a6d2e71b61031626d80b90862018205cc0e9069a15842c1814d09ea00e404f830f018a0174128824728420e6c05c8851076e228c12694f708561c54a41890d103e224c456906d29d90e6e187814d01d20d340628247284213d404f84db013603bc11c839b042a2adc63b439b956e3d02123c4f50ac220a441688ad10462294a76917f2c1253dc21582b307d6190c0afc77710d9031618780e9029a13d404f80c5069a02542c18e07048e002c0af8e08848f0c3c074814d09ea03149738e068473074402e803909ea01bc11395090c1209bc296817908090536074830f029a08e4123960316a257447a0434f89f25a7a123c0e9061e053411c95d1226e381a11cc23f011a160c123823907523bac0af9000848f38041a6839b00c64dcc57688371e7621642668f7d03aa550c9b8414d861e10bc12395d1226e2d440a64247885e03a4187834d16ee0d3c21984f9048d10ceae88e06848f00b4123434f80f203ac1a74431a46e03a2217c30f01d2343c1a68b7709b6026c80086cd1a0642e220ec161030d096612c81792889101e0b9823a85bf1c9416f4383a09a002c78740a18dfe5052023c725069a072c17980472e96028216fc33b02c62152134c0ef09622024975847f06f5091e02e856129ea171428b86710cc20354904918f03a219520e2cc6100dd03a612380e9038a) (ReplayFast.packedGroup 6 0x2ba21edc2c901910f5e1908abe853b0a7485d80af0655073e55981ce853f13ec14f434195fa0d021b2c01106c9072e30381ca87a71cb459b43cb8ab222d21dec4fb128104ee1e5813a876f1ca4b6a416f8cce05ba1d4c5c92d510e2628684fe870715648f9437d8aea19321bdc50d19610d06105851a836301140d8413b87aa04ea0b1c3d707a60d040b1417382e608f21bbc09b1fb50dce1b9805b06163a5a1b9c30906223a321b6c7910f6a1d942d685a90be90d962d7817782ee17921aec42515a50d5e035850f21b50d3e0798edd042e3b3219bc06b05d2143c191432f86a62af2191d37b23660f6a174c7952c350aae03882ab02b90b76169841505b30b4c1e0846f21be116a169c45908ae0fc486f40c980ae15c4a2a883501910b4675e8f991d9d0ad60ed8a9285674fd4a3a8b148557179c278429d8f76103a142c07500fd09ce2bd86950ca20a1403f41bd80e249e2066c1bd000a0332128d2e70135093610e807320b609b2124c99501b106deb36886310c2216483e81b6848f075c31f922110c25992121c06b158908e683e831f28c5085618783071d19079e0f38feb06123fd20f3c30d060e016a0e2c30f1dd20c5c77341af8fd62c6a0d0c5b3030f194c2644183a3ae027a0bdc077133905963008440824b15641da87870fca1872079c21b188d03c62d9940e812344bc58a408d862e016203fcd570e1101b6184901c80c30c2471e401980c25d3c00c402b8616384a00cc06d011a006401684f90056158426d807f01e249f404880f30b12090c04d80fbaa620bd4b5840f1811a00b402e84f900c20a242b084b7105220b4415907d115a03c441188c5210a0db48b7858b06ae2e7a079c07f011a006427c856124fa0744048858b0e1e1b62048c08d005a017427c80610512158425b88c3118e41f445680f110460db4a14407f80da023400c802d00ba13e403082890ac2136c0488829105a20ac4568823118a5094a76916f00fe162c2c485d70d020b24159817907d605940798f0f1af203ec1a6834f05a6026c4398c6110a63e8488b818681f735e4787870f0232160c19494a9071215fc17e88eb0be619cc2dd8687222103ce048801909f2158441488ad011a20ac462858b0e1e53b402e882d104645bc1648681056902963629110812301b400c808d005649f404880a52a62074465040a581220064046927d00da13e4030802b0ac2029478780f3103e22b4a76868101f60e9c08d82f51e1e04642c184db01360e0c0d086c7247903ee6bc8f5d038a21f2079c06d05ea074400c805d09f20234030802b22de1f741648b2110f9029691a806081230064046927d00da136c04880f31dee016c0f181dd03ca026c7c481e71e8d024600c808d24fa074403684f90ac2024441188c70b161c3c185961d203d024600c808d24fa074403684f900c200ac3ee8c2701e63d1c643806e80db006427c808d00da030c04f808d00da05ec0e880c3003200b427c80a5005615842c184db021a03ec428809081f7006403680fb011a06bc7cb808d003213e445194f70b6601b407d817b035e358c0e8802d00c24bf47a6965100dd03ee046802d00c20a2407d825080db006427c808d00c20a242b084db03060d34123806d104222bc428917f2c125094a76809b07d60acc04f816501de0b4c11c812480db00640c1834d011a00b4030828904a201b414881af803213e404688a30856194c387855928265b3a092c77910e501b60468019005a018414484db024a0d3458382510e1e01b445588a3104e21448bf809b05922c82036c06d00320d3412381d1011a00b4030828904a21c3c10a8b07023213e421597430ca6513c0d780ef094a34cc11c917304e60dec16c8c970bfd06be2c184db01360fa4b018f6880db0234583801909b60cec03688ab1146209c428917f01360b24077971280db023410a8b07067615fc00c834d048e0744016806105120944387811909f2158426d94f72e8616cc0d7832f233248f4a2b868100da53b407788b30136209c12641af80320d34123808d160e046426d978305a2325c42a809a824b023410a801909f2160c08f832918b609241ae829d22fe07443f188210c32228cade4019803202947128019014a2f740d74019811a00640618125160e02940798e12851f013cb774019814a160c09282ab069a267400c8365011a018458380ef051d006627a808d014a0184583857f06762fac26d831101b60064387806d01de026c17382dd06ee127c24a93f507b62d94462822f105652e46f44019811a2c1c27a8039014a018426d8ca32a16231445197431bae077c037801901350aae2c182aa85a3018414488c710460edc126c24d2c11091e04680610512091ca1042b5a5a60182155c11f1b850aa60cd964a84930174046803909ea01841448561096e162ca1193e10552230cbc187770f1a0f7c32188ad0492532214ec08d284220b44118ca309ea0184144805d22de0d7412342698a46183a111c7d108b503a697d91588173009c34c40a5817202949f38060817303a4046826901d62c1c052806105ca00acb02801b2a2e54c2052c26900c20b94b95808d01d209a40758b0700c20d340528079005602e41118f5d006a45b2134c0e9014a0184046858304d2222414e81d101e6407c19484f50072235c45192fd1f2d09a60748119011a)) (q (ReplayFast.packedGroup 6 0x13ecaf1402188ce00848248c2715020834b588fd701323e846b0804900823d747cc8e2482a358946b840998c120542046c1f32305008608f808d004202646e184fb02c62fec77193f5118641f4123846b04c642a47698f991d81091e27d93f5118a228ca7c85b3105600248ac83151da60c5c76082471de1058e046811f0042026400c8f1518be34e423381630ab6080c1ee82030ab6006478a826d0e220d1c78e426d9b863bc427d80191e2a158c1608b610ca616cc19b4163823e370c27d80191e2a34e447e823302c61c441368f1c82c70064b788f148133047c010808d02c62fec1588263080e42a4079871104e200646fc8e2b1bd2375c719863f013257c2158c02102c602341388273861636c204cc68f0af613cca298099154d09c627d80570c060bf20b1c2710406156c055808d0042047c00c8d390ac60ac4388827302c60c9401984fb154a53e426385b30ca64abca04924523321864302833d06861f6c16493f706b5058e101855b02c6414a139c08d08ce008413882b10e22080c2ad80ab023e006469c8563058e0cbc01984fb154a53e426385b30ca64abca0492452332186430287db06860b2416793f704e6403a1a1d4950192087c18d92771f590cde223850d08c60f1a197c203023e0d1c71942c7860e401a158c2031a72158c15882c7064a00cc27d81b70582508c16486530b664fdca0491990c32181c302833d2c810c96101855b17d60f72163c01901ae255c71542b1858e5ac415842c78ac600cc27d81b70b16508c16788c30b6641f4957926b1f050ac61a18e0684e3023401088fd04660ac400c82c704e234e4388826d062e3ac2163c0d71c563aa455294f70b6651ec5af427184e20ac6b5880da84e30064138850d15be1aac27d8dd71b6249fc0f2882915324884b5a42719d525ac45af4233ad620ee20dbc033058d00860468467004206dc1198423060e0e1a119c11f00323c542888e450b560c548b48386836f34e408f80191e2a022e03581a5064a09c2010cd39011a047c04583df00422f1c06d855b05da0aec291974b059631e419780f30e2206dc9d08232836f006404d863f036d008604582ed011a0f7c02280190b56550404d8ea9008a0bb4aa082692c4600847b04247870a036a045c467011a34e4234811f01160ac49d08f55088607dc06d80f3065e1c44119c233048e3eb2197c1f701e608d45ab863f150d0ac669c811f0b564e841dc8a870fc60cdc31f821b0a5a0cbc5538c410561022e233808d1a7211a400c809b0c7e0e040db852301160ab20dbc21b041a07dc06d81b71f4d11b631f808288d309c4913838180325abc7544271a74214440d28381088e2d142e396d305c248148b384710c2209c2168c2d101350f7628683dc868f15ec286834725521b1c9509198880f047c5fd826308d10f1e28686b52db65d2c346963686974da41e342298032390205dc1ff0b92066c86185f304de1274ad0408d817602341148fa906963f8408f8f191c5e2fec99290a9106e0e747b2434b84523ea408f8f191fc20c7c9a3883710b257741348f6484530234114826397f60d2a114c3ed011b047c78c8fe1043615c4756893f1f5211b4805808d0c123c647f081f9063e032c41b882b22b23d9407ac407230502ee08f8f1908ea489c1018e2f01763ea4300821f24d620dc42c87411f525ac41e3805922763d9205dc11f08ea080c2ad8d390c1232fc3bd8477201602ec07a822904c6058c97540f58f9e03d4a9744778ab618243bd834288eb0c2c756446d862a3ab2203cc190a56592a0f9c609015e013c0f98c19080d0d2e2ad94108577148c17686630d6d06de2b8860103ae06da11dc2ed155d03d615d80f481331774857823a8117156c02080ab0a4652c404c808b168a516c175834b06ca0b2c325864f0d590f761658663264d058e0b183dc87bf0bb40228357010d0c8e9d0904c85fb37e404d8451077a3f92041c08310790bae2fc846d0bed09b6347857b05fa1434223826d07be1a5c35682eb0ce60c8a238c80b08ea2002236c5a702ed119e236846727460064754974f2d5d11be3bd80da88db34e40e5c50303950d1e347834684e32024975848104e111ae73b8db1264a3912234c0f3046a2aa20e5c5530395119e9d1974f0a523ab21b6c57d296e05742f4864706da033a230c1e115ed0c8e59c876508c20c8a201c3c5034e100a231d0e920ed0cd619a85f880ff14cc03f4461a2ce1fcc404436580460d921dec50d07791176288916888b717542e1835a877b1a3c13686ad0592194c1de427384e60d6a223c50d0326178c2fb4133a2ce202c40492eb02662dea221c1510a720cda220d189150910f60208e9a86db0d2440087b306da0caa19bc50d16722e0ca9585df0d261a343e8880b092e128c19b41cba9ea17149d486610ce2072c06a84eb0ec90d1e34b807e8277126409d92dc85b3559c3f58d9529c22f1c10682d305b21b82160c03309f6366a118c1f70c12156416080bf22be044485f823101a60d1a21dc50d296d10deb128d8a8867156401c942103a21b4cb159580886302ac2ac8d950fd6083429d8ca706b21b4a217c1e324f910961838e80883b006480d4409868a2afa202c2030aba32aa1f5c11907d308141c443e3a012090c7a143e18ae641f467e971085d31434174832287bf177c274432f865e) (ReplayFast.packedGroup 6 0x407c2c1817b031107ce07d811d06c5059e2a98166823b03ec0f980192ba2409207dc0fb023a0b2c15880e51a22156c26a967f1c010ac607d811d0b0605ec15880fb023a36f41658bdf1c4e00ec6f9821b1c4a1cc43ef83cb16b257f435c866b1c0209ec168832d16fe07dc6348325106d0b4616c967e8597047407d82ca857f0afc335836c859736ac712830f2d1e380208ed3a301f607cc08e92db003236b40a8c30f1c05047600c8e2a81f703ec08e862d02a24e8c13142a382f60bf20a8c58302f60bf408e412585464f1c925411d81f6047407281512746156c68884d50032049481741ef81ca4aca0a8c11d01f6160c0bd814f81ca34442be9381065e03942be9405066601c431896250bb6080c25592b104ed047607d858302f604749d180ab0b06006420c9044824b0c347fe411d81f6160c0bd87570ab6054408e8d7d1e2241347af805727de3f640bf8731086218fc1ad9034823b054401d82cb03ee4d3c0a78f0f1d763b748af817f217e0474b8d8124829f07dc9a7814f0c12015c16882d502fe07bc41c882300fa0b240fb934f0c123d5c17a83c685ab3d5c7ae42d183ee18247ab8fd6859700ec0a8834f05963aec7668f991db90b2e2b2805724ea20dc41c883b10b2208c46f82cb269e074416882d524725d1c19b42d59eba321427242d185aa0b8a165c14f0596015c28682d102fe01f416483370e625d2c218817f00ae18fc7cc870d03c23e4a19bd5dd1f410b462b28f5d1e461cc431f96770fda21fa165c0571fae0b8c79782d503b63f240c9c73105b104969f78edd1dd61cc40c9860903ee321c7758ebb1e020494230419385b20c3478041518092082421c9069269e0cdc06d414f806200bc79d40fb81f6053c0a895b70325054607d8151029e460400c862d2e9e2eaa0a7c58301f605ec0a782fd032718b4131414f82a2160c07d817b0326042c0a7809b07be006462a809b0b8a154ca7a8b512e9e145c3308ebd1dda18fc168965105963c0c161956c87bf0064316805716a22bb47b0434784262d1a114c1d524f9054607d81510b0605ec00c8e9f183a42ca0a8c58302f608a48c082df0136171400c8b511ca23e64731965102a108a62c1817b0aa60d1c114809b0032308472080570b8a18fc30184f322b65264728866112a60b2a114c2292baa00646108e6316a2394408b83e082a33a5cba7830d1d0103ee2c1817b07be054407d43b98e6a5a720a8c407003205441dc904509ca3ff4bb88319205d0ee600c8151015a15f41dc904d08cb1434231d4b70847177c1ac8426877315f400c8151015a108c398850d296e177c1ac83b8889f525ca5b44238afa01c420384230032054401682f51fae58fc7d08a850a1a1a4ca5b85e31031108e00c840925ce4112203c5831d4a101c751855900163a7c60e80ad0e62143415f84270b8e0db2204c4b10e7601c4b1092ea81f70f7c2c1817b081203ec2118f111fb2086cac481e303be075481a8f5f1f461724110904c88475d74211444383a23d5a21dc70f2859108e204842308763c043ef95fd06323baa21dc409084610ec6a984e50d9910ee21d81e32aed10ee187968f1f65108e78780db1fae078c55840fb87be4b9c07d440980323a7c60e8ea30e62143498f8e7f061a5a7474a4407a5ce3a8a1efc1f307be5744ba7801917550fb600c8ea887c32a340e88b3287bf0064ae88ea883e7160c0f943dd84be39a2123c795048d0ee69708b3924a10e1607984648703174c5bc435b83c21c321abc5830e1e0132004c5830e1e00221a5c30f1e6d031e2b380c6866b0064716429d881e1ee414e41938e5212c4b76851710121fd43f883350cc2033c0c992b120b61a4487043358e5212c440487f10fea145cb7697370d5a064c3458334868f160c0bd814f8af6140459c87250d1e053c293824c86873b8c3168ee4865f0cbc21d4337861a4002197c57d00e2178c124432590ee59ca17ec57b0a1a0b1e59c96e0856300647108bdf21650456258873b21b20b9c08a8808851f113cafe87310cde0b9c3eb40538e42014a063c5651dfd021e063804505da0d5c04380c6819b180410f80cc818f031c3969227169d09c63298c1484c700648224233918210220d2ccbf00dd058e2ac888a818f01340d2862d0ab21f7c53985230bee17e423888010b4e1fdc3ae888a811711c455d404d804240a4004804d00a70084004902900a63f1419480bb1c260064812901f1a7e350c1388f4d07da017c7c74053a052014c026c04d00324ea48124053a05205ec194901f244e384c101855b1a8a0b2cb58805b00a63d34045825f1f1d022e3a6875f0032409401984fb096a015c2ad80ab0ac6351430492af128616cc81694f928462284452907d07c2231c06386252959014e00c90250186080c2e4834b23320cf2004c02120523a440298fc5003240940458e1300123e3c05d85c50a02484cb2883b8817740a431f832904c6407a045d0291d223f1431f91370652407c49f85ab1f1e3a4400c902500d6090c7a681df152e588c0fc83b880a700848148019204a022c9d480530465022e8148e910ac605ec194901f0186022c70988fd2d62058c7c780bb0dda3d320b1c05b1d2200e40f68163105649fc1dc828f1e99022e00c808b204909c6287860e84db052471d426384364802123c79309dd07ce0bd81ca82c7))))) (q (q (q (ReplayFast.packedGroup 6 0x21407d862d04fe101470a88a507e902ee063808517a22f3407d858301b237bc05d90a91b9a0454279809d0ac618fc41885d7296e017c6dc40bb810a036406380ab17a603ec2c1817b17f6044400c8e0f0afa02ec08ac0d9010a37bc159805a81b302147098085018e080c5e9858302f62cd2063c0851c2602142c180c70032383c6f780fb1b4e00e45e9817b0c5a3854b1f8ddf0c16058a063c0c7010a384a063c0850b06369c5e9817b0032383c1f481cc817713cc23140858b06036404280fb0982031c05d8fc4818f02142c180fb01b2047c01984fb02f6031c1018563009a1c3ca11858b058216cc4618653255e50248cc861920fa1f6c0a49209022a1a3432880131ac10526624926b195d031e042858301f60364260804d00a61c3c2c1811f09f613040638e910b16230c4638329061e41f441188431a8650a208ac0192049036606c8115010a158c00c80fb09f6066439681bd1df2052404d41bd810a045406c858301f6158c0cc811105de016c85590a90fbe13ec0bd81bd0822171c2dd83b514e6143488f880115c22b243db835c837b160c3ef817b034b1044a6f8a73119d06663ef8583006613ec0bd82030c3216cca11870f07b1036607d811501b21cb42c1817b0332026c14f8653082106663ef80ab0b0618b40bd96250afa06042e385bb2ca620041a887590fed06063ef85592c56185206cc7df022a18b42b180fb006613ec10180e322fa3d5c00686190a72181c06c85b324762554a114115810a158c07d84fb033204540c0826d1cd9045656385630ab21f7c65f81811c9638ec08a8e5c830306040e881bc8333021400c80fb09f6066474681a501364fd4462882b284204c40f187eb00b5069600c856303de06947a441ef8ac607fc0c0c03309f61f7c0c086190e1e5b720ccc0ad010a160c316856301f600cc27d817b2c4a15f40388199022618c43ef81ef0b6616ec2e381f3284507be3ef940500e215f42ac862d05f24f2c1244199810a18b42b180fb03de3a4c0cc8f4f034b15643ef81a5037907be04280fb033215f4b1280ad0b0618b42b1803309f605ec3ef81ef0b6616ec2e394232ca607ce1a8870f0eb22aea0f7c5590fbe32fc2b184b528f6474c02d81d1037a39741538e4a837b13ec0c09473284106662c1856301f600cc27d817b03fe15f4b1280ad0ab21f7c7ab940b0a860aac2d9845b2846191c38792f4822b00cc27d926b022e087c41b8a8d2f0252f2042c58302f604542ad8085014b1cd43ef8c910dae58ac53986150c9202920a7c7930e921d5433f86ae810b160c0bd80fb010a04540a780e52152344427d8199013600649f18f61034f57c47d34199810a07bc08ac08501f6160c0bd8115033205f400c87350302308414f86531e4106660be8250830313ecba0417d8e62589408ec559015a143415f8f20822b021407d803309f6160c0bd81150032047475493f5118a20ac451942122b207440f18f6101b64bf45d5411d8b0605ec07d8085023a045209dc25503c2036a08ec29f09f600cc9fa88c5114613142d988c71046194c39d825a822b047404d813b096a0b7c08a80191b0a414c7b08c611f4e1afc0de411585be03bc7548e55022a30b46308e67022e180402e8eb1006612d413a8e848277047404d81ff01de07cc2e4819b0236430c9229613074604ea08ec1810afa01c4b1284fb096a06640d38e771e6656dc542850d1fca1a04349868d296e178c2ef86bf037a0b8c0be83c1044607e41cf811c844712d406d8f9524fe21ec89582370de106f62b18601266a3c1a0d3c1bd0811066617381a71cee17240e38290830306640c08223153508de2d986530e1e41da111c07101de176cb1083c3231a08142be96250abd060673b80ef0301066611181991f720c644c480da833303bc2ed81ff033212ac13b42239cee07ce0778ab6834f172403896250bb658840ff8199078608da0c0c5db095645841159405066601c42be86312c4a416c28681a707fa45cc1618276823b127c111408581f6160c0bd811d030202140f98c95053d07ce9f7855b187e3932042c0fb023a06040f99567010a012c5e39657048a3e64769424589f63ae41598eb2810b559c0f984fb1d8205fc14f93f5118e208c04282931de107ce01d8ee28303047407d84fb00ae07cc301956727de156c122804b269e595c0e882e313ee0b8c3168057096a060479a4245aace4fbc12281c127de015c1718117096a3fdc1818a94848b18b47948aab1e6907ce02b80fb09f6180c08e855b2ace00ec79981f300964d3cb2b824483e703ec08e956700763ccc02b856709f612d40f98fb9052a10ec2c541f3823a00ecab38f3303e60b8c08b8b43152907ce2ad860903ee24d4b2b411d81f613ec04f80fb0b0605ec08e839b1c6e10d414f411d81f6047402b84fb0b0605ec0f9862d05a2180c73c42d180ae13ec3018c0509ca2aac73541f38c0639da08ed2e703e60fb407d811d0a1a12c486c873b10125ac435587cf25d23a7472b923b2a5e0f720f9c6dd07da143425890d90e762024b5886ab0f9e4ba406d8e55247654bc12f8e66823b1c941de40fb823a03ec20e80fb023a0b440f9901f0b0605ec69882d58afa02ac23242d183e603ec08e8583203e0b447fc8fe885a3160c0bd8d31203e0c3402d82cb8e5a10c2158c62d00a507ce08e80fb03e6) (q (ReplayFast.packedGroup 6 0x55946f841498292001a0bac08304064d440a6c00700c20c241838dfe82930c246f0408380c2160c31680cd069a053408980831b6637ec0ba8e1f0fd6052427995ed1b8a24fc6f5822103f217241a28dd9063e077c54741758c5a01840418db3062e0332041c0cd069a160c0a6811300c218b42b285590302368c0be88c3036e22ec6d487eb0c7e020c6ce857d00e24584ac684f10422175c0ba8637049217ecb60417d80c205340c08da302fa03320dbc3090199060618580cc82fb1c448a5414d80c20464316814d17e20fa43168061029a36cc06683171c3d04ce542850d026652da0a6c06102320534102817d17660e220bec14d040a1fac2ac80cd023205f4279837482fb2ca4a5440d99b3e36a46d080d928990536030814d019a0c246d4414d829a0332099c5e32c4a1a4c3968132829b0d3415c40618c5a13ec042801902fa01840db809b03ce05340c0913d178e09fc7b19009115605fc16794ea830305340308085003218b4184903a829b079c03080850aca1c44160865309f600cca1185b315de52a446588e10eee231400c84b503020a249a88209061235540a68f5283cf0184042817d003200cc27d862d096a3aac2b287112952508c46185b306123a5c11083a11cc506de0db862d040600640f38d8b04f9079e101935100320d3401984fb0aca1c4416094230ca616cc57781e6836f006401984fb0c5a3aac2b28711284616cca3d8019069a0dca0a6c3210299060600c834d03cd0186042834d09f6160c0c081ef00c20bbc13f8111080a229438788c72a2101860f7818100c202141a6803309f6160c3168563044604448558245098e194c127858b118641f40db8236849f04643878410848b13ec4528aa5118e4fd41a141a58fbe0692111c56303de00cc27d82030446508c2d991d2846f415c77942238e1e04641ec41ef830201840be8085023218b46198e47154a53e42d9843e82c308343f586d302c22c7a0ebc20504f906060c085630582194c5ac41818e1e04649f6818102c301c42be9625015a0d642d3844e80c305f4042834d006613ec2c1862d096a159438894a908a20b04a1188c51196194c2d9877711c2075c03084170fd62bbc1a2810d17e62fdc19086bf02c258f44468ac30c86168c3d2841e80c3075c042834d0b0601847fc81d7010a114418383091dd101860eb808508a205f403041b7859e0c4c0f78f0906a606da0f7c99906263c220a6c5b50299075e042856509f652a446588e10e2211020d9c113117905f61858084829b053435d888d0dea1bcc3d2864325c905363c5878d0ded033601d80070176021407d858302f607cc6d8814d013e03340cc414d83e637e40a684f3296e05742ef95152c4a1a343e8817c83331f8c0bec4a70e7611c4975414d80724fd4462882b114650848ac81d11bae4bf4bb54149826231fa066c4f30af60b1a01dc0bb000e1f8c86c4007807602ec003808501f613040a480cd01b505262ad81f7269e13040cc80cd8ab607dc9a7860922be072497793eb08f2103c14e874b0eb250fc4cb81ea80770064042803b0c5a38ac2c1803b054602ea01dc019010a00ec6d683111c31017e2dd8162807700ec04280cd00be36a470f80db010a001c30480bb01f6160c0bd817d1b76086c5bf883710560496221942080bf160c0bd80fb010a02ec01d8007019a04940a4810b00be36c40f19421105e20ac43288c50c7e086c8a596350e1e120c55396e725d505266d881e3284220ac46280710afa589439d93f509e652dc0ae85e30d262062092c31117660c340a440cda6a6368a063c32b0d861b14127405f86223672003c03b0176021407d858302f6031c003862d01b618b400c8e2b00be2f04859405f829a08d42ad80ab00be03342b38213024a559c31684b51bae1004ab28aa10d720dea066c62d1b85017e3168df8800f160c0bd80fb010a02ec01d80c7000e37c45ea8bd91bc2112402f8dcf0092082483480da800f001c1f38de8800f05342ad80cd000e0294719400783ae0f9c0038dc2819b36d40668dfa829b156c26a81b3003205341868e02829b03942ad84d5036615f40389161049205d4a5b84f10d3a32440cc40c7803200ec05d808501f6160c0bd814d018e07bc04d8de51b5a24fc6df41ef8c5a36c42bd809f09e60b1a063c5830076053405d808501f605ec0f98db11bf2031c0f78de0818f37e408a8de9284220a46b680c683e7156405240078802084c003414d810a053431680db0c5a0c446d8414d807602ec04280fb0b0605ec00c814d066a026c6f28d6d1b5905360be8db11bf2053471941ef9ada387a0dac21b1702452a003c6bf065a2dfc41b885910ee001c0da41bd89e6545406b414d9ada37a201dc0bb00760532066c401019906661868e06829b02ec0428d5901760214188814c819b18042b186bf065a1f2c41f885f019905262728da4822b07740ec40d99b8e36840ed8d9e818f48846e240bb810a384c04280c70176321c6ef40c7818e021405d8ddf03ee156c07d858301b204545fd80be822b021406380bb1bbe160c06c82308177031c0428bd301f6160c0bd80bb041a045404e814903320e245fd4199810a160c0bd80fb022a02745e980bb07d2384a08ac0bb018e021407d8583029204546f78bfb2be244f46e64149810a031c05d82ef1c2504560428e13018e) (ReplayFast.packedGroup 6 0x3912051c1490ace000400482e5008a1d841f6823b27425d4c0bc8eb11caa0cb431f821b019620ec0aa8865027500260a4823f0002160c0be81fb014602c401c801902b23bf42d590250ace090c7a681df0c7e0024a15415981460524000815902e600042c1817d03f6027c279801905e6059c7b0819f06024dda0b3c0010b0605f40fd809f05e613cc8ac882b118a059a0b9c17d01b6078ca10882b118a00042c181fb013e13cc0c093a102e6452a0acc17d0b0607ec04f93a109e605620c0c0010b0605f40fd809f05e6036c0f19421105623142798167a2961c3c0b340a3829200042c1817d03f6028c77e85670032409431f821b274240b41ab8b810b19028e0a480a300020b6c05183ed02ab055400040a38146000400c8181032203dc121818c8147036c000858302fa07ec25a80cd01460e1c722804101ee4f64769816500aa06a2051c0db0322066400080f7008200649ec845309e605f425a8001200e3e9c179816500aa028a0ccc00101ee010411f858302fa07ec9ec81990a1e08d41a38aa2833300640d3419180020fb4035850f043a056639d8158831b000472a804101ee114a0c0c00107da3d8407b90a8829300042c1817d03f606040a4809f031a064404d819380d60874188819901b506469488000831b052468c8001246e06020a4c181000205240c08001246e39da0c0c0010b06021c7e2417d819a160c17a817d00430d34010417d819a05f4751800100f2160c1cc901f01860064822806b03023f5c287863f0436063480082e526fa5d4c0bc8acd1eb90636066901f031a5d7406d418d819a05f418c8ea2830303340009237203d05f6066817d0002160c1a680871fae0064822843d1e1e11b4191417d819a0004020901f01ee114c131417583be2e3a0b9c70f02b3000417980cd2e4605645a0808a82cf033415641618ab646da0a4c0f70082114c0a4809a80a7014c1bf4155a74206620a6d237010d02a607b81b10151052691b8000826f01548c241338b8e50ba07dc0010b06021c08080010b06485404340e38416059a066d137000102ee087834507ad0186241849b095a0962029c49f2ea100ee461821b0471004e390804c8003000400c8013007641149d180530076000400c80132e9e4112029c03b0032004c5d58ea88077574400080fb0026046400c830703123ff2009c03b0eae004c01d800101f6345c1a68b4e802700ec280855502322d3433695cd001a004c2e585bd048e17f40c6403b800203ec1a6858300c202ec029803b000203ec1a685831ff1014e00080fb00a6046403080bb08be4d442be962501562a14286868d296e178c2ef820906a20e942e381ab0bf102ee00080fb069a309c00080fb0176160c31680cd069a0434388872d046503361858ea48177000407d81192a3e160c316800101f60d340d9862d0265018600080fb023202ec0308219000203342c1862d200603ec388834d1a1e1cb4119811104062cd2066c001060e03ea05dc00101f6046405d82192c4a0b5205dc00101f6046405d95491d4502ee2be9625015a1192030c307061639fa029c34d0b0600ee17a8020800302ec030803b069a160c260800100a638ca05dc061007602ec00c8e2b000238cc5f58be92165024e0728d10810b07dc304819127b100ee042803b00ae159c03084fb000e51da01dc08500c200042c1834d023e00ec78e402383fe430c2e4819b156e013c007815504de4984011847302e500ee2c184c100a5001e1a685830e1e0082000c0610b06001c1a6811f0126370c000846d1bf100060308093019a37a4304803b0ab6001c2c1834d023e00647158dc301c616cc00084f308de2fac63c93870d1a13b429d833d0626381a071c09300c203346f494a7007503360498061000e160c1a6811f1b860c9c2b284b50c024d549a340018e22159416280012845001e00380bb0dba0662049c03b0b0602141a6806101262fec04984fb0b060d3408f801908a23c54b568ee2812713ec01985650e22508ca548583118611442d9834d023e024ca538ed2812712d4600403b812600ec0308583019a0d34388811f01c636746d1821b1f9e3342071c30b019b00640498061019a38aa049c03b00c2160c27d808508a20d3400c8113023e0c2c72096ad1c6d00ee030803b04e611442c1834d023e020e1858e4480c318b40308083066a024c643809300c2020c00c8be302320b2c0308019010637946d680e31ada026a071c019010601840498be303ad024e0038083003201841848e188107038c64385830106038c04982ef026e064c0884137829218b403080e317e20faa071c1490c5a018470f8309000d024e0a480610c5a020c071857d17e215740558119026e37ac04981f50022182411093eb0656102c1f2413782920184316808301c6188c6fd913d1bb204640b0870f2bdd038e003834d0b06020c0718d5b0461038e31680610292387c003857d010637ac0a68e1f1bd6100410180e3026e462c6ec840d056905361fb8dfa829305246438083029205345e3806102ea05f41838ddc82fb1afc19085650c020c1c3e58db7107e4d1a0bac193017505360a48c870106052417780e5017646ec5e3913d0aca018425a86bf060e37b46ee95651b9505260ba8007069a020c2c1823102ea001c2b2808300c212d40a6935104121afc0a483091b9e))) (q (ReplayFast.packedGroup 6 0x594158825100a6019c123828d0231019e91b824e80a709145ed852301ee010439282f300ce06a402980a8829f05940a7827286fb0c2c11b414f8026053c1bd923704ee0a3413a414f829e05962a6851f2269053e0b2801280d3045c0e994a480cf0d340bd872505e6148c0d4814f219201a4033915682cb12d41bd82ab04e609dc07b87612a363444031827d02ca07ba1bdd0e7274209fa0abc1e102ad0dd683f9036808f011c0434373810e0602142c74f253901fe3918cdd0a6615dc3478285102501d608487230aee1a3c409964900ea01fa0b2c16500b10db625a8ff686cb02bc304832a855b0ab40f3893f04650d8e39b94e086bb1cdc084435b9f5a24fc826425d8a9a52120ecc22d03b209721acc031005e39221abc30b044509e629091c6811b023413c939086a70c3c13e434fa6e208720a3c887028e2f5a065d07901950d1e1858e0c80431c3c0104343813e13ccb7540f583e203d219ecb9708610cd656b8334866f154c1c0401f803e0d92067cb45019d0936392824c866b156c1be43338a621652194c211230603ca192c1050202059a191c31900b10c0e367859c85f703fc68842f983ee016416c846085bf00c402b82cf26510b662ad83b50f021e1cb2742d58a2a19b4268406d840a1facb824001800201b2168c00115c50b2e0008870858f00043d342c5800222a2161c00117c90b060009054857f00045f342b58002364a02cc00100b10ace0008c22855b000475742ab80023ab2153c0011fc50a8e0008dae853f000473a429d8002399214ac0011b310a4e0008cf28523000462c427f800238ba13ec001201509de000904e84eb00047f0427380023d92137c001205109b6000901c84c70004815425b800234f212cc0011c450956000904884a30004821424f80023f52124c0011e19091e0008f5a848b00046ba424380023d9a120c0011ba908ee0008e5284730004798423780023d2a119c001209508c60008e30844700047e1421d80023e7a10cc0011e4907e60008ed083df00047d441e780023eaa0ebc0011f0106de0008de6836b00047d241b380023e320d8c00120a1069e0008e28834b0004802419980023a9a0c9c001204506460008d80831b00046fb4181800238420bec0011ffd05d60008fec82e70004702416780023eda0acc0011e7d05260008e828277000480641378002345208cc0011d4103ee0008e8e819b000461240bb80023afa052c0011e35028e0008ee081370004777406b8002315a030c0011b8100ee0008e428053000478c401980023bea004c2e50481001e00080871f85000600080070c5a00640048437026d00260008029000e18b463181368003000400480650a4604ec030830b0032000400480eb0075002600080a300120524035400980c202c42c180010146021c087802900121174bb4406b80c2006411f80b10052160c003862d1df21c4439680ba80c3026c030806a81370004003806b0aba47740148001000e01ac87a80191df2010421c83091e0501ae0008523014a026c003811900d6091c2be80ad08c5026e2c1800101360d3404380a50052043c22e83071c71029604d8019000e04640c484248137001c08c8001013602b40758c1100323a342be84231705026e0038559005204640528e3a8053000401482ed05f6001a014c0cd013600a418a80070c5a349409b40cd8136028c003862d1a9604da014c0070ab2030c00c802901360334000806b0a1e091c387811907e503362c180070e1e04643168eab1b16160405581a501f6109a04dc0290e221c3c04d80c3000e04642c1862d014614f43ef841114e6033403081a50b0203ee2dd8358819b001c01480a30fbe1c3c53981190822026c11f80c30b06043c31f821b154e4c2c11a880b03f2479201dcd37026d00a607d80a3013608fc2b380c30b0600ec058810f02b2033401c83150032001c316800100520f8a066c09b014603ec01d8159000e18b4066831520050566061823f0b0602c408780190ace001c3168001204e090c10d914b02ea3d3a01dc1590076026a0acc0fb01460064003862d204e018474941558fd61cc421940fb836a026e00080fb0136052603585110277091c09bc0070232017c21f40a3800e04640f940618002001c2ae806b0a22091c08c83ef087d00260008583029a026a003c0010b0605f40fd8009069a021c00c80a3016216ac0038f1508ba0182051c061026e2f1c05180da826f01842c1800100120d34043817d026e0fb2051c309001101860008583019a001c1c383070011001e0308009000e002401dc03b22950186004858300020d340438a86801305f40308001001205242c18019204a08fc05181378b561172051c00100c20064812806b0012028cb028f4c814700240518bc701b5028e000858302fa07ec0308efd02920064812821b0c7e002402281e104764e840bc902d04aa4d8c5bf40618002002402281490b0605f40fd811905ca028c01c809f160e13cc09b8c5f1e2a08ecba981790ac63b0431f885d22b2077c769882f2856219438780610576182ca469559101504de00080a3032604dc2b380010b0605f40fd80a3013e13cc5838149007200241728f61033e58141808055047e13349bb92831f4e084c9b741378292028c00480010c7e086c57681371599028e00480010b0605f40fd80a30ec2) (q (ReplayFast.packedGroup 6 0x30c01181fd020e0a0418b8e14802f02c4061806d0206005c00e8103002e15d428591c681d304cc3b24067abfe0d74632401dae7e007201ac7372d39005e08180e9002e0a248f8830b00cd005e03680c3016200d403c80e90212005c081851d0b3a1cbc7e283151f7103a6074801700da050c0748035002e01b406183910216574468c410b802e01b40df40e9806a005c081806d018647c428e931f1fba0e447eb40678206153401a8079002e01b405880c319b233547e081091f7e147427b8b3d029d00d60368017006a37e400b80350206019c39b806d178a2f0cb4e935280cf01b41574035806a005c036804700ce03a489b810b02560c2c0b28ce2825701b416b410b80da0c2c7e240e986163f1a033c24b020500d600b810300da00d430f87371fb900d6036816b002f06a4081801715da018c8f8913702a1005e1468013006a005c081904704960a147104035808e005c0818067006a03a4085904523e25aba085c01700ce00d4074810300da02c406189b10a9a042c2e28513226e14e4268810906061852074c32701d100d6033812b002e040c01a904726e23e8c18b825d206904ae081806d0162030c10e406782c6018c00b810300da04ac05880c300ce087689b890282c7005c081806d0162030c80d85c504ce409200bd159105241f400b81630982004c146821d204d005e081824b0206005c39b8b3f09e60b3680a853b0795005e8ac882920fa0a3400b42678e66537c29c805282c70c7c1ba915882070c2c081804700da02c40bd8267054e0a548ac882920fa0b3492a81b1055a182c0b182c0859b011c133806d04360a9a133c06d059a088c162806d0206093c25a86bf04ce0b8c1878167051e09d2166d159105241f410e4285865a15cc5cd9266848b0c3c0b34103aba2040a10ec32d206d040e28b830f043901b6081824500b201b428b830f035e0872122c103082e0b1210ed21304f901b610e8103008e01b4122873b09624bac40486ed08f61204a9781ee848b040c119c30b04dd089664382c4843b089403692e30206087441b882b24fe0f4c02c421d820601b43768bff04390896081804705820894414907d00da15c482b92e704c50896081862d044a016493f831904664b6c09d4225820601b464381af00de5084376821c829b153c865872f0cde23ea081c1030a9a32fc3ef830b020657540a696cb203d0536185854d0206503c2d981ed0c1201b4b65814d09ee21ec0f2818faafe016a0a6c1030c1207b4112854d281e16ec65285e52d96011c0c782112a5e4ba40a682b6831f15c40369125029b05948124103861601bc03686ed008e1474081814d25fe50820a6c51d00da1bb4b758f8f2ba23e22081d6eb1f2101b60a68c8100da09140a6818f05721cdc0814281808e387a036c06d029a5b2c1a3424d820e1cdca19424587a6063a0a6c14d031e01b4ae88258831f063c036827f226e09520ddd1370465063e0368c811c4a144c18596eb1c2505de0238e3280db05dc036818f2d9609fa0c7c0c300da063c04f41a78e6e53920c7c4f3047e01b41a68b7702ee5b2c39882bf263e5a74191817280db0c2c0c7806d02cb01bc0f282cc80db063c185837302ca15cc25a942110521afc188884100b617ec036418f8616384c0bbd237003505961858165246e32041b941658616130400980c304620d0c70a40af8582002c13b407f854e002c1bb4047802621a40b2862d03de02bc009804700fe2d44139407f84fe1bb403f416580265754057c01310d202ba085c5130a9644dc0848596815f004c5a880af0c5a09d2076c1d5224902be057810b0c5a09cc10d85710026077c576912500c603b40d3410ba26e004a057c0130c5a01fe9d182aa80eb1fac2194013818601d4057807f002502be085801300ea063c061807f8a0e059403f4075815e01d40dd801302ee030c05881090216141c12241bb802601d4085872b18c901d60c7801302ee02bc0dd80c3016201d2122c7270b3906ee0c78013069a02542bd85071672093419c917919b9063e009850d00260ac42bd8b39069a02548594177a742004a085c62d04a9035e7c7893f1f89004e3908012808749840c78ac08037320404340138c5a02a40094017a64a38aa009c04d04aa02bc061809f01ae02bc061809f09e6042c00982f32ce2006c0cf801700865c8cb7182850c8e19fc0bb85cf0be9042e05780c3021648dc12a80d7013d042e057801304aa030c04f80d701860b9c04f84f32e96042c01c81bb2c0a015426681f1816203cc168936e8377030c2b68f1282170b9c1a6817b01620e9c9ee95170ca6006c140960502160de419c915d28a2531c0e885b3182903de090804f03e20e9c07a80c1066502be31680af2ace004a057c0a90555014e2a69144802718b402980131eba06ec12a80f71d4635e46bb86ed015e3e8207bc2550aee03da0ddc01304aa15dc7ae82f500a64aac07bcfd7005e0bd412a80f706d106a602b8aec802702a402980790186004c15582b11a72027c17e80d68027014c139801305620ec40dd825f03dd004e69c803300f209d41b480d700260bf413741658e5653920a7d6cf173d02f62bb814e80270d3400940af8a9a15dc0578cbf281e0d941a480bc80a7014c054827e829f1cac04f80f789e653c2054c5772325014e1bd814f00a5019e5768f4680a7) (ReplayFast.packedGroup 6 0x15c0218adb1f41003e02b830b0046005c00796cb1e99003e1858043004600d40078573002e016c78f8f2b043644940e881e30a9a18240c7405b861e015c0118035002e030c7a091f11eba0e44b9f8f6080af5744011805b018201d456d80750616008c01a800f0ae6005c06180571e564c9410d8837224a321c41588a300cd015e2a7801700ae13dcbbe8f4880af08fc00b8c7b016615cc02b88a301e253da02bc02d00ae005c41088371759030602d802301862cac011873700b601d42a78035001e15cc00b80c301e64c9410d8837224a20ac45181d101ee019c09080c080cf078c2a780b10c12019c48284f71ea503de02d80751896008a079c02300b601d40798adb002e0c3c1478f2881e7005c07983111e5903ce02d8075004600d400792ff02421cdc2a7802d018602d40e880c181e6068c06040f38a76150c1b540c18a9e1b5c9778539219501d60118043006a003c2b9807501821cdc07980c3165503ce01682e301e60e14892883703a243bc4518afb0a86041a060c2b900eb0c2c0118043002e01d478f81fd002e3c7c05880c3021204ba03ac0230e6e00d40168075034e09340c584f306360f6a03ac0230e6e00d41c288371056228c03a405b8616010c011801700b63e2465c8f230e6e0d041888f9280b700d4016800f0182016a07ad2eb06de4eba060c30b0046005c05880c303a204940a180c1051e3d1a060c121009e0e9c15480c101ea14e459e835d01ed050e0118adb002e0c3c79d4125802e5d9c076cadb0045010e02180ed0571041e2a786d50ca6132c21585b309e649142ca40ed8086008c01a805724d620dc41588a301da12d4a5c94211fee077435c80db0a9e1cdc36a8653085613cc27b81a72e7e3f2a076c035043e008c09295c30086003c2b980c3020e0c440768fc8824b010c0d68023006a030c0928235035a02c4107801724d620dc41581431e5a52e47a885130b8a4914ae34143a4d620dc42c8601043e07740dc84290842106c5888b0521fa2c22092d6cb0045010e01a800f25fe008c02196cb1312008c021834d002e04945bb8c6f061e3ca48f88f2f28420744799930906c5049611480348087010c092412f84162bec28e8b3c824b030c05881092e6a008a021c043173a008c00b851d021604361858f4c8087008c058804303fa07a2021c0170086147408583151e81042e10287eb04ae432a021c0170695008e00b80b10186042c097810d0046010c55b814e80870494011831900b202c4061812f021a010c00b82350286053e18a82368287082c1168356804702c4061812f021a04940858043002e05640ba8023062e08d40b38059041608b2097c10b025e0b1400b898902b104be01a812524d620dc451882b043e042c007834d02f615cc892831903a2075402c812f0b8a154c1a987eb035e18741498664825f005c1a98155048e07f412741258216010c08ac30f03ad042e021803500ae003c00b810b043209cc35f92db06da091a085c0430b92045408581ee822b172401a802d00ae49ac41c8823062201648d3817900fa0b240e3410b858a02362ac820b025e1fac14c405ba5fe02d2021c035001e15cc061805b011a17241948043009e042c110835282170164892831903c6059a046c05b006a005c11c9325106e20ac1398017011a091c2e292ed04420c8c0ac408d8c12049202dc05b044a01b600b827280b707b43049391023635a460c844511cd00d601a805b04fe005c120831103fa016202dc035001e09fc35f832d002e0904061818d206e0c3c41b817310ee4bdc12c893f011a06da01ac10b00b600d403681151bf200d4bbe8df4822b042c01a80c3022a0c2c0838e0e822b042c061977d0616041c709410b806a005c6eb8dd30a0e042c6e481a706163732085c0b1018608fc033406d927e08fc05880c315b615346f294ef2b825cca02dc035002e016c6eb977d1ba5016e01a95c31c4a5df47104035802e00d402d8e252b86375a02dc05b006a005c6eb8df9127e2b6c6f4405b806a5b2c0154035806a5b2c1e982b8806b01b401a88371056016c05880c302160424a1081d10186172456d8619046a04543f581d91be1042e01a805b0186027c27990cb0a72534a01ac06d106e216402d803517be042c6f981430e6e2b6c1a08de3162a385a0a1c10b0162030c095c1090661042e02d81038a3a1aaa036d3cd001d016e01a8063002e37441858dcd00b64d84b658dc880b7005c1858dcd0e6e2ef45dd883710565b2ca10969d22a100d600b95c31346372c01a83151b9900d600b95c3177a2eecb7d400f808e01b401a800f0622413481a80158fd60ea2007c04700da00d42e4800f002a0b0400ec33f058900562e480b101860a9c1568043009e0b2a007c54d003a011c036803515b61724081810b03fe003c922801506220c3c1858ff1205a04bc02d410b81860074023806d006a040c1a2857115b612d4058823501e60e140849125107e2a7c0e88afb0bf62eba081c5710a9a2b6c2e480c3020644940e89571248a186400a8107021624fc0ee8fd10fd63f92085c2e3061e0c447c2835b025e3e6a083c1070045040e108832903fe30ba01ac01706163d3c1218c9d19360c447b480351eb101b60238b51002e1714aaf8f68803b011c11880171bb2570c713801d1bf624fc56d8dea803b08c400b8dd902ee)))) (q (q (ReplayFast.packedGroup 6 0x11600a91c100130054009800900a6011c28e80672d961cf4b9f861f1cee3aa46d8946d26c220e402288231d46570c2e28e5502fe3fec164977920724eba033c00900a6012c7484053802a014cb65806700a6030c3f481f280cf005428e801500a61cdc0d390150a7214ec6ca80670b92083c7ab4067802a014c39b83972029014e00a854f00a6019c10287eb0c3614e4047406780ce00540298c81008e004c14480090186031403495d12efa01b419380d916021c0418984f71d2d01b60048e9d1b660f7472b406980a600542a78bc880cf00540298c81008e00247498da70e5e1474ae8977d1d163a3402293cc80a7030c029801480970c1c00940158026002400a82ab0012012c18380fa8097008c00480cd05660ee200ac013002a012c2ae8289061a01643f5913d190e186c30382dd2935012e1068022808305ec0f94015808e004c160827b065a1afc020804b106e21dc183830d060a09bc02c83ff0762559c21c820d04ea09cc00893eb002a07ba025c04104fe011c97182c08083004c020843900470c3402c4015959e09fa009c0150026056c011827500120aac5e38059008e0b042b9804b065a559cb2b827303de100410980cb00d1008e00980150012056c09a82aa8027005400b8013004653ec2a880672ef64092033ca81178e008a009c0232a46008ca7d80131c2642d428e8df92ace375c0bb92591076219441b8859178e036c0f0848717d6136c02580ab043645541298de902f231e414182ea80271ce48f8802329f642d45e380db00261474033883b10ca011480f8fd70436121c0318f5d075a528a031c20926f1011641c88b100c615b427b84e3256e1a042eb804480cf4c948428fc5064e3f92022c033106e20e4451882326ba02040bc80748047002400b91f11d460114748973f1d521474b65873d0c3e39dc6d8803309ee4c9403383ab107239540bc88b100465182022c01700121534022977b1d51011600b800923e23a8c1a680471d62136c28e92591072208c45880251b622d5467b92b6804b5cd439c911b0a3a01141768269057600949d780b907aa0f3c180817125d609744d240378ebe1d343338906802b002400a814904fa00dc101922702e6559c0ac806d24a6075a036c55b04be045c02c8a950fd60ffc30d82d3293500de023813b001205240b3803702ea427c41b885900da04fc0ac406d82ce57740e081d6806f04dc00483e70291005600480371d0a0054735806d0e6e187c6328da51d024c9441c88231162574428e8e7f00ce2d5495b8e4902f23382036c0150186014e3ef873303d6014a00ac00901865b2c73d806d002a0312036c009190236941ac8e49008e3a1c2b88c0d18124a2441c88b12ba21474397977d021639fc7408e7d09ee0d9c12f889f0d02396c16486b103da4c2a01bd1c1006e01b4ae58fb880db470401b8047201e3fbc84f883710b201b47038cbb006a3e0caee8f4080db470401b8047201e3fbc84f883710b201b47a082090e724de2036cccb2002347caee80671f060cd48034037ab9e004c01b9003066203f407c8fbb1c1201b4bbe900880db4c9441c88b11046019c5aa92b71e8605e4044403780da021c01b8fae810f01b40398573064e0cc407e8fb31bda00cc944883710721474397977d1146208c4588fb516aa0d9c95b84f702f21a042eb80c900eb17c416485b3030e1ac2036c06d00e703e4145406d80da01cc03a95671e6d01d684f8837114604fc63a8c731b9600ccbbe87331e7a104421f84f7034101ce7f48f3b227a0eea036c06d1fd2427c41b88590fbe57740b08f7c80db01b40399325106e2164bbe95dd03823dfa039cdfd1796380c84f8335106e0e746ee406d8436019c92a883710b257740e08ddc80cf00f427b836880b71ce435a405582fe04f201bc0fd0661009639c96e28047175c95b401b878a0f4403982e8802f14740a6400f9346144cbbe8733003619b4b5f82d50d5a16f415e840305ed00260078055002e011c004824300464fcc02a8047001206ec02a80470012008c0129237054d009601c804700aa00240d8801704864dc426681e68013015402d80090c420b12004c02300b64fcc033802300aa016c00484cd226e15cc0368037004a021c1bb4025a26e016c266806700da00dc2b980550046030c03a809f09e6021c0da82f30426075401240878046015400484cd00c60bcc0ce820b03e101d689b805b099a019c036803700aa0d3c128406d80aa008c192817d034a24640eb406780b6067cb628022801304040048ab680b7015400b9137048e008c02d8219127e08e4b8482c480b7016c02a822480b701b402ac24b0047008c02a801706160d2a011c02300aa0c2c02bc30f02e9010e0a59593286e1b4a011c0550036010c01180570e5e016c26080130616019c414907d24aa4f3410d8fc680cf5bdca10405b816208541858fea80af5df40214055802e01541be80430cde0bb4aa840558616073406e80438086133400d830b01ae008a021c017021900d628f860e80470c2c06180230162021c0878571002e001c11b826d0436029c848836102ea01540e880d08047320418580232b86407c05880c30b92099a011c017226e3d1a007c023001e015c1858043006a2b6c7c74035818600d402b805b0722010c01180672e7e3e9a033c0ed001d016e011800f2b86) (q (ReplayFast.packedGroup 6 0x5403c854d00860114084873d29e214ec9638062808b5cd401d404380761534021977b01ed010e01d801523e2030c019805d09ee4fa401d802f8a9a5cd488c977904ca491200ac087002a0c1c0684015802a014c0ac401580ae00ec02180c32b86144c017823f0e7a0154add8045002a5de4b00920e80af018c0218d5f0185015601d804310d2030a021c063008601a40f94053ad9600ea021c0430c5a018a021c063005e03dc029803b1902035c27b872f010e034401d8c8101ae0b3c01780f700ba036428e810b229e03e40628043103e0584456839512122d6c5c986e717462dd2029c03b0a3a018c39780390152009406c4039920600ea017c03b0aea14248658062804700bc02c8123007e015c03280ad0072038409c802303f6081c0fa80010a3216f4952960d191246e41708287032a04a404b4039824604cc091803f007200bc02c8c8703f500e60298123007e03ac02b823f226e17240008055007201f407d8111860e052203ec123226e000402b85c90b6600fc075830b036605d411b81172bba216c42388a502820a5c2654053824600fc03e812304c2000408880570b6600bc02c8621190e014c09d887b182a13cc329835e8277048c01780590c42321c02980570b8e16ec1308001007e0d542d98271120d0446091803f06aa015c0178059019a04442dd85c70cde241a088c111024504ce89b8000824709fc05dc02f00b202ec3f58123053605ca091c307030102ee15f802f00b20b0c1dc4037806e051c091867906a100be186802f02e602ec0c0968f04fd02ee0178061017600041a6811f061a05cc1618188817700bc186974f02e500be186802f0175019eb128190805f019c01f80eb005d044601f807d80ae07ec03e40bb807e03ac184817480fb1714000402f86220c2407d4023807e155ca5880010aba07ea001c0010176000c017803b03be5084414907b004601f4191402f817600bc0f081d300b20264083402f8002000c144803f00c202ec0bf802f03ee182403e805905f20b641ca965b03560fe41fd8b23090e00647ab81330e764abc2f696d280fb321c014402f8002000c01f80610176041c017885b108e323402c820d046a085c545803f2eba0442017d5dd0175000e04480bb000600bc5e396590176041c08b805902ae00fc030817f2bba216c83d884710c2324c2169654805f16cc01d81df284220a483d8029272a008e08381170385001631680288007022401f80610006596442b81068007022401f806102fe00f401d81df2842305441686531046211c0178003000a0e4c03e82c905490006011817d02c6046409d8bc70ab6016426a80008047008c183826c8047008c0b2830f02310596049813a82c70954185826d17b607ca004c00918b905860048e3482b3002471b41558012370a0a8c0091b89053e0048290829b002478a414b80123c3a0a1c0091df904fe0048ee2827b0024624413b8012092209ac00918a104be0048ec0824b002461a412180123c5a087c0091e1104360048ed4820f00240fc4105801230e2080c0091d8d03e60048e3c81ef002472040f580123af2079c00918a503c60048ee681db002477440dd80123ad206dc0091db903660048e4681af00246ce40d1801238ea065c00917f103260048ed28187002471f40c180123b0a05dc009017502e60048efe8167002477240a580120292051c0090145029e0048f10813700246de408f80123b7a046c0091e390226004809a810f002471c408580123bca041c0091de102060048ed680eb0024626406d8012318a035c00900d5018600480608077002401d406980122fd2014c00900510066004801880af44dc01f806900da44dc01f80eb00ea001c13680fb04c612d40fd86bf0ade020411081b32aca08dc0468056810301d401f80eb00da0b1407d4075861601b489b8119007e07ec06682b3087d01b601f806d027207ea036d137007e04e412a406981d60ac2033d687007d015602a829f00de08e202ac053053a074c11d405380de075410c403f801200fc00c805306120162029c03f05b6002400c830b007500fe00480291abe0024029809b007e0c3c01d405380120924004802905ca00fc01d87310cde060a01fc00921ea00a201cc039007e052201ac1e7001606d2017c02f00a900962a685950b3a041401a80530049018e0048e4480a700242ce80f9010500d629d87df0a4900965ae80350fda1b74b9a873901f220043f18024806b1b7401a8cbb04ba00960048e3b04f215d401281c4806b32040048ec91db215bc00491371dee085c30080351d6e00f4aee885b10b2211c46e863d0bae17bc2fb85b302f24d92025c8b7003e17ca023c73f18ca092c2a6851d2d965bcc88c8045002a5de42fb85bb29ad01161e883d501e900560d594db07864eba009c7391011002600a80090026018c2c880318fbe07aa009c015066200260048ca50029002600a80450012004c02590251c2603e4640951b21523f147c782011e99004e022801300620c1c8124031802600c400a800919960114023901f09ee018c29c80531e9a0da47e280092b960052031c009155a0052029c20915f5011e00a80091996004c28e804705be2c0427b82f50b3a018c07e8f5d02fe3f5a023c013059e15b40188009002a332c023904d09ee4e4ca4a8fe50422087c07e80851f59) (ReplayFast.packedGroup 6 0x164186827c803b000c0058034803700143fb87b3075d005e1a6800d019a05ec1dc84e500b20c340a44015802e000a005c003002a002c077822703da4a2a00ac00301ca024c9f1400b8c12003c00a8001066e000c00285c5069a05ec07581cb0e76145c00585ef0bf205b40d583c3078212b41788cf9101243842bf80a0802b00740078275002a009200cc01d0555005600180eb002600cc00e800f00361f8c02c87db0f9e0d340bd81e3016a20a4456873b001600ac00a8029003219f427985d704ee15a4a12402b8006182c9278a848033000c3ed87cf0fc618241a6800f02f615fc19d80190052049c0158691215a202437f83650c264bba015c3b7265500a6001876523621a2c91e401b8e76003c1a6817b001600a4001857d150a42cc349801b08e25c92014c00f0c1200ac000801d005209d2015c5c50aa61852014c003001e00a400e80eb0026009413995f504ed00a62e496b2804b007400782aa803b0d3400780408033000c1e283d1045e2d92005c00300ce002c1b88294802f019c0058294802b02bc001400fae7a000a002c0ad000700140018103000a09a400180050b92147406a8009087e000c00780130a3a02c400295c30296471c39c859d0aea04241c8814c801f001400185c90a9a005410492452231001600280030b8a557c8f880830006332c1878014800b003c00180050e6e006400e8057002e13dc30f8012802f005c04f8014803b015400140058032003c0028003003a0054a7d82fb02a6020a00ec01d00060094047824b0722014a012c09f09e65bac0014019801e001401d8002801f0014007800300320054ae5813e80330c2c0a1400f8072000a002c003047e003c00c8005025e005c09540058006147c002804501810066001824b00260064007801d01ea13dc001809f23820052007c00f0032000c01285770e5602f48ca80ff00290096007804700050076b9f8002801f007400180190a9a0094bbd80030152004c001823f001e240c001803d029a017427b94031042207c28e8859114622b4aee890901921a0495785b300561322012c01d0049009e1068a80804b0014001851f008a023200ec019003a000c012851f0061009600b8003047e04aa00ec017002a000c39b8c650c3e015cafa80128033000c0548003029608fc00c872f0a3a011c01740198296000c28f862d014e1ccc01240058152000e014800300d6053c02f40038052000c013801d0029000e001805900b65d7400c4003800a029401380150006041c05181e3007e00b435f8061a38a44ca001c0290c12534c2ac95d10005016e013830b002900c62a687330062165202bc0f303e5015639b8c6480775b2c06d400f801e005400b808c801f003c05c80a500da023439b803b014e065c0428319104a043a01dc03b0149003e00780a501620d34481400f814a0d34046803b001e029a01dc08d00265df4090873309ee5d02015c73923d1004e0158013054615348ff80148057015401d802a80ab014cb9e812280a7055401dc0bb00731cbc28e82cc8027004c01d805301ce15e401c95eb1c25014e006827e80731cf4273803a802700ec00980e70245004e01d90a700260d3401c92df023d004e058801329ba003201fc03f00c1010e11982aa8077005c0aa403984b215348ff809a805f153c835859d002e0422009c01701ad00462bc91ce80130e3c68e800900ee02dc04a973d026900261c780090af24642004c011069a0f243ae87f7071e0efc009808b09661f84004401187921d743fb838f0ec60f341c582ff0236319422a8105047a04942f2807503b604b45b38012801b056c006802f007200440f94039861a05d2017c309001900461868136801b00343ac874b0eba1d6c3a980170aba02ac30387d306a215e402c820d0c35003600b855d015600e402c913d08720bbc5e3820d0fd6004400685390a7650fc01782dc801b00e402c8439001a005c1068bc7227a026402c87eb00761b2c021845908ae1e1c1f883b28087562c20a847901bd00ee02c87eb05b900e66668016805f0cac06981c8802f18b400b8055021e00bc9a88042805f015401c8017005e014c07f80fd0166043c05c8487007605440bf8c8303ee043202ac017005e014c07e80b30076054401c820d0fd600bc6258619021a16cc42b4053802e014c177810e80a7005c8558043861a021201dc01700e600ba01cc62d002e559c060402f8c5a029200bc0272382009c36e8345002e559c01d8039005e112c06e820d1896020411a810103a62c0a017c307005d00ee017801706120c1c0764039864200ba00bc017004d00be013802f002e03c2017c0270e5e113409e833c804f00a42ae802727de559c92b8002804f00a400c8027060e0222013c03f1ff1000e00180a2802b00ec28e801523e2030c2a6805301ae00cc01796cb2e7e1cf40ac80f729e2017427b8539004e478c30a81610b664afca01402780760054017851d0e7a446cb9f80a900860b24034804700b65afc3e7804f26f24ebc32380cf028a009a017c03b00a6010c1648069007200bc02a851d2e6a016cb5f87cf04d6191c067405580761534b9a91190a72440a017c0530072010c01d82c900d2032c28e873900b65afc017880b0f9e191c888405380a600ea021c03b0086035c029c52101520364022c7390049010e01d851d0076))) (q (q (ReplayFast.packedGroup 5 0x11a00ac01900420e340328061009201149c8801480430084015800311a5010e03c804500ad0066010870f0056000c023850d0d261a3402d85df0bc60a8400c402d888e16fc349868d0033459c00c402b805600b40148031801a0154033402d805a4c5401693e700560442016c00100aa00acab380cd0566234a015c30b00560c3c018402b805618b402a8b51000100ae015804300462d44000805509ee00b418b80590fd604c4410831c805b00ac5a8800100aa010c01184f7051200b401e804b12121a04341868502de013c4168823114a45fc5aa9293085606140af404f8076008ca5c842f006a073c02c404b8056010c01188af116620ac41394b9085e2d5401a971d00b100ae015804f09b617240cd804a8057136c5a8807700aa15640ff85c90336387430b802b2c6101de03980758092104a039c163023101c602a8254808701c414f824500864f9c00040718086019e98a800080870154021800d053d010e1858036802f005c88c400380ce000a005c00b0085001e005800680db002cac68002809b002c026406b80160272002c005070501a600582c680cb001456a406382ba000a030c8d50005017e318800280bb47b4001405ba96e000a02bc00b2bda000a02ac0030016047a029d6970005011e5428002808b002c0894041801609ba01fc00b04d900f600582628077002c12d4039801608da01bc00b044500d600581b28067002c0c94031801605d2017c227000500ae11580028053002c07d402581ce000a00ec57d0005005e2bc8002802301c4001400f8022000a005c00b2d96002c97380030e76007400580ef002e09f41738d330589002e001800b001e0a4c1a6800904ea18b4398811d00fd00660b4880a802b0cbc001400b801e0064005801503ce18b40f74019801e0064015805880335dc4001801703aa03ac0078019042e1804012802904e600ac02c802f000206f4001801701d6004c8ba884b225500be0018005001e0064012802904e600ac02c82b50afe0d3400480e28057000c00b80eb0026024421740298c02085c8988016804b003c13e801d861e005a00cc015001e0b0200ac00f0016007400a8019004a07ba00cc66d16f90056001800f002e03ac009802d0016005400c81ee802b003c36e834d0012007400080290006001400b857d002a03ac009802d0162002ca5c9159016a08641688037022900a600780010dba005400e8829000a000c2b784b50afa0d3400486bf108217ec2ac80c6804b000c0128016803b000c00b800f0dba0074012c0eb002600b400cc6bf03aa0182004c00902f5005e001973d000600640728587002e006400180e51a22) (ReplayFast.packedGroup 3 0x321c15b81e500b10016002800f00825744002c03f0007153400b4001805600040188199061600ca000c01500020154001800d0009000e286805b0bc6177c023868d002a000402a8011003a00ac001801300ca59c481886a102d211c2002c005002a000402a862d0a1a010a00ac005002a004400e802b0006140c028806300c21a4c282931524f6004c022869f0d36017c55a8adf22ba01ec5444005a49201d4002805500e500160ff801d0056000c023811b1ad2172434691990716001200ac015004200fc02a870f003200240158003008e00b4b4c40218e1e4e140264019802a00dc011807900aa18b4006804500da)) (q (ReplayFast.packedGroup 2 0x42a88027017d000e001800a8003000c00080790046001a000c009000a01540068029000200e40379421000a015400480350c5a00f425a88d88013003c00280550ab200741b286c50d86182401d80090c1603a2007c013000a015400680290c5a000401c806b00664ed401b802f00ba014c0f692e9003e) (ReplayFast.packedGroup 1 0x10e5a156431687df08e220040f5801a8003000c0008071254a01a2000c003004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43028 : (runProg 6 (evenMask 217) (s43028,get4 s43028 0) p43028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  intro h8 h21 h22 h38 h46 h47 h52 h54 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s43028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z7528 u54 54),(R u1 Z3 1)⟩,⟨Z711,Z4448,Z711,Z711⟩,⟨(R u21 Z1455 21),Z6040,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6796,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩⟩,⟨⟨(R Z164 u8 8),Z3564,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u65 Z859 65),(R Z4733 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z6190,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6950,Z2594,Z2594⟩⟩,⟨⟨Z396,Z3818,Z396,Z396⟩,⟨(R u22 (R u21 Z1049 21) 22),Z5057,(R u22 (R u21 Z1049 21) 22),(R u22 (R u21 Z1049 21) 22)⟩,⟨(R u108 Z1846 108),Z6344,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2847,Z7118,Z2847,Z2847⟩⟩,⟨⟨Z577,Z4108,Z577,Z577⟩,⟨Z1254,Z5550,Z1254,Z1254⟩,⟨(R Z2009 u111 111),Z6572,(R Z2009 u111 111),(R Z2009 u111 111)⟩,⟨(R u121 Z2979 121),Z7312,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,Z7650,(R u65 Z30 65)⟩,⟨(R u47 Z742 47),Z4516,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u22 Z1505 22),Z6068,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u47 Z2383 47),Z6839,(R u47 Z2383 47),(R u47 Z2383 47)⟩⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z929,(R Z4772 u8 8),Z929,Z929⟩,⟨Z1644,Z6234,Z1644,Z1644⟩,⟨(R u116 Z2680 116),Z6993,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3859,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1152 21),Z5115,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u116 Z1863 116),Z6393,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7177,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u108 Z607 108),Z4172,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1345,(R Z5787 u124 124),Z1345,Z1345⟩,⟨(R u57 Z2067 57),Z6715,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3112 57),(R Z7359 u54 54),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3401,(R Z7730 u54 54),(R u65 Z62 65)⟩,⟨Z778,Z4584,Z778,Z778⟩,⟨Z1530,Z6113,Z1530,Z1530⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z6892,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z298 u86 86),Z3670,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u91 Z979 91),(R (R Z4823 u8 8) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,Z6262,Z1712,Z1712⟩,⟨(R u101 Z2729 101),(R Z7050 u54 54),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z484,Z3884,Z484,Z484⟩,⟨(R Z1195 u85 85),Z5230,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1899 101),(R Z6482 u54 54),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2915 57),(R Z7212 u54 54),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z647,Z4248,Z647,Z647⟩,⟨(R u91 Z1379 91),Z5968,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2148 110),Z6740,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R (R (R Z3179 u46 46) u54 54) u64 64),Z7425,(R (R (R Z3179 u46 46) u54 54) u64 64),(R (R (R Z3179 u46 46) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3469,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z809,(R Z4668 u112 112),Z809,Z809⟩,⟨(R u27 Z1559 27),Z6162,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2570 116),Z6922,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z380,Z3756,Z380,Z380⟩,⟨(R u116 Z1025 116),(R Z4866 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1787,Z6307,Z1787,Z1787⟩,⟨Z2808,Z7074,Z2808,Z2808⟩⟩,⟨⟨(R u27 Z515 27),(R Z4016 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1219,Z5354,Z1219,Z1219⟩,⟨(R u37 Z1959 37),Z6504,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2943 121),(R Z7262 u54 54),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z683,Z4376,Z683,Z683⟩,⟨(R u27 Z1397 27),Z5994,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2200 108),Z6768,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u128 Z3199 128),(R Z7465 u54 54),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R (R Z3315 u112 112) u124 124) 128),Z7537,(R u1 Z16 1)⟩,⟨(R u110 Z715 110),Z4464,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1476,Z6046,Z1476,Z1476⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6804,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩⟩,⟨⟨Z172,Z3572,Z172,Z172⟩,⟨Z883,(R Z4747 u8 8),Z883,Z883⟩,⟨Z1627,Z6198,Z1627,Z1627⟩,⟨(R Z2618 u52 52),Z6971,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z400,Z3825,Z400,Z400⟩,⟨(R u22 (R u21 Z1097 21) 22),Z5062,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u116 Z1850 116),Z6358,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2855,Z7126,Z2855,Z2855⟩⟩,⟨⟨(R Z590 u44 44),Z4126,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5570 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6594,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7333,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R Z7664 u54 54),(R u65 Z34 65)⟩,⟨Z753,Z4536,Z753,Z753⟩,⟨(R u22 Z1509 22),(R Z6090 u54 54),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u47 Z2389 47),Z6848,(R u47 Z2389 47),(R u47 Z2389 47)⟩⟩,⟨⟨Z193,Z3639,Z193,Z193⟩,⟨Z933,(R Z4780 u8 8),Z933,Z933⟩,⟨(R u128 Z1648 128),Z6240,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2689 116),(R Z7006 u54 54),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨(R u21 Z1160 21),(R Z5162 u124 124),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1885 37),Z6450,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u128 Z2894 128),Z7188,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u108 Z611 108),Z4192,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1351,Z5898,Z1351,Z1351⟩,⟨(R u121 Z2096 121),Z6720,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3123 57),(R Z7374 u54 54),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,(R Z7745 u54 54),(R u65 Z66 65)⟩,⟨Z787,(R Z4612 u124 124),Z787,Z787⟩,⟨Z1538,Z6124,Z1538,Z1538⟩,⟨(R u121 Z2519 121),Z6903,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3692,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z989,(R Z4828 u8 8),Z989,Z989⟩,⟨Z1736,Z6285,Z1736,Z1736⟩,⟨(R u101 Z2740 101),Z7056,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z497,(R Z3980 u8 8),Z497,Z497⟩,⟨Z1199,Z5235,Z1199,Z1199⟩,⟨(R u101 Z1904 101),Z6486,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2930 121),Z7229,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z666,Z4268,Z666,Z666⟩,⟨(R u91 Z1383 91),Z5974,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6749,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R (R Z3183 u46 46) u54 54),Z7434,(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z817,Z4688,Z817,Z817⟩,⟨(R u27 Z1566 27),Z6172,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2577,Z6930,Z2577,Z2577⟩⟩,⟨⟨Z384,Z3775,Z384,Z384⟩,⟨Z1029,(R (R Z4885 u8 8) u112 112),Z1029,Z1029⟩,⟨Z1812,Z6313,Z1812,Z1812⟩,⟨Z2815,Z7084,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z544 91),(R Z4028 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1235,Z5384,Z1235,Z1235⟩,⟨(R u47 (R u37 Z1969 37) 47),(R Z6524 u54 54),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u57 Z2947 57),(R Z7290 u54 54),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z699,Z4404,Z699,Z699⟩,⟨(R u27 Z1401 27),(R Z6018 u54 54),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),(R Z6776 u54 54),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u110 Z3203 110),Z7502,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,Z7633,(R u65 Z21 65)⟩,⟨Z724,Z4480,Z724,Z724⟩,⟨Z1496,Z6056,Z1496,Z1496⟩,⟨(R u110 Z2374 110),Z6821,(R u110 Z2374 110),(R u110 Z2374 110)⟩⟩,⟨⟨Z176,Z3589,Z176,Z176⟩,⟨(R u22 Z894 22),(R Z4755 u8 8),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1631 u64 64),(R Z6221 u54 54),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2627 116),(R Z6979 u54 54),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z404,Z3830,Z404,Z404⟩,⟨(R u22 (R u21 Z1103 21) 22),Z5071,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u116 Z1854 116),Z6365,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2869,Z7135,Z2869,Z2869⟩⟩,⟨⟨Z596,Z4144,Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5601 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2047,(R Z6619 u54 54),Z2047,Z2047⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7341,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,Z7689,(R u1 Z38 1)⟩,⟨Z764,Z4552,Z764,Z764⟩,⟨Z1513,Z6094,Z1513,Z1513⟩,⟨(R u47 Z2398 47),Z6861,(R u47 Z2398 47),(R u47 Z2398 47)⟩⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,⟨(R u27 Z941 27),(R Z4788 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1652 128),Z6249,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u116 Z2696 116),(R Z7034 u54 54),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z466,Z3873,Z466,Z466⟩,⟨Z1168,Z5171,Z1168,Z1168⟩,⟨(R u101 Z1891 101),Z6456,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2898 116),Z7194,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z621,Z4212,Z621,Z621⟩,⟨Z1356,Z5954,Z1356,Z1356⟩,⟨Z2112,(R Z6728 u54 54),Z2112,Z2112⟩,⟨(R u121 Z3138 121),Z7400,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,Z7774,(R u65 Z70 65)⟩,⟨Z796,Z4632,Z796,Z796⟩,⟨(R Z1547 u86 86),Z6130,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2537,Z6908,Z2537,Z2537⟩⟩,⟨⟨Z334,Z3708,Z334,Z334⟩,⟨Z1003,(R Z4838 u8 8),Z1003,Z1003⟩,⟨Z1759,Z6294,Z1759,Z1759⟩,⟨Z2800,Z7060,Z2800,Z2800⟩⟩,⟨⟨Z504,(R Z3996 u8 8),Z504,Z504⟩,⟨(R u22 Z1203 22),Z5273,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u101 Z1935 101),Z6495,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2934 121),Z7238,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,(R Z4288 u112 112),Z671,Z671⟩,⟨(R u91 Z1388 91),Z5983,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2160 110),Z6754,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u128 Z3188 128),Z7442,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z826 u112 112),Z4708,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1584 91),Z6177,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2581 116),Z6936,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z388,Z3782,Z388,Z388⟩,⟨(R u116 Z1033 116),(R Z4890 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1817,Z6318,Z1817,Z1817⟩,⟨Z2827,(R Z7092 u54 54),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z554 91),(R Z4044 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1246,Z5406,Z1246,Z1246⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6536,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 Z2951 57),Z7297,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z703,Z4420,Z703,Z703⟩,⟨(R u91 Z1421 91),Z6024,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6782,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u128 Z3239 128),Z7510,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7641,(R u65 Z25 65)⟩,⟨(R u47 Z731 47),Z4500,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1501,Z6060,Z1501,Z1501⟩,⟨(R (R u110 Z2378 110) u112 112),Z6830,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩⟩,⟨⟨Z184,Z3616,Z184,Z184⟩,⟨Z907,(R Z4764 u8 8),Z907,Z907⟩,⟨Z1640,Z6225,Z1640,Z1640⟩,⟨Z2646,Z6984,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z417 1),Z3839,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u22 Z1112 22),Z5080,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u108 Z1859 108),(R Z6389 u54 54),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),(R Z7149 u54 54),(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z603,Z4154,Z603,Z603⟩,⟨Z1329,(R (R Z5690 u112 112) u124 124),Z1329,Z1329⟩,⟨Z2060,Z6624,Z2060,Z2060⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7350 u54 54),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,(R Z7702 u54 54),(R u1 Z42 1)⟩,⟨(R Z774 u111 111),Z4568,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u22 Z1517 22),Z6106,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u47 Z2406 47),Z6887,(R u47 Z2406 47),(R u47 Z2406 47)⟩⟩,⟨⟨(R Z294 u86 86),Z3663,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u91 Z967 91),(R Z4814 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6256,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2700,Z7042,Z2700,Z2700⟩⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,⟨Z1183,Z5196,Z1183,Z1183⟩,⟨(R u101 Z1895 101),Z6461,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7204,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4228 u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1364 27),Z5961,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6736,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z3149 121),(R Z7408 u54 54),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3443,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z803 u8 8),(R Z4652 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1551 u86 86),Z6140,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2562 u52 52) u54 54),Z6917,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z348,Z3724,Z348,Z348⟩,⟨Z1016,(R Z4857 u8 8),Z1016,Z1016⟩,⟨Z1763,Z6303,Z1763,Z1763⟩,⟨(R Z2804 u86 86),Z7070,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z509,(R Z4004 u8 8),Z509,Z509⟩,⟨Z1210,(R Z5300 u124 124),Z1210,Z1210⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6500,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2939 121),Z7246,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z676,(R Z4304 u124 124),Z676,Z676⟩,⟨(R u91 Z1392 91),Z5987,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2181 47),Z6762,(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R u128 Z3195 128),Z7451,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z141,Z3521,Z141,Z141⟩,⟨Z830,Z4720,Z830,Z830⟩,⟨(R u91 Z1591 91),Z6186,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,Z6944,Z2585,Z2585⟩⟩,⟨⟨Z392,Z3787,Z392,Z392⟩,⟨(R u22 (R u21 Z1043 21) 22),Z4909,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨Z1825,(R Z6339 u54 54),Z1825,Z1825⟩,⟨Z2832,Z7109,Z2832,Z2832⟩⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,⟨(R Z1250 u86 86),Z5532,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u101 Z1988 101),(R Z6560 u54 54),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2955 57),Z7308,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4432,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u91 Z1426 91),Z6032,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R Z6790 u54 54),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,⟨(R u128 Z3292 128),(R Z7519 u54 54),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R Z3312 u124 124) 128),Z7529,(R u1 Z5 1)⟩,⟨(R u110 Z712 110),Z4452,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u21 Z1461 21),Z6042,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2296 37),Z6797,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨Z165,Z3566,Z165,Z165⟩,⟨(R u65 Z866 65),(R Z4734 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,Z6194,Z1606,Z1606⟩,⟨Z2606,Z6951,Z2606,Z2606⟩⟩,⟨⟨Z397,Z3820,Z397,Z397⟩,⟨(R u22 (R u21 Z1051 21) 22),Z5059,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u116 Z1847 116),Z6353,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2850,Z7119,Z2850,Z2850⟩⟩,⟨⟨Z579,(R Z4112 u124 124),Z579,Z579⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5558,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2011,(R Z6590 u54 54),Z2011,Z2011⟩,⟨(R u121 Z2980 121),(R Z7317 u54 54),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,Z7652,(R u65 Z31 65)⟩,⟨(R u47 Z744 47),Z4520,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1506,Z6070,Z1506,Z1506⟩,⟨(R u47 Z2385 47),Z6840,(R u47 Z2385 47),(R u47 Z2385 47)⟩⟩,⟨⟨Z190,Z3633,Z190,Z190⟩,⟨(R Z930 u86 86),(R Z4774 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u128 Z1645 128),Z6236,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2683 116),(R Z6998 u54 54),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1154,Z5116,Z1154,Z1154⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6394,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2891 116),Z7178,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z608,(R Z4178 u124 124),Z608,Z608⟩,⟨Z1347,(R Z5815 u124 124),Z1347,Z1347⟩,⟨(R u57 Z2070 57),Z6716,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z3116 57),Z7360,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,Z7733,(R u65 Z63 65)⟩,⟨Z781,Z4588,Z781,Z781⟩,⟨Z1532,Z6114,Z1532,Z1532⟩,⟨(R u57 Z2490 57),Z6893,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,⟨(R u91 Z980 91),(R Z4824 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1726,Z6264,Z1726,Z1726⟩,⟨(R u101 Z2732 101),Z7051,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z485,Z3886,Z485,Z485⟩,⟨(R Z1196 u85 85),Z5231,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1901 101),(R Z6483 u54 54),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2923 57),Z7213,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z656,Z4252,Z656,Z656⟩,⟨(R u91 Z1380 91),Z5970,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2150 110),(R Z6745 u54 54),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R (R Z3180 u54 54) u64 64),Z7426,(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3470,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z811,(R Z4672 u112 112),Z811,Z811⟩,⟨(R u27 Z1560 27),Z6164,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2571 116),Z6923,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z381,Z3757,Z381,Z381⟩,⟨Z1026,(R (R Z4876 u8 8) u112 112),Z1026,Z1026⟩,⟨Z1788,Z6308,Z1788,Z1788⟩,⟨Z2810,(R Z7079 u54 54),Z2810,Z2810⟩⟩,⟨⟨(R u27 Z518 27),(R Z4020 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1232,(R Z5356 u112 112),Z1232,Z1232⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z6521 u54 54),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z2944 121),Z7263,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z685,Z4380,Z685,Z685⟩,⟨(R u27 Z1398 27),Z5996,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),Z6769,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u128 (R u110 Z3200 110) 128),Z7466,(R u128 (R u110 Z3200 110) 128),(R u128 (R u110 Z3200 110) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R Z7543 u54 54),(R (R u1 Z18 1) u5 5)⟩,⟨(R u110 Z716 110),Z4468,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1483,Z6047,Z1483,Z1483⟩,⟨(R u101 Z2320 101),Z6818,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z173,Z3575,Z173,Z173⟩,⟨(R u22 Z884 22),(R Z4751 u8 8),(R u22 Z884 22),(R u22 Z884 22)⟩,⟨(R Z1628 u64 64),Z6201,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2621 116),Z6972,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z401,Z3826,Z401,Z401⟩,⟨(R u22 (R u21 Z1098 21) 22),Z5065,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨Z1851,Z6359,Z1851,Z1851⟩,⟨Z2856,Z7128,Z2856,Z2856⟩⟩,⟨⟨Z592,Z4128,Z592,Z592⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5576,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6596,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7334,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z7665,Z35⟩,⟨Z755,Z4540,Z755,Z755⟩,⟨Z1510,(R Z6091 u54 54),Z1510,Z1510⟩,⟨(R u47 Z2392 47),(R Z6853 u54 54),(R u47 Z2392 47),(R u47 Z2392 47)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3641,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z934 u86 86),(R Z4783 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1649,Z6245,Z1649,Z1649⟩,⟨(R u116 Z2692 116),Z7007,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨(R u21 Z1162 21),Z5163,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6451,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2895,Z7190,Z2895,Z2895⟩⟩,⟨⟨Z612,Z4200,Z612,Z612⟩,⟨Z1353,Z5906,Z1353,Z1353⟩,⟨(R u121 Z2100 121),Z6721,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3132 121),Z7375,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,Z7746,(R u65 Z67 65)⟩,⟨Z789,Z4616,Z789,Z789⟩,⟨Z1539,Z6125,Z1539,Z1539⟩,⟨(R u121 Z2523 121),Z6905,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3694,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z992,(R (R Z4831 u8 8) u112 112),Z992,Z992⟩,⟨(R Z1737 u38 38),Z6286,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,Z7057,Z2781,Z2781⟩⟩,⟨⟨Z498,(R Z3982 u8 8),Z498,Z498⟩,⟨(R Z1200 u85 85),Z5237,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1932 101),Z6488,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2931 121),Z7230,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,Z4272,Z668,Z668⟩,⟨(R u91 Z1384 91),Z5976,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2157 108),Z6750,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R (R Z3184 u46 46) u54 54) u64 64),Z7435,(R (R (R Z3184 u46 46) u54 54) u64 64),(R (R (R Z3184 u46 46) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3508,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z820,Z4692,Z820,Z820⟩,⟨(R u27 Z1570 27),Z6173,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2578 116),Z6932,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z385,Z3776,Z385,Z385⟩,⟨(R u116 Z1030 116),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1813,Z6314,Z1813,Z1813⟩,⟨Z2819,Z7085,Z2819,Z2819⟩⟩,⟨⟨(R u91 Z546 91),(R Z4032 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1236,Z5388,Z1236,Z1236⟩,⟨(R u37 Z1970 37),Z6525,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2948 57),Z7293,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z700,Z4408,Z700,Z700⟩,⟨(R u27 Z1402 27),(R Z6020 u54 54),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2258 108),Z6777,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u110 Z3204 110),Z7503,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,Z7634,(R u65 Z22 65)⟩,⟨Z726,(R Z4488 u112 112),Z726,Z726⟩,⟨(R Z1498 u85 85),Z6057,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u110 Z2375 110),(R Z6826 u54 54),(R u110 Z2375 110),(R u110 Z2375 110)⟩⟩,⟨⟨Z177,Z3613,Z177,Z177⟩,⟨(R u22 Z896 22),(R Z4756 u8 8),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R Z1632 u64 64),(R Z6222 u54 54),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2630 116),Z6980,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z405,Z3832,Z405,Z405⟩,⟨(R u22 Z1106 22),Z5072,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u108 Z1855 108),Z6366,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),Z7137,(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z598 108),Z4148,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1307,Z5613,Z1307,Z1307⟩,⟨Z2056,(R Z6620 u54 54),Z2056,Z2056⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7343,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,(R Z7694 u54 54),(R u1 Z39 1)⟩,⟨Z771,Z4556,Z771,Z771⟩,⟨(R u22 Z1514 22),Z6096,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u47 Z2401 47),(R Z6881 u54 54),(R u47 Z2401 47),(R u47 Z2401 47)⟩⟩,⟨⟨(R u22 Z264 22),Z3651,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u27 Z945 27),(R Z4789 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,Z6250,Z1653,Z1653⟩,⟨(R (R u116 Z2697 116) u124 124),Z7037,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,⟨Z1180,(R (R Z5175 u112 112) u124 124),Z1180,Z1180⟩,⟨(R u101 Z1892 101),Z6457,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u128 Z2899 128),(R Z7199 u54 54),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z622,Z4216,Z622,Z622⟩,⟨Z1357,Z5956,Z1357,Z1357⟩,⟨Z2117,Z6729,Z2117,Z2117⟩,⟨(R u121 Z3142 121),Z7401,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,(R Z7794 u54 54),(R u65 Z71 65)⟩,⟨(R Z798 u8 8),(R Z4640 u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1548 u86 86),Z6134,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2541,Z6909,Z2541,Z2541⟩⟩,⟨⟨Z335,Z3712,Z335,Z335⟩,⟨(R Z1011 u52 52),(R Z4839 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1760,Z6296,Z1760,Z1760⟩,⟨(R Z2801 u86 86),(R Z7065 u54 54),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z506,(R Z3998 u8 8),Z506,Z506⟩,⟨(R u22 Z1205 22),(R Z5274 u124 124),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6496,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u121 Z2935 121),Z7239,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z672,Z4292,Z672,Z672⟩,⟨(R u91 Z1389 91),Z5984,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2161 110),Z6755,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u110 Z3192 110),Z7444,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3514,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z827 u112 112),(R Z4710 u124 124),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u91 Z1585 91),Z6178,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2582 116),Z6937,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z389,Z3783,Z389,Z389⟩,⟨(R u116 Z1034 116),(R Z4893 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1818,Z6320,Z1818,Z1818⟩,⟨Z2829,Z7093,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z555 91),(R Z4048 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1247,(R Z5416 u124 124),Z1247,Z1247⟩,⟨(R u37 Z1974 37),Z6538,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),Z7298,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u110 Z704 110),Z4424,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u91 Z1422 91),Z6029,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6783,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,⟨(R u128 Z3241 128),Z7512,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z7643,(R u65 Z26 65)⟩,⟨(R u47 Z733 47),(R Z4504 u124 124),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u22 Z1502 22),Z6062,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R u110 Z2379 110) u112 112),Z6831,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩⟩,⟨⟨Z185,Z3618,Z185,Z185⟩,⟨Z911,(R (R Z4765 u8 8) u124 124),Z911,Z911⟩,⟨(R u128 Z1641 128),Z6226,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2674 116),(R Z6989 u54 54),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3840,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1148,(R Z5081 u112 112),Z1148,Z1148⟩,⟨(R u116 Z1860 116),(R Z6390 u54 54),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2886 116),Z7150,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u108 Z604 108),Z4156,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1330,(R Z5691 u112 112),Z1330,Z1330⟩,⟨(R Z2061 u112 112),(R Z6701 u54 54),(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7351,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3386,Z7703,(R u1 Z43 1)⟩,⟨(R Z775 u111 111),Z4572,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u22 Z1518 22),Z6108,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u47 Z2407 47),Z6889,(R u47 Z2407 47),(R u47 Z2407 47)⟩⟩,⟨⟨Z295,Z3665,Z295,Z295⟩,⟨(R u91 Z970 91),(R Z4815 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6258,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2712 37),Z7043,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z480,Z3880,Z480,Z480⟩,⟨Z1184,(R Z5205 u124 124),Z1184,Z1184⟩,⟨(R u101 Z1896 101),Z6462,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7205,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R Z643 u5 5),Z4232,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1371 27),Z5962,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6737,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z3150 121),Z7409,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3445,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z805,(R Z4656 u112 112),Z805,Z805⟩,⟨(R Z1552 u86 86),(R Z6157 u54 54),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R (R Z2563 u52 52) u54 54),Z6918,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z349,Z3750,Z349,Z349⟩,⟨Z1018,(R (R Z4861 u8 8) u112 112),Z1018,Z1018⟩,⟨Z1765,Z6304,Z1765,Z1765⟩,⟨(R Z2805 u86 86),Z7071,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z510,(R Z4006 u8 8),Z510,Z510⟩,⟨(R u22 Z1212 22),Z5342,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6501,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2940 121),Z7249,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z677,Z4308,Z677,Z677⟩,⟨(R u91 Z1393 91),Z5988,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2188 47),Z6764,(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u128 (R u110 Z3196 110) 128),Z7453,(R u128 (R u110 Z3196 110) 128),(R u128 (R u110 Z3196 110) 128)⟩⟩⟩,⟨⟨⟨Z161,Z3524,Z161,Z161⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4724 u124 124),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1592 91),Z6187,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2586,Z6947,Z2586,Z2586⟩⟩,⟨⟨Z393,Z3789,Z393,Z393⟩,⟨(R u22 (R u21 Z1044 21) 22),Z4966,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨Z1831,(R Z6340 u54 54),Z1831,Z1831⟩,⟨Z2839,Z7110,Z2839,Z2839⟩⟩,⟨⟨Z566,Z4092,Z566,Z566⟩,⟨(R Z1251 u86 86),(R Z5544 u112 112),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u101 Z1996 101),Z6561,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2956 57),Z7309,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z708,Z4436,Z708,Z708⟩,⟨(R u91 Z1428 91),Z6034,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,Z6791,Z2276,Z2276⟩,⟨(R u128 Z3294 128),Z7520,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7531,(R u1 Z9 1)⟩,⟨(R u110 Z713 110),Z4456,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1463,Z6044,Z1463,Z1463⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6798,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩⟩,⟨⟨(R Z166 u8 8),Z3568,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u65 Z872 65),(R Z4737 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1614,Z6196,Z1614,Z1614⟩,⟨Z2613,(R Z6956 u54 54),Z2613,Z2613⟩⟩,⟨⟨Z398,Z3823,Z398,Z398⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5060,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1848,Z6354,Z1848,Z1848⟩,⟨Z2853,Z7120,Z2853,Z2853⟩⟩,⟨⟨Z582,Z4116,Z582,Z582⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5566 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2028,(R Z6592 u54 54),Z2028,Z2028⟩,⟨(R u121 Z2981 121),Z7318,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R Z7657 u54 54),(R u65 Z32 65)⟩,⟨Z751,(R Z4528 u112 112),Z751,Z751⟩,⟨Z1507,Z6072,Z1507,Z1507⟩,⟨(R u47 Z2386 47),(R Z6845 u54 54),(R u47 Z2386 47),(R u47 Z2386 47)⟩⟩,⟨⟨Z191,Z3635,Z191,Z191⟩,⟨(R Z931 u86 86),(R Z4776 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1646,Z6237,Z1646,Z1646⟩,⟨(R u116 Z2685 116),Z6999,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3861,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1156,(R Z5131 u112 112),Z1156,Z1156⟩,⟨(R u37 Z1878 37),Z6396,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u116 Z2892 116),Z7180,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4180 u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1348,(R (R Z5840 u112 112) u124 124),Z1348,Z1348⟩,⟨(R u57 Z2074 57),Z6717,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z3117 57),Z7362,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3413,(R Z7738 u54 54),(R u65 Z64 65)⟩,⟨Z783,(R Z4596 u112 112),Z783,Z783⟩,⟨Z1533,Z6116,Z1533,Z1533⟩,⟨(R u57 Z2493 57),(R Z6898 u54 54),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3690,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z982 91),(R Z4826 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),(R Z6282 u54 54),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2734 101),Z7053,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z486,(R Z3976 u8 8),Z486,Z486⟩,⟨(R Z1197 u85 85),Z5233,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1902 101),(R Z6484 u54 54),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2924 57),Z7227,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z660,Z4260,Z660,Z660⟩,⟨(R u91 Z1381 91),Z5972,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6746,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7431 u54 54),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3472,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z814,Z4680,Z814,Z814⟩,⟨(R u27 Z1564 27),Z6169,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2573,Z6924,Z2573,Z2573⟩⟩,⟨⟨Z382,Z3762,Z382,Z382⟩,⟨Z1027,(R Z4882 u8 8),Z1027,Z1027⟩,⟨Z1791,Z6310,Z1791,Z1791⟩,⟨Z2811,Z7080,Z2811,Z2811⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4022 u8 8) u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1233,Z5357,Z1233,Z1233⟩,⟨(R u37 Z1961 37),(R Z6522 u54 54),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2945 121),(R Z7269 u54 54),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z688,Z4384,Z688,Z688⟩,⟨(R u27 Z1399 27),Z5998,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2222 u111 111),Z6770,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u110 Z3201 110),(R Z7486 u54 54),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z7544,(R u65 Z19 65)⟩,⟨(R u110 Z717 110),Z4472,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1494 u85 85),Z6048,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2322 101),Z6819,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z174,Z3577,Z174,Z174⟩,⟨Z887,(R Z4752 u8 8),Z887,Z887⟩,⟨(R Z1629 u64 64),Z6202,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2623 116),Z6973,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z402,Z3828,Z402,Z402⟩,⟨(R u22 (R u21 Z1100 21) 22),(R Z5066 u112 112),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6362,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2857,Z7129,Z2857,Z2857⟩⟩,⟨⟨Z593,Z4134,Z593,Z593⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5587,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6617 u54 54),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7335,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R Z7685 u54 54),(R u1 Z36 1)⟩,⟨Z758,(R Z4544 u124 124),Z758,Z758⟩,⟨(R u22 Z1511 22),(R Z6092 u54 54),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u47 Z2394 47),Z6854,(R u47 Z2394 47),(R u47 Z2394 47)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3642,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z935 u86 86),(R Z4786 u8 8),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u128 Z1650 128),Z6246,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z7013 u54 54),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,⟨(R u21 Z1164 21),(R Z5165 u112 112),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1889 101),Z6452,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7191,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z618,Z4204,Z618,Z618⟩,⟨Z1354,(R Z5943 u54 54),Z1354,Z1354⟩,⟨(R u121 Z2102 121),Z6722,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3136 121),(R Z7395 u54 54),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R Z7766 u54 54),(R u65 Z68 65)⟩,⟨Z790,(R Z4624 u112 112),Z790,Z790⟩,⟨Z1542,Z6126,Z1542,Z1542⟩,⟨(R u121 Z2525 121),Z6906,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z326 u5 5),Z3696,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z995,(R Z4834 u8 8),Z995,Z995⟩,⟨Z1752,Z6288,Z1752,Z1752⟩,⟨Z2784,Z7058,Z2784,Z2784⟩⟩,⟨⟨Z499,(R Z3984 u8 8),Z499,Z499⟩,⟨Z1201,(R Z5251 u112 112),Z1201,Z1201⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6493,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z2932 121),(R Z7235 u54 54),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,Z4276,Z669,Z669⟩,⟨(R u91 Z1385 91),Z5981,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2158 108),Z6752,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u128 Z3186 128),Z7436,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3509,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z824,Z4696,Z824,Z824⟩,⟨(R u27 Z1571 27),Z6174,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2579 116),Z6934,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z386,Z3778,Z386,Z386⟩,⟨(R u116 Z1031 116),(R (R Z4887 u8 8) u112 112),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1814,Z6315,Z1814,Z1814⟩,⟨Z2821,Z7086,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z548 91),(R Z4036 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1237,(R Z5397 u112 112),Z1237,Z1237⟩,⟨(R u37 Z1971 37),Z6526,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),Z7295,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u110 Z701 110),(R Z4412 u124 124),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u27 Z1403 27),Z6021,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),Z6779,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3211,Z7504,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7635,(R u65 Z23 65)⟩,⟨Z727,Z4492,Z727,Z727⟩,⟨(R Z1499 u85 85),Z6058,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R u110 Z2376 110) u112 112),Z6827,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩⟩,⟨⟨Z180,Z3614,Z180,Z180⟩,⟨Z898,(R Z4759 u8 8),Z898,Z898⟩,⟨Z1634,(R Z6223 u54 54),Z1634,Z1634⟩,⟨Z2632,Z6982,Z2632,Z2632⟩⟩,⟨⟨Z406,Z3833,Z406,Z406⟩,⟨(R u22 Z1107 22),Z5078,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u116 Z1856 116),Z6370,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),(R Z7142 u54 54),(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),Z4150,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1324,(R Z5636 u112 112),Z1324,Z1324⟩,⟨(R Z2058 u112 112),Z6621,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7344,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,Z7695,(R u1 Z40 1)⟩,⟨(R Z772 u111 111),Z4560,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u22 Z1515 22),Z6102,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u47 Z2403 47),Z6884,(R u47 Z2403 47),(R u47 Z2403 47)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3656,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z954 27),(R Z4795 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6252,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7039,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,⟨Z1181,(R Z5177 u112 112),Z1181,Z1181⟩,⟨(R u101 Z1893 101),Z6458,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u128 Z2900 128),Z7200,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z639 u5 5),Z4220,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1358,Z5958,Z1358,Z1358⟩,⟨Z2126,Z6733,Z2126,Z2126⟩,⟨(R u121 Z3143 121),Z7402,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z88,Z3439,(R Z7815 u54 54),Z88⟩,⟨(R Z799 u8 8),Z4644,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,Z6136,Z1549,Z1549⟩,⟨Z2551,(R Z6914 u54 54),Z2551,Z2551⟩⟩,⟨⟨Z343,Z3713,Z343,Z343⟩,⟨(R Z1013 u52 52),(R (R Z4842 u8 8) u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1761,Z6301,Z1761,Z1761⟩,⟨(R Z2802 u86 86),Z7066,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z507,(R Z4000 u8 8),Z507,Z507⟩,⟨Z1206,(R Z5282 u124 124),Z1206,Z1206⟩,⟨(R u101 Z1937 101),Z6497,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2936 121),Z7240,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z673,Z4296,Z673,Z673⟩,⟨(R u91 Z1390 91),Z5985,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2162 110),Z6756,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z3193,Z7445,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3515,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z828 u112 112),(R Z4712 u124 124),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u91 Z1586 91),Z6180,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2583 116),Z6938,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z390,Z3784,Z390,Z390⟩,⟨(R u116 Z1035 116),Z4905,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1819,(R Z6337 u54 54),Z1819,Z1819⟩,⟨Z2830,Z7107,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z557 91),Z4056,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1248 u86 86),Z5511,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u101 Z1985 101),Z6540,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2953 57),Z7299,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z705,Z4428,Z705,Z705⟩,⟨(R u91 Z1423 91),Z6030,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6784,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨(R u128 Z3246 128),Z7513,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,Z7644,(R u65 Z27 65)⟩,⟨(R u47 Z734 47),Z4508,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨Z1503,Z6064,Z1503,Z1503⟩,⟨(R u110 Z2380 110),(R Z6836 u54 54),(R u110 Z2380 110),(R u110 Z2380 110)⟩⟩,⟨⟨Z186,Z3619,Z186,Z186⟩,⟨Z918,(R Z4767 u8 8),Z918,Z918⟩,⟨(R u128 Z1642 128),Z6228,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2676 116),Z6990,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z429,Z3854,Z429,Z429⟩,⟨(R u21 Z1149 21),Z5105,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6391 u54 54),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u128 Z2887 128),(R Z7170 u54 54),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z605,Z4160,Z605,Z605⟩,⟨Z1331,(R Z5710 u112 112),Z1331,Z1331⟩,⟨(R Z2062 u112 112),Z6713,(R Z2062 u112 112),(R Z2062 u112 112)⟩,⟨Z3105,Z7353,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R Z7709 u54 54),(R u1 Z44 1)⟩,⟨(R Z776 u111 111),Z4576,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1527,Z6110,Z1527,Z1527⟩,⟨(R u47 Z2408 47),Z6890,(R u47 Z2408 47),(R u47 Z2408 47)⟩⟩,⟨⟨(R Z296 u86 86),Z3666,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u91 Z971 91),(R (R Z4819 u8 8) u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6260,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2714 37),Z7044,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z481,Z3881,Z481,Z481⟩,⟨Z1193,Z5223,Z1193,Z1193⟩,⟨(R u101 Z1897 101),Z6464,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u116 Z2904 116),Z7206,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z644 u5 5),Z4240,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1377 27),Z5964,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),Z6738,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3155,Z7423,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3446,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z806,(R Z4660 u112 112),Z806,Z806⟩,⟨(R u27 Z1554 27),(R Z6158 u54 54),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2567 u52 52) u54 54),Z6920,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨Z350,Z3752,Z350,Z350⟩,⟨(R u116 Z1019 116),(R Z4862 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1773,Z6305,Z1773,Z1773⟩,⟨Z2806,Z7072,Z2806,Z2806⟩⟩,⟨⟨Z511,(R Z4008 u8 8),Z511,Z511⟩,⟨(R u22 Z1214 22),Z5348,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u101 Z1941 101),Z6502,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2941 121),(R Z7254 u54 54),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z679,Z4312,Z679,Z679⟩,⟨(R u27 Z1395 27),Z5990,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2194 u44 44),Z6765,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u128 Z3197 128),(R Z7458 u54 54),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3525,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4728 u124 124),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1596 91),Z6188,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2587,Z6948,Z2587,Z2587⟩⟩,⟨⟨Z394,Z3791,Z394,Z394⟩,⟨(R u22 (R u21 Z1046 21) 22),Z4979,(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6341,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2841,(R Z7115 u54 54),Z2841,Z2841⟩⟩,⟨⟨Z570,(R Z4096 u112 112),Z570,Z570⟩,⟨Z1252,Z5546,Z1252,Z1252⟩,⟨(R u101 Z1997 101),Z6564,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2977 121),Z7310,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z709,Z4440,Z709,Z709⟩,⟨(R Z1446 u124 124),Z6036,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6794,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨(R u128 Z3299 128),Z7522,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R Z3314 u112 112) 128),(R Z7536 u54 54),(R u1 Z15 1)⟩,⟨Z714,(R Z4460 u124 124),Z714,Z714⟩,⟨Z1470,Z6045,Z1470,Z1470⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6803 u54 54),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩⟩,⟨⟨(R Z167 u8 8),Z3570,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z878 u85 85),(R Z4739 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1620,Z6197,Z1620,Z1620⟩,⟨(R Z2616 u52 52),Z6957,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z399,Z3824,Z399,Z399⟩,⟨(R u22 (R u21 Z1096 21) 22),Z5061,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u108 Z1849 108),Z6357,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2854,(R Z7125 u54 54),Z2854,Z2854⟩⟩,⟨⟨(R Z588 u44 44),Z4120,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5569 u112 112) u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2032 u38 38),Z6593,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2982 121),Z7332,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,Z7658,(R u65 Z33 65)⟩,⟨Z752,Z4532,Z752,Z752⟩,⟨(R u22 Z1508 22),(R Z6089 u54 54),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u47 Z2388 47),Z6846,(R u47 Z2388 47),(R u47 Z2388 47)⟩⟩,⟨⟨Z192,Z3637,Z192,Z192⟩,⟨(R Z932 u86 86),(R (R Z4777 u8 8) u112 112),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u128 Z1647 128),Z6238,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u116 Z2686 116),Z7001,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1158,Z5153,Z1158,Z1158⟩,⟨(R u37 Z1879 37),Z6449,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u128 Z2893 128),(R Z7185 u54 54),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u108 Z610 108),Z4184,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1350,(R Z5861 u124 124),Z1350,Z1350⟩,⟨(R u121 Z2093 121),Z6719,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3118 57),(R Z7367 u54 54),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3415,Z7739,(R u65 Z65 65)⟩,⟨Z784,Z4608,Z784,Z784⟩,⟨Z1536,Z6122,Z1536,Z1536⟩,⟨(R u121 Z2516 121),Z6899,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3691,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z985,(R Z4827 u8 8),Z985,Z985⟩,⟨(R Z1735 u38 38),(R Z6284 u54 54),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2738 101),Z7054,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z488,(R Z3978 u8 8),Z488,Z488⟩,⟨(R Z1198 u85 85),Z5234,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1903 101),Z6485,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2929 57),Z7228,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z665,Z4264,Z665,Z665⟩,⟨(R u91 Z1382 91),Z5973,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6748,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R (R (R Z3182 u46 46) u54 54) u64 64),Z7432,(R (R (R Z3182 u46 46) u54 54) u64 64),(R (R (R Z3182 u46 46) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3475,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z815,(R Z4684 u124 124),Z815,Z815⟩,⟨(R u27 Z1565 27),Z6170,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,(R Z6929 u54 54),Z2574,Z2574⟩⟩,⟨⟨Z383,Z3763,Z383,Z383⟩,⟨(R u116 Z1028 116),(R (R Z4884 u8 8) u112 112),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1799,Z6312,Z1799,Z1799⟩,⟨Z2813,Z7083,Z2813,Z2813⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4024 u8 8) u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1234,Z5380,Z1234,Z1234⟩,⟨(R u37 Z1962 37),(R Z6523 u54 54),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2946,Z7270,Z2946,Z2946⟩⟩,⟨⟨Z698,(R Z4396 u112 112),Z698,Z698⟩,⟨(R u27 Z1400 27),Z6000,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2251 108),Z6771,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3202,Z7501,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z7564 u54 54),(R u65 Z20 65)⟩,⟨Z718,Z4476,Z718,Z718⟩,⟨(R Z1495 u85 85),Z6054,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 Z2365 110),Z6820,(R u110 Z2365 110),(R u110 Z2365 110)⟩⟩,⟨⟨Z175,Z3579,Z175,Z175⟩,⟨Z892,(R Z4754 u8 8),Z892,Z892⟩,⟨(R Z1630 u64 64),Z6204,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2626 116),Z6974,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z403,Z3829,Z403,Z403⟩,⟨(R u22 (R u21 Z1101 21) 22),(R Z5070 u124 124),(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u108 Z1853 108),Z6364,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2859,(R Z7134 u54 54),Z2859,Z2859⟩⟩,⟨⟨(R u108 Z595 108),Z4136,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5591 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6618 u54 54),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7340 u54 54),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3376,Z7688,(R u1 Z37 1)⟩,⟨Z761,Z4548,Z761,Z761⟩,⟨Z1512,Z6093,Z1512,Z1512⟩,⟨(R u47 Z2395 47),(R Z6860 u54 54),(R u47 Z2395 47),(R u47 Z2395 47)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3644,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z936,(R Z4787 u8 8),Z936,Z936⟩,⟨(R u128 Z1651 128),Z6248,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7014,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,⟨Z1167,(R Z5169 u124 124),Z1167,Z1167⟩,⟨(R u101 Z1890 101),Z6454,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2897 116),Z7192,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z619,Z4208,Z619,Z619⟩,⟨Z1355,Z5946,Z1355,Z1355⟩,⟨(R u121 Z2106 121),Z6723,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3137 121),Z7399,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R Z7773 u54 54),(R u65 Z69 65)⟩,⟨Z793,Z4628,Z793,Z793⟩,⟨Z1545,Z6128,Z1545,Z1545⟩,⟨(R u121 Z2529 121),Z6907,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z331,Z3707,Z331,Z331⟩,⟨Z1001,(R Z4837 u8 8),Z1001,Z1001⟩,⟨Z1758,Z6293,Z1758,Z1758⟩,⟨Z2790,Z7059,Z2790,Z2790⟩⟩,⟨⟨Z501,(R Z3988 u8 8),Z501,Z501⟩,⟨(R u22 Z1202 22),(R Z5255 u124 124),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u101 Z1934 101),Z6494,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2933 121),Z7236,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4280,Z670,Z670⟩,⟨(R u91 Z1387 91),Z5982,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2159 108),Z6753,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u128 (R u110 Z3187 110) 128),(R Z7441 u54 54),(R u128 (R u110 Z3187 110) 128),(R u128 (R u110 Z3187 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z825 u112 112),(R Z4700 u124 124),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u91 Z1580 91),Z6176,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2580 116),Z6935,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z387,Z3780,Z387,Z387⟩,⟨Z1032,(R (R Z4888 u8 8) u112 112),Z1032,Z1032⟩,⟨Z1815,Z6316,Z1815,Z1815⟩,⟨Z2824,Z7087,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4040 u8 8) u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1244,(R Z5401 u112 112),Z1244,Z1244⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6534,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u57 Z2950 57),Z7296,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z702,Z4416,Z702,Z702⟩,⟨(R u27 Z1404 27),Z6022,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6781,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,⟨(R Z3233 u64 64),(R Z7509 u54 54),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R Z7640 u54 54),(R u65 Z24 65)⟩,⟨(R u47 Z728 47),Z4496,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1500,Z6059,Z1500,Z1500⟩,⟨(R (R u110 Z2377 110) u112 112),Z6829,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩⟩,⟨⟨Z181,Z3615,Z181,Z181⟩,⟨(R u22 Z901 22),(R (R Z4761 u8 8) u112 112),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u128 Z1636 128),(R Z6224 u54 54),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2639,Z6983,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z411 1),Z3835,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u22 Z1109 22),Z5079,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6372,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7143,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z602,Z4152,Z602,Z602⟩,⟨Z1328,(R Z5656 u112 112),Z1328,Z1328⟩,⟨(R Z2059 u112 112),Z6622,(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7345,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3384,Z7697,(R u1 Z41 1)⟩,⟨(R Z773 u111 111),(R Z4564 u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1516,Z6104,Z1516,Z1516⟩,⟨(R u47 Z2404 47),Z6886,(R u47 Z2404 47),(R u47 Z2404 47)⟩⟩,⟨⟨Z284,Z3661,Z284,Z284⟩,⟨(R u91 Z964 91),(R Z4813 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6254,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7041,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z475,Z3876,Z475,Z475⟩,⟨Z1182,(R Z5191 u124 124),Z1182,Z1182⟩,⟨(R u101 Z1894 101),Z6460,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2901,Z7203,Z2901,Z2901⟩⟩,⟨⟨(R Z640 u5 5),Z4224,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1363 27),Z5960,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2137,Z6734,Z2137,Z2137⟩,⟨(R u121 Z3144 121),Z7403,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3441,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z801 u8 8),Z4648,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1550 u86 86),Z6138,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2561,Z6915,Z2561,Z2561⟩⟩,⟨⟨Z347,Z3719,Z347,Z347⟩,⟨(R Z1014 u52 52),(R (R Z4856 u8 8) u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1762,Z6302,Z1762,Z1762⟩,⟨(R Z2803 u86 86),Z7068,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z508,(R Z4002 u8 8),Z508,Z508⟩,⟨Z1208,(R Z5294 u112 112),Z1208,Z1208⟩,⟨(R u101 Z1938 101),Z6498,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2938 121),(R Z7245 u54 54),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z674,Z4300,Z674,Z674⟩,⟨(R u91 Z1391 91),Z5986,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2170,(R Z6761 u54 54),Z2170,Z2170⟩,⟨(R u110 Z3194 110),(R Z7450 u54 54),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨Z139,Z3519,Z139,Z139⟩,⟨(R Z829 u112 112),Z4716,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u91 Z1590 91),Z6185,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,(R Z6943 u54 54),Z2584,Z2584⟩⟩,⟨⟨Z391,Z3786,Z391,Z391⟩,⟨Z1036,Z4908,Z1036,Z1036⟩,⟨Z1822,(R Z6338 u54 54),Z1822,Z1822⟩,⟨Z2831,Z7108,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z558 91),Z4068,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1249 u86 86),(R Z5525 u112 112),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u101 Z1987 101),(R Z6558 u54 54),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2954 57),(R Z7304 u54 54),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u110 Z706 110),Z4431,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1425 91),Z6031,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6785,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,⟨(R Z3263 u111 111),Z7514,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R Z7649 u54 54),(R u65 Z28 65)⟩,⟨(R u47 Z739 47),Z4512,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1504,Z6066,Z1504,Z1504⟩,⟨(R (R u110 Z2381 110) u112 112),Z6837,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z924,(R Z4770 u8 8),Z924,Z924⟩,⟨Z1643,Z6233,Z1643,Z1643⟩,⟨(R u116 Z2677 116),Z6992,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1151 21),(R Z5108 u112 112),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1862 108),(R Z6392 u54 54),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2889,Z7176,Z2889,Z2889⟩⟩,⟨⟨(R u108 Z606 108),(R Z4164 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1344,(R Z5736 u112 112),Z1344,Z1344⟩,⟨(R Z2063 u112 112),Z6714,(R Z2063 u112 112),(R Z2063 u112 112)⟩,⟨(R u57 Z3106 57),Z7354,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3390,Z7710,(R u1 Z45 1)⟩,⟨Z777,(R Z4580 u124 124),Z777,Z777⟩,⟨Z1529,Z6112,Z1529,Z1529⟩,⟨(R u47 Z2444 47),Z6891,(R u47 Z2444 47),(R u47 Z2444 47)⟩⟩,⟨⟨(R Z297 u86 86),Z3668,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u91 Z977 91),(R Z4822 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6261,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7045,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z482,Z3883,Z482,Z482⟩,⟨Z1194,Z5229,Z1194,Z1194⟩,⟨(R u101 Z1898 101),(R Z6481 u54 54),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u128 Z2905 128),Z7207,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z645,(R Z4244 u124 124),Z645,Z645⟩,⟨(R u91 Z1378 91),Z5966,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),Z6739,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3158,Z7424,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3449,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z808,(R (R Z4664 u112 112) u124 124),Z808,Z808⟩,⟨(R u27 Z1558 27),(R Z6160 u54 54),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2568 116),Z6921,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z352,Z3754,Z352,Z352⟩,⟨(R u116 Z1022 116),(R Z4864 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1786,Z6306,Z1786,Z1786⟩,⟨Z2807,Z7073,Z2807,Z2807⟩⟩,⟨⟨Z512,(R Z4012 u8 8),Z512,Z512⟩,⟨(R u22 Z1216 22),Z5353,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1958,Z6503,Z1958,Z1958⟩,⟨(R u121 Z2942 121),Z7255,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z682,Z4372,Z682,Z682⟩,⟨(R u27 Z1396 27),Z5992,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2198 108),Z6767,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u128 (R u110 Z3198 110) 128),Z7459,(R u128 (R u110 Z3198 110) 128),(R u128 (R u110 Z3198 110) 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3563,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4732,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1597 91),Z6189,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,Z6949,Z2592,Z2592⟩⟩,⟨⟨Z395,Z3792,Z395,Z395⟩,⟨(R u22 (R u21 Z1047 21) 22),Z4991,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨Z1845,Z6342,Z1845,Z1845⟩,⟨Z2843,Z7116,Z2843,Z2843⟩⟩,⟨⟨Z576,Z4104,Z576,Z576⟩,⟨(R Z1253 u86 86),Z5547,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u101 Z2000 101),Z6570,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2978 121),Z7311,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4444 u112 112),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1447,Z6038,Z1447,Z1447⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6795,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨(R u128 Z3305 128),Z7523,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43028 ok43028)
