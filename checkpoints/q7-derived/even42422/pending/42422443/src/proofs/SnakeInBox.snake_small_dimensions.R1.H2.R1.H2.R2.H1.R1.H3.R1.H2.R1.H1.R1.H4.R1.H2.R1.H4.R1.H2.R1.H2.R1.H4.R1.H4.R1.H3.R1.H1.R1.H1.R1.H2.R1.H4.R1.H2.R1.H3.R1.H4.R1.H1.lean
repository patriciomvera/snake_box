import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s32267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 1116999921649516590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 8412471988117571960860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 9298276029010826690656) (lf 1925227) (lf 1925227))) (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (node (lf 130853629116558) (lf 1117002668079775816) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295916691) (lf 9150359766565317345310) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 78074452492296) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309074) (lf 954846693215076376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705081) (lf 774702708455473176) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 9150611973642008690728) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672658288700) (lf 140747824168986) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120958896808090) (lf 1116979578335592478) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100905971869) (lf 1135012668878323776) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838175) (lf 8486403089496225153070) (lf 8657838175) (lf 8657838175)) (node (lf 17249018081) (lf 8117450182627737239578) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1035935128759353396) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 8264925057125391384604) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441399517228) (lf 12013649934) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7379454317793767399556) (lf 3506559) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 417811) (lf 1117009268907638868) (lf 417811) (lf 417811)) (node (lf 14295916693) (lf 9298185920734395400222) (lf 14295916693) (lf 14295916693)) (node (lf 7852564533) (lf 7231790284410349322248) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642887) (lf 878288799225069596) (lf 14429642887) (lf 14429642887)) (node (lf 4228341787) (lf 1144000076923781148) (lf 4228341787) (lf 4228341787)) (node (lf 53332555817045) (lf 8412526040109193527340) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 108864805060676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581552459926) (lf 954870334661230632) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 1117015862554853472) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 9298194936729743179822) (lf 15772459235) (lf 15772459235)) (node (lf 3326217) (lf 8707854102468317904964) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 3959808045) (lf 1026927929907249210) (lf 3959808045) (lf 3959808045)) (node (lf 1794243) (lf 9371810766343270563868) (lf 1794243) (lf 1794243)) (node (lf 13503516619794991923246) (lf 14899634270) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731956873) (lf 102264246198330) (lf 9731956873) (lf 9731956873)) (node (lf 134702859460757) (lf 1144031966183538774) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248573974) (lf 8486285992607378423848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2040055) (lf 8781641045777941495816) (lf 2040055) (lf 2040055))) (node (node (lf 32437673631771) (lf 1008913529384468508) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 1035920282936459304) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008927827197329564) (lf 8265042159511796252716) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140204578824415) (lf 130856782774366) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10625756967207314882584) (lf 878300894926897196) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 8657575997) (lf 6346436649659320827928) (lf 8657575997) (lf 8657575997)) (node (lf 134706081079461) (lf 9371846814931498893376) (lf 134706081079461) (lf 134706081079461)) (lf 3195163))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 1116998270033264704) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972615) (lf 9371954881531346681884) (lf 14966972615) (lf 14966972615)) (node (lf 2105583) (lf 1071955127135223822) (lf 2105583) (lf 2105583))) (node (node (lf 83417800140907063963435012) (lf 136352529252472) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466535) (lf 1135032463510175844) (lf 1466535) (lf 1466535)) (node (lf 16711868569) (lf 8265042157312772997160) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 103364025614356) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378261) (lf 878300893987373086) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187741) (lf 954858788178526254) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862871) (lf 9371954890327439704108) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926620958785) (lf 6936714443421567451156) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274414894044227608580) (lf 1135001673426501676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1859779) (lf 6198817663272125448220) (lf 1859779) (lf 1859779)) (node (lf 1108016365720617126) (lf 9298167929425630068808) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309867)))) (node (node (node (node (lf 548871) (lf 3440955) (lf 548871) (lf 548871)) (node (lf 3154452519) (lf 864790093830291508) (lf 3154452519) (lf 3154452519)) (node (lf 127007083520135) (lf 6420241642551826022428) (lf 127007083520135) (lf 127007083520135)) (node (lf 876643) (lf 9372081021903331885156) (lf 876643) (lf 876643))) (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485289) (lf 1144024265844047944) (lf 3154485289) (lf 3154485289)) (node (lf 8043744303020015894674) (lf 8264952079822667284510) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 103363220307976) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 711654512695427100) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 9298194933431208296488) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768221) (lf 120957285662756) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6375596059) (lf 1144021518340046878) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808194401697948) (lf 1117002668415320136) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321437) (lf 8265096203806836424750) (lf 15101321437) (lf 15101321437)) (node (lf 3195139) (lf 7305757420083579682852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 335909) (lf 1135014320561684532) (lf 335909) (lf 335909)) (node (lf 1646789) (lf 8264952078723155656732) (lf 1646789) (lf 1646789)) (node (lf 16980484331) (lf 16577151002) (lf 16980484331) (lf 16980484331))) (node (node (lf 1215997190170861574) (lf 107212585435160) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466515) (lf 1144030866671910996) (lf 1466515) (lf 1466515)) (node (lf 16443482325) (lf 7379472340983537303592) (lf 16443482325) (lf 16443482325)) (node (lf 16712114389) (lf 8707529810309797806088) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910025) (lf 783712106397941788) (lf 1677910025) (lf 1677910025)) (node (lf 1126004373065261234) (lf 1026907586123563038) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725987057693) (lf 7822257251347178405932) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 130855037943876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080612377) (lf 1026913083346157608) (lf 2080612377) (lf 2080612377)) (node (lf 12953575583) (lf 1135032460087623780) (lf 12953575583) (lf 12953575583)) (node (lf 15772442787) (lf 9298023803242437673012) (lf 15772442787) (lf 15772442787)) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3293533) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966965370924) (lf 1135009370007896122) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925259) (lf 8486403079600620503068) (lf 1925259) (lf 1925259)) (node (lf 17114718443) (lf 15838666860) (lf 17114718443) (lf 17114718443))) (node (node (lf 1812111379) (lf 109960827592776) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 1035951072684589152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 7084360464600666636328) (lf 14967038103) (lf 14967038103)) (node (lf 2039929) (lf 84671925010446) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930962) (lf 1035935127148740636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977629) (lf 783720902826508332) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 9371846803936382615596) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 140753461313646) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 878307491996762156) (lf 303139) (lf 303139)) (node (lf 141300197744829) (lf 8264898033328603856920) (lf 141300197744829) (lf 141300197744829)) (node (lf 1099008066820260004) (lf 9298167925027583557696) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326235))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (node (lf 129754989961380) (lf 1144019867797536832) (lf 129754989961380) (lf 129754989961380)) (node (lf 14966972559) (lf 9150620974244193681436) (lf 14966972559) (lf 14966972559)) (node (lf 958547) (lf 882803943590625306) (lf 958547) (lf 958547))) (node (node (lf 99516339626131) (lf 139651064135806) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023615) (lf 1117019164512288870) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 9298059825442386935848) (lf 16711852233) (lf 16711852233)) (node (lf 17114816731) (lf 122055723565076) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237069845) (lf 900806796221415454) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021045) (lf 1135002773273673774) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 9372062976718496792620) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249067261) (lf 7231970434992514236436) (lf 17249067261) (lf 17249067261))) (node (node (lf 99517413499043) (lf 864786795295408174) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953868501719538221060) (lf 8264852999531353325596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913040425) (lf 9371972920119112007752) (lf 6913040425) (lf 6913040425)) (lf 3244337)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745435815) (lf 954862086377865268) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 7822194192156302082076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 9127780360) (lf 16846266603) (lf 16846266603))) (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (node (lf 1369129474180087848) (lf 963886881576763476) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 51132995510293) (lf 8412580075608140677150) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 122054918258696) (lf 2007157) (lf 2007157))) (node (node (lf 84023517438318590189256710) (lf 1035935126880305176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 864776900026302492) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 9372080988917983051816) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719085) (lf 140748495257636) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87421577519247) (lf 810740301231980584) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 1026937272937513044) (lf 4362592315) (lf 4362592315)) (node (lf 17248821471) (lf 9150593962542034059310) (lf 17248821471) (lf 17248821471)) (node (lf 3514795) (lf 8117459195324550135844) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 878307492936286266) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 9150422815860589019164) (lf 745551) (lf 745551)) (node (lf 16980484325) (lf 13153894451) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593105864873598982) (lf 107212988088350) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93091568025198314593337380) (lf 1026938375871692886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 8412490009113151242280) (lf 16443416725) (lf 16443416725)) (node (lf 16980549813) (lf 8707556831907562078216) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 878304192388087836) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 774711504548495400) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 9371783753541599313964) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023726687) (lf 129755660517446) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6509813785) (lf 1116985075893731368) (lf 6509813785) (lf 6509813785)) (node (lf 17114325179) (lf 1144052853481914492) (lf 17114325179) (lf 17114325179)) (node (lf 7315693637) (lf 8486511179185817124916) (lf 7315693637) (lf 7315693637)) (lf 3178773))) (node (node (node (lf 1543577607) (lf 3277151) (lf 1543577607) (lf 1543577607)) (node (lf 368677) (lf 954870336271843392) (lf 368677) (lf 368677)) (node (lf 5302181903) (lf 8412670146501176623132) (lf 5302181903) (lf 5302181903)) (node (lf 17114718415) (lf 15972884590) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 117660831580246) (lf 14161191059) (lf 14161191059)) (node (lf 516119) (lf 1135030264486920288) (lf 516119) (lf 516119)) (node (lf 14430150857) (lf 9371783751342576058408) (lf 14430150857) (lf 14430150857)) (node (lf 17249018041) (lf 108861181181966) (lf 17249018041) (lf 17249018041))) (node (node (lf 120407194820755) (lf 1135014318951071772) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311901) (lf 954857688666898476) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701855) (lf 9298113870836938735660) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 8117306060842591354894) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1351717) (lf 1008900883859898412) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 8412490000317058220056) (lf 140750441922748) (lf 140750441922748)) (node (lf 1099008066820014244) (lf 9372081002112122585152) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277089))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 40134926082057) (lf 40134926082057)) (node (lf 909359) (lf 963880280748900424) (lf 909359) (lf 909359)) (node (lf 1843401) (lf 6346436652957855711262) (lf 1843401) (lf 1843401)) (node (lf 2023669) (lf 1112511166368432188) (lf 2023669) (lf 2023669))) (node (node (lf 117108525703317) (lf 756688309610414104) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361316282518) (lf 1144040762276560998) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 9298113868637915480104) (lf 15101141145) (lf 15101141145)) (node (lf 9372081034554964132026) (lf 90170288537626) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241624093) (lf 963857191004717086) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138605) (lf 1008908580776837178) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 8412526041208705155118) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249067233) (lf 8707754996888236507156) (lf 17249067233) (lf 17249067233))) (node (node (lf 125905692598437) (lf 963865987097739310) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276696404162) (lf 6346436651858344083484) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121000009) (lf 9372081006510169096264) (lf 8121000009) (lf 8121000009)) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 1008913530995081268) (lf 15503515811) (lf 15503515811)) (node (lf 4899528713) (lf 9150359765465805717532) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 806234502379896840) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 167130062749736) (lf 1026937276360065108) (lf 167130062749736) (lf 167130062749736)) (node (lf 12544308434414017740820) (lf 9150593953745941037086) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131061) (lf 5460875831733246869512) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429659287) (lf 1135014318682636312) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 1026906486611935260) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 9150368781461153497132) (lf 14698569883) (lf 14698569883)) (node (lf 141304224653501) (lf 122058407919676) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122606218043535) (lf 878307491728326696) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 1026938372449140822) (lf 4228341807) (lf 4228341807)) (node (lf 2105569) (lf 9150611976940543574062) (lf 2105569) (lf 2105569)) (node (lf 3211529) (lf 8117450201319434911804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 4630585349) (lf 4630585349)) (node (lf 92919873962120) (lf 963872584167505978) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695939) (lf 8265006121918684200988) (lf 1695939) (lf 1695939)) (node (lf 1135037413930598572) (lf 13289021510) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7600770206283894702214) (lf 107213927612460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447573) (lf 1117010368419266646) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470535) (lf 9371720700947792756776) (lf 52232641470535) (lf 52232641470535)) (node (lf 991351) (lf 8707745983091911983112) (lf 991351) (lf 991351))) (node (node (lf 12416393365) (lf 900827138327379996) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 900812294115098664) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890928797) (lf 9150449846254446313516) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457101795695841518534718) (lf 129757136912476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6510092317) (lf 1144006673658003496) (lf 6510092317) (lf 6510092317)) (node (lf 1581121) (lf 7084252369413516525592) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 9371846811632964010042) (lf 130307497681093) (lf 130307497681093)) (lf 3227927))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 7315365933) (lf 1026926277485690944) (lf 7315365933) (lf 7315365933)) (node (lf 1695943) (lf 9371909845535072895004) (lf 1695943) (lf 1695943)) (node (lf 140203773255855) (lf 806234502782550030) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29139004497941) (lf 125357412974692) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515687) (lf 1035953271707844708) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 8486367057400671240232) (lf 16711950551) (lf 16711950551)) (node (lf 8389615723) (lf 130851414065166) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618172539944263818) (lf 774706006654812190) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570745373) (lf 1035922481959714860) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664186958) (lf 9371909854331165917228) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023611969) (lf 6051225691885624573972) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894341157) (lf 1035922481624170540) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 9150593950447406153752) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 9371909869724328706120) (lf 131407143297191) (lf 131407143297191)) (lf 3309861))) (node (node (node (lf 79791760605869319544422404) (lf 3359091) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384938639) (lf 1026930675532202056) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159128375440) (lf 7822194193255813709854) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007219) (lf 1153030368271532102) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 864774700667502616) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 1144050657881211000) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 9150593959243499175976) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889492541) (lf 120956614574106) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719730843) (lf 1026907585788018718) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472877) (lf 954868683783176256) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 8412580084404233699374) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751809) (lf 8117306067439661121562) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125906229436549) (lf 1026927929101942830) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 7084306414808068325404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621361843396968520) (lf 9298276022413756923988) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 1135002772938129454) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8486258964412544385052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 9372063005305799114848) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325703) (lf 3408249) (lf 92919001325703) (lf 92919001325703)) (node (lf 130854635823246) (lf 1117002671837872200) (lf 130854635823246) (lf 130854635823246)) (node (lf 14698602707) (lf 9371720695450234617886) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 81372987424776) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 954870333587488792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 783709907710230552) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 9298185926231953539112) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 103365099356196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120958896808084) (lf 1116999920575774750) (lf 120958896808084) (lf 120958896808084)) (node (lf 139100905906333) (lf 1144019868133081152) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838173) (lf 9150485876150976970798) (lf 8657838173) (lf 8657838173)) (node (lf 17249018049) (lf 8191345245313766752282) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 1116991672963498036) (lf 2751782921) (lf 2751782921)) (node (lf 1646791) (lf 9150368772665060474908) (lf 1646791) (lf 1646791)) (node (lf 13429788191944845590572) (lf 16577052686) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171595) (lf 3178881) (lf 1171595) (lf 1171595)) (node (lf 1482931) (lf 1135023663659057236) (lf 1482931) (lf 1482931)) (node (lf 121510330785989) (lf 9371972897029367824414) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852433461) (lf 7305577260705321746440) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 756690508633669660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 783713206245113886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 9297969755648862617644) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 120959433146436) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552459918) (lf 963862688562855976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 1135030261064368224) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 9371981913024715604014) (lf 15369789603) (lf 15369789603)) (node (lf 3162383) (lf 9445795923012080205892) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (node (lf 7181033517) (lf 1035930178205564986) (lf 7181033517) (lf 7181033517)) (node (lf 1925315) (lf 7822320292945868685340) (lf 1925315) (lf 1925315)) (node (lf 13503584176538449985582) (lf 16577708126) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9731948680) (lf 107214867136570) (lf 9731948680) (lf 9731948680)) (node (lf 134702322458773) (lf 1026943869671735392) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038163) (lf 9150368779262130241576) (lf 14967038163) (lf 14967038163)) (node (lf 2089207) (lf 8707863076682223829000) (lf 2089207) (lf 2089207))) (node (node (lf 10404224882845128286226) (lf 1026906486276390940) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860077) (lf 1116985076229275688) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520860) (lf 8412616112101741101100) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 140203773386943) (lf 140752387571806) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1297089473536049180) (lf 837764098019508268) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8657575997) (lf 6420223625954293252120) (lf 8657575997) (lf 8657575997)) (node (lf 130307497435301) (lf 8412724209487914467392) (lf 130307497435301) (lf 130307497435301)) (lf 3244315))) (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (node (lf 12617883812) (lf 1116999922857476160) (lf 12617883812) (lf 12617883812)) (node (lf 16040714439) (lf 9150611967044938924060) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 1153019920428040206) (lf 2105581) (lf 2105581))) (node (node (lf 83418980732527781374738436) (lf 138548129915004) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466519) (lf 1144039659006836836) (lf 1466519) (lf 1466519)) (node (lf 15101239497) (lf 8412616109902717845544) (lf 15101239497) (lf 15101239497)) (node (lf 16980599003) (lf 107762072190996) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878299) (lf 837756401438113822) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472891) (lf 1008901983707070510) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025162911) (lf 9150611975841031946284) (lf 123710025162911) (lf 123710025162911)) (node (lf 14167680482238421270592) (lf 7231862348601457147924) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 95119098552483) (lf 1135001672419401772) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 7084261378811794538524) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 9371954905720602493000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 878307492533633076) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093634) (lf 6862963500321660567580) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1007723) (lf 9372081032898448162936) (lf 1007723) (lf 1007723))) (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362461229) (lf 1144024264971190339) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 7379562407478526738462) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 107761266884616) (lf 1859763) (lf 1859763))) (node (node (lf 2080579607) (lf 1026904287253135384) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 756690508969213980) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 9371981909726180720680) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 122056797306916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6375596055) (lf 774711504212951080) (lf 6375596055) (lf 6375596055)) (node (lf 9298023808194401632412) (lf 1135017066924834888) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345490653) (lf 8265105211006091182126) (lf 141302345490653) (lf 141302345490653)) (node (lf 3318163) (lf 8117450188125295378468) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 1144013270727770164) (lf 2751766537) (lf 2751766537)) (node (lf 13490495625) (lf 9297969746852769595420) (lf 13490495625) (lf 13490495625)) (node (lf 15906726061) (lf 12013830180) (lf 15906726061) (lf 15906726061))) (node (node (lf 1216014782356905990) (lf 85771571781660) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1482805) (lf 1008923973604081750) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 7822194198753371848744) (lf 14832803989) (lf 14832803989)) (node (lf 16712114357) (lf 9445399573259522048008) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677893641) (lf 810733704162213916) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029082) (lf 1116979578671136798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 8412553061706957799468) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 140750642741316) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362330141) (lf 1026927928699289640) (lf 4362330141) (lf 4362330141)) (node (lf 17114341567) (lf 1144039659342381156) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 8265042163909842763828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3342685) (lf 13221798021) (lf 13221798021)) (node (lf 1342130966965354530) (lf 900825487919087680) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1053962173398139018) (lf 9150485866255372320796) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 16040943791) (lf 16577822828) (lf 16040943791) (lf 16040943791))) (node (node (lf 82814444134824463330082835) (lf 109964250185800) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 1117015862219309152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 8264952085320225423400) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 90169483231246) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87421711769747) (lf 1116978478823964700) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311925) (lf 837764098355052588) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701915) (lf 7896161321232462676012) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881518900173848766) (lf 5682263785514463297550) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11208532131) (lf 900814492802809900) (lf 11208532131) (lf 11208532131)) (node (lf 106115624304824) (lf 8412471985918548705304) (lf 106115624304824) (lf 106115624304824)) (node (lf 1062975421309026468) (lf 9371954901322555981888) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178785))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961380) (lf 1144021520621748288) (lf 129754989961380) (lf 129754989961380)) (node (lf 16040714383) (lf 9298194926834138529820) (lf 16040714383) (lf 16040714383)) (node (lf 1007699) (lf 1112511164086730778) (lf 1007699) (lf 1007699))) (node (node (lf 117108525670547) (lf 702645114081869848) (lf 117108525670547) (lf 117108525670547)) (node (lf 1368215) (lf 1135033559263707238) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 9371846801737359360040) (lf 14295834777) (lf 14295834777)) (node (lf 17114816699) (lf 129752305074196) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569883) (lf 900827138461597726) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399599773) (lf 1144009972528431150) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699612319) (lf 9372080991117006307372) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304359002337) (lf 7305793440084505690132) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229436579) (lf 900815592314437678) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940559313576148996) (lf 8412426952121298173980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121016393) (lf 9150620998433449492552) (lf 8121016393) (lf 8121016393)) (lf 3260721)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 963869285632622644) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 8264916049926136627228) (lf 1646665) (lf 1646665)) (node (lf 16040943843) (lf 16577003528) (lf 16040943843) (lf 16040943843))) (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 167128854790184) (lf 1008922874092453972) (lf 167128854790184) (lf 167128854790184)) (node (lf 12544308438262509879364) (lf 8486403080700132130846) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389599349) (lf 129751499767816) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893331) (lf 1116976279800709144) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 900805697045331996) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 7379481350381815316524) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719069) (lf 107764756545596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014032031887) (lf 878300894658461736) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 1135023663994601556) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 9298167915131978907694) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 8781641061171104284708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 900822189384204346) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 9297996768450533867548) (lf 876623) (lf 876623)) (node (lf 15906676909) (lf 13154803780) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365063) (lf 92368641548328) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 1035945571368353878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 8486276985408123666472) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 6936714436824497684488) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893321) (lf 864776899690758172) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026805) (lf 783718703803252776) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441811996) (lf 7379562415175108132908) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138711704186634747998) (lf 130855172161606) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6510092319) (lf 1116999921246863400) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 5829873772398985314328) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 9371954894725486215220) (lf 7315693605) (lf 7315693605)) (lf 3195157))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 499757) (lf 963875882702389312) (lf 499757) (lf 499757)) (node (lf 7449862223) (lf 9150539909450900865052) (lf 7449862223) (lf 7449862223)) (node (lf 17114718383) (lf 16577839214) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 123154967126112) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 1144037459983581280) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 7379562412976084877352) (lf 16711868629) (lf 16711868629)) (node (lf 1153058410315284664) (lf 120955809267726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120409073901723) (lf 1144000076588236828) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661785629) (lf 963864887921655852) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451415) (lf 9371900847131911159852) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841345) (lf 7231970431693979353102) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 29140078370853) (lf 1008913530458210348) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922744) (lf 9297933715856727310360) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 8265096218100487585864) (lf 1892455) (lf 1892455)) (lf 3326241))) (node (node (node (lf 9740061028098481635332) (lf 3285391) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449468967) (lf 963880284506996808) (lf 7449468967) (lf 7449468967)) (node (lf 15101141137) (lf 7084306415907579953182) (lf 15101141137) (lf 15101141137)) (node (lf 2056437) (lf 1071960077420576828) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190661) (lf 878294296514854936) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 1135043454868357240) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 8412679160297501147176) (lf 16711950489) (lf 16711950489)) (node (lf 2072701) (lf 103364428267546) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 963877533244899358) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138589) (lf 1116994971833925690) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 8486313017503677579310) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17249067201) (lf 8781541973183208931348) (lf 17249067201) (lf 17249067201))) (node (node (lf 125906229469349) (lf 1008901983371526190) (lf 125906229469349) (lf 125906229469349)) (node (lf 954873085387358340) (lf 6420223628153316507676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8120999977) (lf 8412724220483030745172) (lf 8120999977) (lf 8120999977)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 1026919680415924276) (lf 15503581351) (lf 15503581351)) (node (lf 4899512329) (lf 9297933718055750565916) (lf 4899512329) (lf 4899512329)) (node (lf 68726792429613) (lf 1062947927477813256) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466419) (lf 1035944471856726100) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 9298167906335885885470) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566565) (lf 7305550239107557474312) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 1143997877564981272) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 1035913685866692636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846119067) (lf 6862999537914772619308) (lf 16846119067) (lf 16846119067)) (node (lf 141304224522429) (lf 129754989428796) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122608365592719) (lf 900812293779554344) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 1144031962760986710) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 9298185929530488422446) (lf 6913040483) (lf 6913040483)) (node (lf 3227913) (lf 8781532987974186729532) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 1008908580441292858) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794255) (lf 8412580074508629049372) (lf 1794255) (lf 1794255)) (node (lf 1957999) (lf 16577511494) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 95667176431662) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 1135024763170685014) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 7084333443002902364200) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040503) (lf 9445615746041636225032) (lf 1040503) (lf 1040503))) (node (node (lf 12416393353) (lf 954848892238331932) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 954855489643642920) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218653) (lf 9298023798844391161900) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985951) (lf 130856648556636) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6510092313) (lf 1144021519011135528) (lf 6510092313) (lf 6510092313)) (node (lf 532543) (lf 8264843990133075312664) (lf 532543) (lf 532543)) (node (lf 130307497681061) (lf 8265042170506912530496) (lf 130307497681061) (lf 130307497681061)) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 4094009381) (lf 1026927930309902400) (lf 4094009381) (lf 4094009381)) (node (lf 1827023) (lf 8412724189696705167388) (lf 1827023) (lf 1827023)) (node (lf 9372022478413690945710) (lf 882803942785318926) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46731190542357) (lf 126453502009446) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515671) (lf 1117018061242564708) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 9150449844055423057960) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 140747018862606) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 783713205909569566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899919622172) (lf 1116987275252531244) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105784551419033653416149022) (lf 8412724198492798189612) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590881) (lf 7231817312605183361044) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88255274414894044227608610) (lf 1035935128222482476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 9298167903037351002136) (lf 1614019) (lf 1614019)) (node (lf 1108016365720846534) (lf 8412724213885960978504) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3326245))) (node (node (node (lf 9740205152083657170950) (lf 3391859) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458745999) (lf 1026930679290298440) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 7895981169550786134046) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1071986465699643500) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283269) (lf 878307490654584856) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120639541) (lf 1144052853146370172) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 9298167911833444024360) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889361469) (lf 122056126218266) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730837) (lf 1026927928028200990) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 1008911879311720512) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 8486367060699206123566) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 7231970438291049119770) (lf 17249050849) (lf 17249050849))) (node (node (lf 6641602578041397330052) (lf 1035923581135798318) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 7379454319987958022172) (lf 1630279) (lf 1630279)) (node (lf 1621361843396968488) (lf 9298185957018279116896) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3359031))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 1135014320159031342) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 9150341751067296202780) (lf 127008023060679) (lf 127008023060679)) (node (lf 893035) (lf 9372081019704308629600) (lf 893035) (lf 893035))) (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664227982) (lf 1135017066589290568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 7379481342685233922078) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 84671522357256) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957683957892) (lf 963853892469833752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639513) (lf 864774701003046936) (lf 8120639513) (lf 8120639513)) (node (lf 6376104027) (lf 9371972902526925963304) (lf 6376104027) (lf 6376104027)) (node (lf 114852565098911132447113276) (lf 107763145932836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 1134993976845107230) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 1008916277358231624) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1585337444088922204) (lf 9298059828740921819182) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17248821441) (lf 9445723842328297963546) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 1116999922052169780) (lf 3825541157) (lf 3825541157)) (node (lf 13490512009) (lf 6862999529118679597084) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399468076) (lf 16577101844) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1269899) (lf 3309953) (lf 1269899) (lf 1269899)) (node (lf 1532083) (lf 1135023667417153620) (lf 1532083) (lf 1532083)) (node (lf 121510330785941) (lf 6862963506918730334248) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980582645) (lf 8117233999950018412552) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 878294296783290396) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 963857191340261406) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 7084387488397454164012) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 122058944790596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552427150) (lf 1008898684836642856) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575611) (lf 1144037460319125600) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 7084387492795500675124) (lf 15772475619) (lf 15772475619)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3195229) (lf 13221568645) (lf 13221568645)) (node (lf 1342104577880981538) (lf 1116994971498381370) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925339) (lf 8265042150715703230492) (lf 1925339) (lf 1925339)) (node (lf 13503584176538181550126) (lf 15838576691) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1204243) (lf 105562781081664) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1026943873429831776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134471) (lf 9297942731852075089960) (lf 14430134471) (lf 14430134471)) (node (lf 2023655) (lf 9445795890026731372552) (lf 2023655) (lf 2023655))) (node (node (lf 10404368998033204142098) (lf 1026927927893983260) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860061) (lf 1134999474738790440) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 9150485875051465343020) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099734106334) (lf 130857722298476) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1297089473536049176) (lf 878304193461829676) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 532537) (lf 6862945483724127797272) (lf 532537) (lf 532537)) (node (lf 134705543946405) (lf 8486511185782886891584) (lf 134705543946405) (lf 134705543946405)) (lf 3277083))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 15839109284) (lf 1135012668542779456) (lf 15839109284) (lf 15839109284)) (node (lf 13893165199) (lf 9298185919634883772444) (lf 13893165199) (lf 13893165199)) (node (lf 17181819116) (lf 882803943187972116) (lf 17181819116) (lf 17181819116))) (node (node (lf 86321931657363) (lf 138551552508028) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564839) (lf 1144039662764933220) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 8486403086197690269736) (lf 16711950549) (lf 16711950549)) (node (lf 16980598971) (lf 108861583835156) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361947) (lf 864777999202385950) (lf 6241361947) (lf 6241361947)) (node (lf 103916399665325) (lf 1035923581471342638) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862815) (lf 9371972904725949218860) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680482238152835136) (lf 8117306064141126238228) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 99517145063587) (lf 1144008872681259052) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042054213) (lf 7379409283991684235292) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121016421) (lf 8486529204579442917448) (lf 8121016421) (lf 8121016421)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 900818890849321012) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 7084324429206577840156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 9127223304) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362461225) (lf 1144024269602144328) (lf 4362461225) (lf 4362461225)) (node (lf 51132995625029) (lf 7822284265248361283614) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 108860778528776) (lf 1728691) (lf 1728691))) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 774704907478728732) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 9298275998224501112872) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180221) (lf 129753378816036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6375596047) (lf 878296496611885096) (lf 6375596047) (lf 6375596047)) (node (lf 9298010295745849426076) (lf 1144024266179592264) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1843423) (lf 8412724199592309817390) (lf 1843423) (lf 1843423)) (node (lf 3416479) (lf 8707745998485074772004) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 466985) (lf 1144021519816441908) (lf 466985) (lf 466985)) (node (lf 13490495625) (lf 7084387479601361141788) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639781) (lf 16577232932) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1216014783430647814) (lf 107212853870620) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 33538930286613) (lf 1008923977362178134) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443416773) (lf 7895981175048344272936) (lf 16443416773) (lf 16443416773)) (node (lf 16980549861) (lf 7231817306008113594376) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410057) (lf 878300893853155356) (lf 3825410057) (lf 3825410057)) (node (lf 1126003273486450842) (lf 1134993977180651550) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492374438441861204) (lf 9150422824656682041388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872510601273245884) (lf 120959567364166) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6509813789) (lf 1035920282600914984) (lf 6509813789) (lf 6509813789)) (node (lf 12819325103) (lf 1135043455203901560) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 9371846808334429126708) (lf 1876069) (lf 1876069)) (lf 3326223))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370914) (lf 900827140743299136) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6375989319) (lf 9298059818845317169180) (lf 6375989319) (lf 6375989319)) (node (lf 17114718439) (lf 15972810803) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 116561319952468) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1117015865977405536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 7379535391378320605224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 103363622961166) (lf 17249018101) (lf 17249018101))) (node (node (lf 102815008792731) (lf 1116999920441557020) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221912093) (lf 864785696119324716) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701911) (lf 8265096202707324796972) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105473) (lf 6051198666989325418510) (lf 2105473) (lf 2105473))) (node (node (lf 15235063971) (lf 900827139401121836) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151800) (lf 9150341748868272947224) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099004218327990436) (lf 9298276011418640646208) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211553))) (node (node (node (lf 7305658333200028598407) (lf 3162479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 954873081494143048) (lf 1433647) (lf 1433647)) (node (lf 1695945) (lf 9298275991627431346204) (lf 1695945) (lf 1695945)) (node (lf 1007667) (lf 882803944261713956) (lf 1007667) (lf 1007667))) (node (node (lf 117110136283283) (lf 878287699444989976) (lf 117110136283283) (lf 117110136283283)) (node (lf 2023591) (lf 1135033563021803622) (lf 2023591) (lf 2023591)) (node (lf 16711852185) (lf 8265096200508301541416) (lf 16711852185) (lf 16711852185)) (node (lf 16846250171) (lf 130851816718356) (lf 16846250171) (lf 16846250171))) (node (node (lf 4093878293) (lf 954849991749959710) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021037) (lf 1008905282241953844) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 7379508373079091216430) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002305) (lf 8117450179329202356244) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517413531813) (lf 900827139535339566) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910645915652) (lf 9150296715071022415900) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121016361) (lf 9371981927318366765128) (lf 8121016361) (lf 8121016361)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 1008905281906409524) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 8412490002516081475612) (lf 4899528773) (lf 4899528773)) (node (lf 16846282987) (lf 806222407751811080) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (node (lf 167130062766124) (lf 1008922877850550356) (lf 167130062766124) (lf 167130062766124)) (node (lf 12544200348022960848916) (lf 9371846796239801221150) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121131109) (lf 130851011411976) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671562903) (lf 1116999920173121560) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 954848892573876252) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 8264925065921484406828) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719037) (lf 108864268189756) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606218076303) (lf 837761898996252712) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 1144030863249358932) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 9371954891426951331886) (lf 17248821469) (lf 17248821469)) (node (lf 3383707) (lf 9445795905419894161444) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 900827140340645946) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876635) (lf 7379562406379015110684) (lf 876635) (lf 876635)) (node (lf 16980484269) (lf 13154312260) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938927759) (lf 107213659177000) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568007182266614972436) (lf 1035945575126450262) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 9150359772062875484200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 7231862342004387381256) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094446217) (lf 878307490923020316) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026797) (lf 837761899331797032) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766869) (lf 8265006130714777223212) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138711704186634747966) (lf 140750776959046) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4362313753) (lf 1134999474403246120) (lf 4362313753) (lf 4362313753)) (node (lf 17114325167) (lf 6198808653873847435288) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 9298023806540972556346) (lf 6778560549) (lf 6778560549)) (lf 3227925))) (node (node (node (lf 4764803079) (lf 3342687) (lf 4764803079) (lf 4764803079)) (node (lf 892973) (lf 1008911878976176192) (lf 892973) (lf 892973)) (node (lf 6375989263) (lf 9371900838335818137628) (lf 6375989263) (lf 6375989263)) (node (lf 131407411994799) (lf 17181335680) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 123158389719136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515699) (lf 1144037463741677664) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 8265006128515753967656) (lf 14430150809) (lf 14430150809)) (node (lf 2056315) (lf 122055320911886) (lf 2056315) (lf 2056315))) (node (node (lf 6862900449933387776138) (lf 1144021518205829148) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570810925) (lf 1008900884195442732) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451359) (lf 8265105209906579554348) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023808609) (lf 9445579720543152078862) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528357437477) (lf 1026915282369413164) (lf 55528357437477) (lf 55528357437477)) (node (lf 140750441906360) (lf 8265006119719660945432) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 9298113886230101524552) (lf 7449927751) (lf 7449927751)) (lf 3195173))) (node (node (node (lf 9740205143286557491204) (lf 3309935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468943) (lf 1008916277022687304) (lf 7449468943) (lf 7449468943)) (node (lf 1646737) (lf 7379454321087469649950) (lf 1646737) (lf 1646737)) (node (lf 2007267) (lf 891820490371940420) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 774702708119928856) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 1135043458626453624) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 8412724196293774934056) (lf 16711753881) (lf 16711753881)) (node (lf 70926889607261) (lf 107762474844186) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 103914386186389) (lf 1008893187278503966) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472885) (lf 1135009370343440442) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161129118) (lf 7379562416274619760686) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358772929) (lf 8191345242015231868948) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125905424130181) (lf 1008913530592428078) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026930679425286276) (lf 6641584557038233780252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778593321) (lf 8486511196778003169364) (lf 6778593321) (lf 6778593321)) (lf 3424565)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 1026927929504596020) (lf 15503515783) (lf 15503515783)) (node (lf 13490512069) (lf 9371720694350722990108) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399517284) (lf 1071955126732570632) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 434227) (lf 1035944475614822484) (lf 434227) (lf 434227)) (node (lf 14832804051) (lf 9371954882630858309662) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 5682263782215928414216) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642899) (lf 1144021517937393688) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1116978479159509020) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 7084360466799689891884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 130854501072956) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 855771350710796430) (lf 900827139132686376) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341883) (lf 1026943870007279712) (lf 8523341883) (lf 8523341883)) (node (lf 7181475939) (lf 9371972905825460846638) (lf 7181475939) (lf 7181475939)) (node (lf 3260681) (lf 9445615774628938547260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513416) (lf 1008913531397734458) (lf 101166412513416) (lf 101166412513416)) (node (lf 1925327) (lf 9150449837458353291292) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 14765416540) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7600842271574581174410) (lf 107214061830190) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 103915996881045) (lf 1135024766928781398) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672278) (lf 7379481348182792060968) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974951) (lf 8191246156226359771144) (lf 974951) (lf 974951))) (node (node (lf 828746454143238280) (lf 954870333855924252) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064504349) (lf 1008898685172187176) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053717661) (lf 9371810775139363586092) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887647) (lf 140752253354076) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1297071879068287000) (lf 783720902490964012) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8657575999) (lf 7084261376612771282968) (lf 8657575999) (lf 8657575999)) (node (lf 125909316706469) (lf 9150485886046581620800) (lf 125909316706469) (lf 125909316706469)) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 1035933476740448320) (lf 7315234853) (lf 7315234853)) (node (lf 1958095) (lf 9150593952646429409308) (lf 1958095) (lf 1958095)) (node (lf 17248936173) (lf 891811142040076302) (lf 17248936173) (lf 17248936173))) (node (node (lf 46732801155093) (lf 126456924602470) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023609) (lf 1117018065000661092) (lf 2023609) (lf 2023609)) (node (lf 16711868617) (lf 9298023796645367906344) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 84672327663636) (lf 8523833403) (lf 8523833403))) (node (node (lf 8043618172539877081226) (lf 783713201077731358) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 1135001673762045996) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664121374) (lf 9150593961442522431532) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590849) (lf 8117261028144852451348) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274378863047984037892) (lf 1116987274916986924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 9371954879332323426328) (lf 1630403) (lf 1630403)) (node (lf 1108016365720846502) (lf 8486511190180933402696) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162411))) (node (node (node (lf 9740205152083657170948) (lf 3539315) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 104465350049934) (lf 1035937874786959432) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430150867) (lf 8264916051025648255006) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 1112519965682810988) (lf 2023651) (lf 2023651))) (node (node (lf 6641530511650192507012) (lf 900803497686532120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543145) (lf 1144052856904466556) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 9371954888128416448552) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 68726792364093) (lf 129752707727386) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103364630364308) (lf 1035914785042776094) (lf 103364630364308) (lf 103364630364308)) (node (lf 103915996946589) (lf 1035933477075992640) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329693) (lf 8265042160611307880494) (lf 70925010329693) (lf 70925010329693)) (node (lf 17249050817) (lf 8191201130125690634266) (lf 17249050817) (lf 17249050817))) (node (node (lf 8412526040113757855906) (lf 1035935128356700206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630687899719) (lf 7822176177757792567324) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621351947657871400) (lf 9298194964217533874272) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3408183))))) (node (node (node (node (node (lf 286727) (lf 3391803) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 878304193998700596) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 9297915703657241051164) (lf 118210990497927) (lf 118210990497927)) (node (lf 909419) (lf 9150621013826612281444) (lf 909419) (lf 909419))) (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176664227982) (lf 1135017070347386952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 8264925058224903012382) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 90169080578056) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309060) (lf 1008889888743620632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 1116976280136253464) (lf 12953526453) (lf 12953526453)) (node (lf 6241869851) (lf 9150620980841263448104) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792886373586534460) (lf 108862657576996) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2080595983) (lf 1144001176099864606) (lf 2080595983) (lf 2080595983)) (node (lf 9298023808194401697964) (lf 1035937875122503752) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321437) (lf 9371846805035894243374) (lf 15101321437) (lf 15101321437)) (node (lf 9482770506747171569856) (lf 7231970443788607258660) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 1135006071473012788) (lf 2751766537) (lf 2751766537)) (node (lf 13490512009) (lf 7084360458003596869660) (lf 13490512009) (lf 13490512009)) (node (lf 15906726117) (lf 12013748250) (lf 15906726117) (lf 15906726117))) (node (node (lf 1171471) (lf 83572548526104) (lf 1171471) (lf 1171471)) (node (lf 1466531) (lf 1144030862913814612) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 7084324435803647606824) (lf 14832804037) (lf 14832804037)) (node (lf 16712114405) (lf 8191020976244990836744) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910037) (lf 774704907143184412) (lf 1677910037) (lf 1677910037)) (node (lf 855787295844221082) (lf 1008893187614048286) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555767837) (lf 7379535393577343860780) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 129755526299716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140077751713934) (lf 1008913530189774888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 1035953268285292644) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 9297996781644673400884) (lf 15504007331) (lf 15504007331)) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (node (lf 1342130966160048162) (lf 1116999922454822970) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794187) (lf 8412616103305648078876) (lf 1794187) (lf 1794187)) (node (lf 16040943847) (lf 15839158380) (lf 16040943847) (lf 16040943847))) (node (node (lf 1543675923) (lf 107215269789760) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1035951068926492768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 9371729708147047514152) (lf 14967038151) (lf 14967038151)) (node (lf 2023639) (lf 81373390077966) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426501156891) (lf 1035913685531148316) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738221977645) (lf 1144006673993547816) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135030266232471708) (lf 9298059827641410191404) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445881521099734106302) (lf 140753327095916) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1297089473536032792) (lf 864785695783780396) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1056833) (lf 7084306412609045069848) (lf 1056833) (lf 1056833)) (node (lf 1099008066820260036) (lf 9150593972437638709312) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293467))) (node (node (node (lf 13355835527) (lf 3260781) (lf 13355835527) (lf 13355835527)) (node (lf 15839232173) (lf 1135014321366990912) (lf 15839232173) (lf 15839232173)) (node (lf 16040845519) (lf 9371972895929856196636) (lf 16040845519) (lf 16040845519)) (node (lf 1007733) (lf 1112496870032703508) (lf 1007733) (lf 1007733))) (node (node (lf 99516071190675) (lf 139647641542782) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564823) (lf 1117019160754192486) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 9150485872852442087464) (lf 15101239449) (lf 15101239449)) (node (lf 17114816747) (lf 120956211920916) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537051025429) (lf 878307491057238046) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399665309) (lf 1116988374764159022) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 9298276000423524368428) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002361) (lf 8191093040436098662420) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125905424130211) (lf 878300895061114926) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940565910847266882) (lf 7895918118056491204636) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6913040457) (lf 9150611991234194735176) (lf 6913040457) (lf 6913040457)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 900827139937992756) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 7379472334386467536924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 12013600776) (lf 15906726115) (lf 15906726115))) (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362444841) (lf 963886877818667092) (lf 4362444841) (lf 4362444841)) (node (lf 64327672045637) (lf 8265006123018195828766) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056518695862450) (lf 120955406614536) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838725143) (lf 1035911486507892760) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 783712106733486108) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 9372062974519473537064) (lf 16846135515) (lf 16846135515)) (node (lf 139105067049149) (lf 130852890460196) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52228882915343) (lf 783718703467708456) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 1008922874427998292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821471) (lf 8486511175887282241582) (lf 17248821471) (lf 17248821471)) (node (lf 3449251) (lf 9445615761434799013924) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (node (lf 335881) (lf 864793392365174842) (lf 335881) (lf 335881)) (node (lf 1646729) (lf 8486340029205837201436) (lf 1646729) (lf 1646729)) (node (lf 139104127639725) (lf 12617932860) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1216014783430770703) (lf 86871083409438) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93089501971846011145191444) (lf 1026938372113596502) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295802005) (lf 8264916056523206393896) (lf 14295802005) (lf 14295802005)) (node (lf 16980549845) (lf 8117261021547782684680) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330428896601853558792) (lf 837755301926486044) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 1144001176435408926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839366271999406669852) (lf 9297996777246626889772) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089087) (lf 122059079008326) (lf 2089087) (lf 2089087))) (node (node (lf 4362330137) (lf 1035935127954047016) (lf 4362330137) (lf 4362330137)) (node (lf 12819325087) (lf 1144050654458658936) (lf 12819325087) (lf 12819325087)) (node (lf 6778806341) (lf 8412724202890844700724) (lf 6778806341) (lf 6778806341)) (lf 3522835))) (node (node (node (lf 1006706695) (lf 3211615) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 954868683447631936) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9371846795140289593372) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 15973376110) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 117657408987222) (lf 10403094675) (lf 10403094675)) (node (lf 466967) (lf 1135030260728823904) (lf 466967) (lf 466967)) (node (lf 15101255893) (lf 9297996775047603634216) (lf 15101255893) (lf 15101255893)) (node (lf 16712114361) (lf 107761669537806) (lf 16712114361) (lf 16712114361))) (node (node (lf 120407194837147) (lf 1134992877333479452) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311917) (lf 900814493138354220) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690001951) (lf 9150539918246993887276) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 8781343811501069385742) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1017911383462019235) (lf 954857688331354156) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231151800) (lf 9297915701458217795608) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074083391570215076) (lf 9372062987713613070400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244321))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 385039) (lf 954873085252239432) (lf 385039) (lf 385039)) (node (lf 1695889) (lf 9372062967922403770396) (lf 1695889) (lf 1695889)) (node (lf 111830139851395718072385586) (lf 1112496871106445348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516339658901) (lf 711652313336627224) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023575) (lf 1144040758518464614) (lf 2023575) (lf 2023575)) (node (lf 16711950537) (lf 8486457129393218813992) (lf 16711950537) (lf 16711950537)) (node (lf 16846119099) (lf 140747421515796) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241361941) (lf 954870333990141982) (lf 6241361941) (lf 6241361941)) (node (lf 139100906021021) (lf 954865385248292922) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 8264952088618760306734) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17249067257) (lf 8707745989688981749780) (lf 17249067257) (lf 17249067257))) (node (node (lf 95119098552453) (lf 954870335063883822) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377215173) (lf 9371657643955939688476) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912811049) (lf 9372062992111659581512) (lf 6912811049) (lf 6912811049)) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 1008905279020490804) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 8486276978811053899804) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126030764565946594) (lf 666607519627640840) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 167130062766120) (lf 1026937272601968724) (lf 167130062766120) (lf 167130062766120)) (node (lf 12544308438262509879316) (lf 8412724190796216795166) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131093) (lf 140746616209416) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893319) (lf 1134990678310223896) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 1008892088102420508) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 8486285994806401679404) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653533) (lf 120958896275516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122608365592731) (lf 864783496760524840) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 1008923973939626070) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 8486529190285791756334) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 7305793462074738245692) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 101166412513444) (lf 954870335869190202) (lf 101166412513444) (lf 101166412513444)) (node (lf 1486246157188972610) (lf 7822284264148849655836) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127590573) (lf 16577495108) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6420178585566483398790) (lf 94567664803884) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447589) (lf 1117010364661170262) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 9297933724652820332584) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 8117306057544056471560) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268876937) (lf 900805696709787676) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026781) (lf 864783497096069160) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 8412580083304722071596) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138711704186634616894) (lf 122060555403356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6509797401) (lf 1135014319756378152) (lf 6509797401) (lf 6509797401)) (node (lf 17114325151) (lf 6346382606463792283672) (lf 17114325151) (lf 17114325151)) (node (lf 59930162274341) (lf 8486403096093294919738) (lf 59930162274341) (lf 59930162274341)) (lf 3277077))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 7315234853) (lf 1008913531800387648) (lf 7315234853) (lf 7315234853)) (node (lf 7449731087) (lf 8265105201110486532124) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485231) (lf 17181892736) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 125353990381668) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 1035953267949748324) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 8412580081105698816040) (lf 15101255881) (lf 15101255881)) (node (lf 8523849851) (lf 129751902421006) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043492070650799079562) (lf 756691608145297438) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 1026915282704957484) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 9150548925446248644652) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808577) (lf 9445624756539425865742) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528894308389) (lf 1026927928967725100) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 9371846792941266337816) (lf 565315) (lf 565315)) (node (lf 131407143526599) (lf 9371900862525073948744) (lf 131407143526599) (lf 131407143526599)) (lf 3227941))) (node (node (node (lf 9740205152082650513412) (lf 3342703) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449468943) (lf 1008916280780783688) (lf 7449468943) (lf 7449468943)) (node (lf 1843345) (lf 8264898036627138740254) (lf 1843345) (lf 1843345)) (node (lf 2007251) (lf 1062958375723958342) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 810731505138958360) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639465) (lf 1144050654123114616) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227720) (lf 8486511172588747358248) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889492573) (lf 108861986488346) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230805) (lf 1008913529518686238) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557073053) (lf 900825488254632000) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918370892693662) (lf 8265006131814288850990) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17249050873) (lf 8707863083279293595668) (lf 17249050873) (lf 17249050873))) (node (node (lf 125906229502117) (lf 1026916381881040942) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 6862945485923151052828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8120770601) (lf 9298185950421209350228) (lf 8120770601) (lf 8120770601)) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1035926879670681652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 7379481341585722294300) (lf 13490512069) (lf 13490512069)) (node (lf 1639370194860933164) (lf 1153019920025387016) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7379454317793767399558) (lf 3441023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 483379) (lf 1117009265149542484) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 9150611968144450551838) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 6051198663690790535176) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429708439) (lf 711654512359882780) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 1134992877669023772) (lf 4094124059) (lf 4094124059)) (node (lf 1810525) (lf 8264952087519248678956) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 140750105870396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999886538786652302) (lf 954855489308098600) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 1035951069262037088) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 9150620984139798331438) (lf 15504023779) (lf 15504023779)) (node (lf 3293449) (lf 8781541999571487998020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 101166412497032) (lf 1026922978950807610) (lf 101166412497032) (lf 101166412497032)) (node (lf 1695883) (lf 9298023790048298139676) (lf 1695883) (lf 1695883)) (node (lf 13503584176538450182222) (lf 16577691740) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7600842271574514024582) (lf 107214464483380) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702859460773) (lf 1144031962425442390) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419007622332438) (lf 8264925063722461151272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974935) (lf 8781541966586139164680) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 1008892087766876188) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 1026913083681701928) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520916) (lf 7896107278036934131756) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304358756543) (lf 129757271130206) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1297089471254331416) (lf 810742500255236140) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 532541) (lf 8264852997332330070040) (lf 532541) (lf 532541)) (node (lf 134706081079493) (lf 9298059838636526469184) (lf 134706081079493) (lf 134706081079493)) (lf 3162395))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 1035935129564659776) (lf 7315365933) (lf 7315365933)) (node (lf 1695887) (lf 9298167905236374257692) (lf 1695887) (lf 1695887)) (node (lf 1958125) (lf 1062947927880466446) (lf 1958125) (lf 1958125))) (node (node (lf 46732801187861) (lf 136349106659448) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 1135032459752079460) (lf 1564851) (lf 1564851)) (node (lf 14430052505) (lf 9371810772940340330536) (lf 14430052505) (lf 14430052505)) (node (lf 17114833147) (lf 90169885884436) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 810734803673841694) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 1144008873016803372) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862875) (lf 9298167914032467279916) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889394241) (lf 8707556838504631844884) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88255274414894044026257412) (lf 1116999921515298860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9150611964845915668504) (lf 1728707) (lf 1728707)) (node (lf 1108012517094375590) (lf 9150593976835685220424) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195179))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 130854635823270) (lf 1035937878545055816) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698586323) (lf 8412490003615593103390) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 1153052358504087662) (lf 2023635) (lf 2023635))) (node (node (lf 7822122132367603810436) (lf 900827138058944536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543129) (lf 756688309945958424) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 8486529186987256873000) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658419772) (lf 130852219371546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120956816408724) (lf 1035935127282958366) (lf 120956816408724) (lf 120956816408724)) (node (lf 139100905971885) (lf 1116998270368809024) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338141) (lf 8412616113201252728878) (lf 6510338141) (lf 6510338141)) (node (lf 141304224555201) (lf 9445579727140221845530) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412490009117514285188) (lf 1116988374428614702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848834) (lf 8264898035527627112476) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1621361843396739112) (lf 9371981940512506298464) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p32267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c0148025002a040c27c83f313622854549890714ea037408580711d423a8c4ba49b18d821b4c18c84f9061a0c4c16d82d7014a028c70b89b1141223dc3ac810b145640744af49b1802a00a41f980250d821b4c186831902060c4c16d82d7014a028c4d88a4f11f2292c06e810b00e240d44b24ea39d46069a4d8c01500520fcc01286c10da60c3418c810305b60b5c05280a30eb226c4085901512da407455349b1863226c42f788fca02b0294051810b01ba4054544898700e240d60d38ea11d47131c75150158dbe1d1c3a4856d12d217bc326897c9c2f009400a8103088e029405190130a7e042c4f88e1701ba405453289850eb2069c2b68afaa02b1d7c29290151495385e551875f149d27c6513875f14110a0e4d686a70d560a0c5098a1b09ba17d45064283804e1aac00a86a704021aa435289ad088e009400e89f109ba1364270809d0a7e040c1418e1720432a5c2fa8a6c9c2f385c0eb890b15be29e406e8525202b01c47524e179c2e242c2fa88fc9c2f03747b28e9f0a4a01c45424a3992361d4448b4a33804e00743a387490ca61934264902093e31a9c35286730d8226b45578abb13e22aac3af875114a62afc1d585e90e8e193455949f18d4e2abc0eb86a9151e009c35580150402009400e84f309de040c482809d14e203740388e9e8ba30c4c18c85d109a6139431bca53120a06ec55545d18c6e0c6418985d112022a3c52784d903762a4a31bc30d06320c4c47b8a09142613640dd8a148ba3009400a830d0632040c18989ad003a174435e89b101ba18dc26e809d045e385a31bc2db05ae02940518a53035e06744b845d186260b6416b89ad014628cc31b8a5314721744104903513e118de4d68a33002a0c3436783130052009c26e83f30c6e292c2fa8a590b3e29f62e685c70c6607ea31bc015003a0c6426e809d09b226b4519863713620374012830d02060b6c16c82d70d8210fc05280a3005240dc34185df1ff6069c0dd8a75202a25d2519c637004a0054186831902060b6c16b80a5014628cc0d38a7ca06f0b5c16a80a5065e13644d6863713620b6405181bb1476174410489f3206b193c14349b186320c4c16b86c111f2243c48284d9120e404c3ac891b0dbe19343a34637841618dc2e889b114730b5c16a80a514720cbc37586e5157e1d4c55d4a7d803a00544878ab312fa037426e809d14fa40560388ea69467009400a830d0632040c014801d1466243c55980dd09ba131c04e83f314fa3f360388ea11d4710547514a33841618dc2e889b105b60b5c16a8447087e02940518a39065e1bac0ce857893630b5c16a80a509ba13642f78a7514661d6419786eb151118de1898a5309ba17bc52545d18d460a7418c86cf06260bcc014801507220ccc16987fb0f2a1fc415982b101ba07440e981d7120a23d448584dd09b20fcc80986370ba126b64d886c1206a26944d68997202a1a943698319037623c24d6d035134a1b040528027003a0c4c36986730cf21a4435386a50d521aac4d489b5133e26443a8829d13720eac3a48747065e1524329864d132a26b410f86db0d7a166c17881090992268c23d8fcd1f6140d623b88b2a067086c32785e0a0631a94369502f87561b7c814d0290e9140b61bd8180a0571b7c3475029888e10fc05280a30052009c00e80150ae23fc40ce50278d6a0b2a753c0a501463a64753818f1d390a0e00a802907ea241c5498ac3142a29d41f281d705053d8606c8f60a04b06742b8502382460bc2810c21f05e1407e0b28ee69ee70ff47b9501d8ada069a80dcacb088e10fc5308ff30ebe1b0c80d4faf854a3eba80dcaf30dbe1d143a383b70ae1406615286c30dd61a3a80bc2a3058d0b2e15182caa02b26d44cb875f1349404e48389170ebe23e2808c071114d403e00e8015201b04dc04e4faf8dd63eba74dc0a304de3a6a805c89b10753ad636f8746850701c475a428185020b9414147b790e61eda804c51102ad0b1615182c48e5b1cb4339872aa00f0a94372832ca00b1a0c2e45003854a0c9a2e5c6c50432169c2ee43d58b9619d42e843d187aa0b5c1e8500199be33543aa8cda9fff1acc2e347758eea0eac3a44ffd862a08f27fdc4c708193fe67f385b110bf206c2fe878b8f16217a7fbc865102f21fc40b4ff585ca0f32260c6bf0981103e1ee840e9fe72bdc565875914c108fe10a85e0847308e416c823e9fe304540898571088e00c27f7c0a301753fb610d859f0bb93fae4cd85ed14f927664ec85ed13153f5620c8fd48ac7158c0d04fe991161f727f3c3d70b6200e41f54fe58b62187a7f1c307079d3f8643988469fbf1ab434747e18f161f827eec81b0fb3214c3ec47df911a1f7a7edc0571fb309d40564fb7815a3edc3ef4fd78a2e112a7eac05500ed3f4e3038271048d3f4601f82290b6a07727e7c31107a53f36337883d10f7224c43d481f9116207a7e5c7d5111a1e627e4c6050c3d3f1e16987f111361fea7e2c12b037d3f0e017801907e93f0602b80ac8ed70edc36f876a9f7f02b421982469f7b222c3d14fbb91161efa7dcc7c11f6f22343d247d790fe1f5a7dac45f01753ece292869d0e013ec623d84bc8ed71b0c2b2876b0e913ebe1d8832e9f5b0ec4375832a83eb11ac05f41e783ce07d40184fab8436178a7d4c2150bb93e9e26681190a013e960f181ef0061) (ReplayFast.packedGroup 6 0x164c2a04e9f8b2614fa74ec5ef15ce18c4738c59f0b8d1bd600a8413003a049404e8125082614042c9801500520fcc0388a9f0bea2b6c35a85ef15ce167c2e685c70c622bcc37a8e711296036c2958ea49ce302940bf46f5824a0294012801501fe0af42c98180877b0a8c14189ad087e0294014801d077a138c2678a81081a17bc5738e711d3a1bd452283a5064d3a761ae8a450deb1b142fa8adb20663a8c4ff82e50de939c614189ad077a133c2718a81087e0074014840d0bde2b9c3628a6120660a344ff4e6b8bea2b6a1dec6b705460a0c4d68acb077a2adc36384d108fa2a047358a611fe61d7c57986df0d1e17bc2fa8ae70b3e2b6a735c283077a2adc26a891315960b1c579875115ee0eac4b689f1836226024b6c0a50146047c80e42c7860e1adc1518027002a0b1a1dec28315960a8c223843f014a12dc1de82e90cf61b0c197856f15ee3fcc52287510a9a2bcc7358375063e39c21dec28315961adc15189ad004e00541de830712da2bdc3a88af3058f0dd416382c909561cb4318863503fd25b605183ab12da1d1c3758a450dea0a044ff46f5860e1bd41e7496d8756194c4ff8fe306e20d744ee824114891bd61b8824113b90ef625b8a611fe6406c3268ae7077a244c31bc4eb0bde2a021dec1bb15950a0e4d6843f005200743608283096e0ef41fc863709d21aa4272840d141a1b4c50a82d9062617bc5048a1f0eb217843268a2a8c6f0fe41de8283096e1b044d68447087e02940518637142a1bd435386d305ae0b6c1898a0913e21d6474e8a2a8deb0fe450a84b70052009422384890d8211240138a1b0dea1b4c16a82d7062628244f8875914561b7c34787470c9a16aa37ac6c10ce61a944f88a270ea228ac1d587470c9a17a450f463787f212dc21f8029003a13bc2068a0d0bde287c2e885f51435174636086a71d460b6436943f98d821aac18686d2877b0a0c25b86c1135a10fc0148027004a007400a82ab0ba21b4c35386a907f208041de84f309de040c04e840d20421bd4485863714f11bd60eb85f511fa03741178e9e877b009c15580150d82174436986a704021aa435286910ce626b414183bd0dea25b45518a970ea22a9c1d587470c9a17a454d496d935a0a0c36085d10da61a4435386a50d52009c155801504021bd41de867312da2b7c3a88ae314730eac1e9496d888e14fc25b86c10bea25b427a8a850ea22a241d5902892db075c17b82ab004a0054081896d14720eac3a385e91d4f1934487496d853a1afc08680dd056a3d943f8857d0f2a3a9a37ac4470a7e00a400a83f905ee0aac14e86bf004a2a4c5618acf08f6075c2fa8a7509ea040c48380dd056a3d947b187f10dea16bc43c43bd85ee0a7435f896d20222a4c5618acf03ae0d2c15887f30f1a1ef42fa8a7509ea404c08680dd025e0ef4111501192da1d7c56f81bb202613d42fa8a849c2f224c3de496d888e14fc014801507f20aac0128a4f14aa296453281d70a4a3e2c1f28a4b09ea040c80980dd1ec917464d682ab05061afc25b86c1088e10fc05280a3004a005416a82d705b60c4c36783190ba213bc274810312da385c5278a5511f21a8c06e810d202228bc80a8a691d3a293c3518a55088e029429f8a650a4a3d74190c3210445405635f839d04454046052832f0dca1bac532875114d1385e25b8029004a111c24482db05ae0b5435f8e17021a06ec54986a301ba4054341901114761b9480c8acf0ea62b4a808c6a30d7e404280ac0a5065e28ec808c391044521e63ca88790cdd3a9e41d8fb09d43402c3dd4e17888e10fc05280a31d4125b614184b7088e174427484ef06320c4c16d82d7135a0bdc360843f014a028c70b896d1d43404c483875912363a7636f90250e9125b616b82f712da043414e86bf014a11ec35180dd025e1eec3de87950f1a20ec3f988351f620acc24b8331066615f48018a3a9c2f1afc5278a5511f211ec35180dd021a04bc3dd87bd0f2a1e3441d88351f6215f424b4a5385b20b5c3a386830bb9174618c831305b20b5c14184b70d8226b421f8029003a10342e884e514a6385c2f78e9d14ba3a8c2fa8a589d3b10fc00e8029081a0b6474e8ea11d462b1c3ac8aee9d47167c2ef4ea18bea2b8c3ac8ac29d3b0b6474c81bb158d3a6632685e09c2f292c0dd8a7494a723e4809890711fa1d6448d86df0e8e19342f7890e8ba30a0c25b801d002a0c6404e8313135a0aac012810309f2174448088fd142623bc529847720212afe44987f294a7294c75380df11d60294547c59302fd294e052858702fe23ac06f8e8294270b6c16b80a5014606722e8c01500520fcc2e8896d149d26c6375874892db0b6c16b80a5014606bc0ce896c8ba3043425b843f003a00a420682db05ae0bdc35f80a501461a8c06e8fcd149617442c681a712d20e54111c2f7053a08ac1118fc7056924163ca87fb05a5174608682db05ae1afc05280a3025e3a6474e87bb0f2a20ec7d88549031e069c4b442838d8226b421f8029004a007400a82830da60c6418685d109ca1364277810307e62a3c5098905081a29c404e863781ba3f322e8c6c105061b4c18c83130ba2137431b45d18d820a0c36985d106320c4c16b89ad003a005404e89b109a6294c5558a710ebe1d6455d8abf0dbe1d1c32685ef156526c636086d3061a0c6416d82d7014a)) (q (ReplayFast.packedGroup 6 0x1d1c3298f618482263a74dc9ad13c929f6151830705910c8674d8320935b18d413348f5888e029447a817d0a86401c4d68a7d1ec20f4474d4f61814a05f450a8907127e28ec06c833d1dc129f6052817d05460b241838a7d1d371d543b08a69138e1b7c31a8726935b0294223817d0a86009c00a824f135a0a8c16682c903fe0c1c53e87550ec229a436f86310e4d29f64838e9b127d26b612780a5088e05f42a19007004e00540fd89ad134a2854483893f03a60d4c7b049ad814a05f43b083d115e50d4e1a9833b125d23d64d6853d0e1e1c8c47a88f1134a06dc49148f594fa23d448389d1127e0de474dc1b514a923d63b08af306f2249c0db88f495e723e40db893295d70dd41bf8ab7938e1d844e84a7d889200a4013824f14fa0a8c1ba8369156e29543ab8ad30d861a3c57582cb05ae1d1c32683d50b552bae013801503fe167c2f68ac6956f0a8c1278027002a1d543b08a69145e1b0c3478ab7059607fc2cf85ed14b92ade36182d70e8e194c4f4c24113d129f61278027002a07ec53e8a9f8be60f545614a7d8be60f544a181b7121526b62238543077a25b41b9828292db26943ad89b4922728543ad8a268f1f2afc44143bd86422b3c3ae8a5486431d6c3b08a64850717b42f982830eb62b0c4b68ac685072b7c4b68aea834702940138015135a0a0c1de8a23053a0bdc190851f034629f42c98acb122612ac29e84a702fa2bcc198869f0ebe29841bb836113ba07ec52281d30db60ac43fa878f112a1c1430c861b07aa2b6a489cacb1226111c0528025002a040c29f817d06f640e253ec3210346111c0528e9b14fa05f4540c4ab1d3d29f61908e9b20220a0c1de8a2315e61a7c4d682f7053a111c198900f13ba074c15887f10fee1e543c8883b10722a0429f84a914f92a0628f80a50146161c27384f109b6067c54f8a81156e260435f847b021e12fc20a8492a01f068c1bb900ea023111c0148015094e14fc27883f2a01f0a0c74d8af3064229843af859315953a6e141832103460294051853b15963a6c1bd8a611fe606cc4c08f79822a3a761db819c9d370a0c1de8a23014a401c5228e9b06660f445304e9b850602940d189ad077a288c190817d01ae14f454f86a30a3e0bdc14e82b30fee1e4441c849b092e0f8c23d8ab709be40a454041a386420ef474d81a294fb13ac53e8a809d37009400a8e6b895604120d1c28312960c841de8a23135a02940519011094e068c56581b7035a06e4489898114c20454573c3a90339068e21f8029003a005427384e3099e244c04e8a81081a03647e6419f833e0b9c0d14a7d8bde17d45738adb12db167c53e432185060ef451180a51cd60c840bf894b0c6e036448984e7159602942c190248c6f029480f43219cd60a0c1de8a23135a12bc258832115023a6c31b896d0d423a7456d4637935a0a0c1de8e6b06422a0474d8447087e02940518025002a252c07e84e709aa04c45658f7909aa139c80d8ff30c9a18dc5734f799ef215bc0cf81ad13013de6361902e9d37288c012801515e61a7c4b680fd09ce04e480e8aca92db035c17b829d014a028c0c080f10662244c15980710fe61e343de812f021204340858ab71302133c0ce86f507523fca190c0d71cd626b414183bd14460bdc14e80a5004e009400a84e309d61344565891301fa2adc0c086bf021a0cc44b6837b06ee0d8457989dd03f6291434f81d305661fcc3c687bd025e160c1908f7892db138c268896c9cd726b414183bd1cd6288c17b8a9f201e02940128015020a060474d8af306f60e0c4ee836f148a040c26f84f120363fcc32989ff848227fa807c0a502fe252c06f902120253a6e5118a9f0d460a740528025002a40f40bf818101ae040c19884f109be0acc5658ab70fee149423d87911072125a735c283077a288c54f86a3135a0bdc14e80a50052009400a8a8107e639ac81a8af30bde2b9c362859f14fa19cc33c903d02fe060406b8103201e04e419882b30fee1e4441c8e9b09b62b2c3a8875f15ee29841d58a329d371b14540843f0052007455b840d08f640cc24c89ff082a106c74d503d953e288c01280151296041406f852b202529f6013801514f940ee44687cca06b26b41418a81002a00a41f990299cd61ab474e4eaf8d5a18c42e389f18d061c924b6cacb14c23fcc80d875f0c9a2bcc57386df0d5e1c9431885e915b51bd61db896c877b0a0c0528eaf129627c40bf89f105063abc4a586f515020ef4052817d202a0e041b984f10b0e2bcc53089130ea62bdc81480a501460edc0d149f185063abc4a580ef122640d40bd8593159627c481cc1bb14c127c65658307079e0ea44f8503585063abc4a586f5206a2a0281bc6b10e5140d6052818107020dcc5798a610ebe11c45655029835e2602757c2830dea2a041de8a9f135a111c0528025002a057c81480ff026e13c456585410a4e40d41178eaea06b3a3c0b1822b1e2e0af4784502982be0ef42238f6505061bd454083bd153e02948109013204b058477c5013814a404a810c0a50a4e2b2c278891301b6407e80f8edca027407c7ae46f585060ef44d68029002a104c1f986f512260c2c8098acb0bea2b6c35a8e9d15e640763af875114c228e457b5015888e02940bf817d070214fa809d0130826005400e84770135404e14180a30186237a808c4471ecb) (ReplayFast.packedGroup 6 0x24ec34b848b060a009400a8abb01fe2b4c2458025002a03fc05280a31d36161c0cf8a9b1491257e0d4895e9d37122c4878a9b853a0374159833107a124ee2398223153624ec55dc53b157524ee012801501fe24ec5698a110b26244a569c2a306ea0c1c35882c8953725640d18473044614dc54d8abb814a40b254dc4e315362ace2fb89369537138c29b8025002a0b1c07e8913149717dc506495988e6088c0528025002a267c29b897d058e06044ac4a038d8a3a8a47cc4e3148511ce14d8223034611cc47c8a1f09c6280c3ab89b9148717dc5444a039406265a50fc0a5004a005407f810307020602501c4e312c717dc52548f988e60294051899511f2258c4b2858d033d2656052817f0eae246c0da895288e7029405185870a76067c2398757123606bc4c34473814a028c0cf893311f206a44b2429b8446068c14d847292fb23c4012801506f60dd44ac4963814a05fc501490f942229d4495429b853628cc36f86c312c6161c29d87450c9a2654487897d035e280e0d48932928f17b44a34995932a23c24b1c6df0d861b244b189d90b1a1d124ecc2e70dbe1b0c21f801d0e861934238865f081e1c9433b86af099a13f24b1c29b14661b7c36189710e8e1d2432686530a92158455d830505062654521829f145e06bc4b14995932e06bc4ab429b94661b7c37986c307561dd480e89710b0e0a6c4ec8f6113290a6e36187750ac240741d589710a921d1c3268abb05060c14521829b053a280c1838a1e94871ae42f689fb14862acc104839905a620043c888411f6217dc54d84e31fd522de44d888088e7088c45b859308e52aee478890f8bda243a4bec5ed12f922de11188b7122e29940d78a33130922de11181a30eba265c2fb847114951cae471875d118911ce111872b08e611dc45b4473844611cc23b8aaba03a22ea460c3d305b209f2239c2231182028c00e801508e62a7e04e80c294eb036c31b48c1875625c412088c0946702940518565033d280e3618025003a1d1c3a48a33201e15948114971814a0a94375832e8e57088c0518025003a0054395837106ee03f44b888f711d618dc06f890109c6027406188a692e31cac11181a3002a00941b8837701fa0d7c19883ab203a25c41e98a13140629264af81a91255280e18286b9053a1a644898929125e247c104839902160b4c3fd87950fe20acc4e7c0dd0bee24ec271893692e30054012895981fa2644491891381b218da395c3ab1fc6098a141c10d021625c2131c267004e0054319820104c5088e0d18027002a088c1418959134a241c4e88303139e2aac39583bd075640744f982091226099c13183cd0c660c1c1004913959e1a4c1de86b906620dc41bb835f122624fc51d829d01b20e647e382b28e5727444e78907134a009c01280150dbe18d4395872515d62a7c3568a15127e03f41008ac301b2075c76f49cfa0422b4c4e7901292b30a0c11181a30eb61d5453a89d912b2407c4f283791d3527664da898b139f0de44dfc6350e59256653a83ab03461d6c14182230d720294181895913c2245c80e8a03041226fc4e789d915761eec3ca87fb05a60e6452482a506be0c9a55dc0a5025e06dc06b817f129d2766052829b053a0a7c4898a4906e20c9a4e7c071150a11d447149bf821a042c55d86f51309256653a83ab0d861b7c3a382830446068c364864d12b213ec357872906f227624acca7507561b0c36f87470c9a0a0c11181a30dea26fc4ac86af1387197c39249bf87561b0c151830714652566012801502062564396863513b125660528a9f06c60de44e78927138625644df80df0a4e05047ae4a7583461d843aa828304460ef44e38a690c6a1b7c395838315e50a0e0d18283202629d4753ca690ec22b4a53ac1a305060ef411186c91d4e26942fb85f3204a29d456184fb07de3aba442c88711093a9e0d183bd0dbe1d8455bc9970d8617b42f98a5d14b225b6326859f0bba0b943a3428383462adc81082830eb640a4810901d14060f44753894f06c20904524428383462adc810896d0d9240bc2fb85f3204a29d456184fb0d660fbc141502fa04240a61838a38a04b1b0c2fb85ed0be629d45638ac30c9a167c20285da955704340858aab0dea25d2810d01f15a61d3c567501f8eb61d5457d501d81464042807c027003a1934329821e9d4f057c4b683d1049e009c012801503f603f4489838d203a3a9c1d286c30dd61d1a55bc1a307a2093c013801506f60dd40fd8ab7201e407600a802501fa405480e8755120e406c50a501d923628ac80dc0d903a63b7a80ac93f0eaa254a807c015004a03f436183ab0dbe1d1c8078ea70bda19344a3500f8c9a287e2f68a1e9d4f074c2f68edf01b23a9a55bc1a307a20d8c4d2875513720eac36f900e95271ab439448f5848227ca111c1a30d92111c47a854109f6088c0bd83d120262a4c809890714aa2b4c37a81af12e9088e0d188f5088e14fc2a080a5044605f454fc37b07062ada111c1a30d9223d427d84470a7e1504052817d202a0dec1b787232026088c549c76111f229a437a81b112c9088e1278027002a07ec36484fb0a021ae44d28a93120e2b4c51d8a1514aa2a7c34b86f503a603741c8842d12ea3a1c0858222859b0a8c16648f58346127425584a7095223d2809c7550eae2952808c6530501403e4ca89b90d86))) (q (q (ReplayFast.packedGroup 6 0x111c22480db04c623dc16386df0d861d1c3268749087e24ec2b884c312b2132448787fb0c6a0e0c13287f303e213544af8761129d257e5798a5492b31b7c36182a30d62256434786310b551fee06d88f7058e19343c886df121e098c21f838512a61ab431887250a7a05ec4af850108ea1fea4afc31509be04f4047847892b31b7c36182a30d620e0434787250b56150425381f307a9254e4a7876114b2179452e494f95861794563493b81b623dc16380a501461bd40ce82db05d6045427f891b923e036a487c0db11ee0294051890f058e246c4c086f5076e067416d82eb022a13fc48fc42f0479246e06d88f71596243c0d98a60922f127434749138d5a18c4392490f81b623dc131830f06c60de452289dd07a60e9c4ff490187520f4a41dc21104f90a6e223829a877b40544a543218d1e133438784ff09ee04dc25a429b893a1502143c3b50ca60844143426385360fe406d829b05460c2435882c906421b7c1de82630e5212ac28080a31076024c06148fd948a28bc3b08a3a8537036c14d88f78d820c5c81848e385ca0b5c11e47f3888e009400a88e28537036c19083bd0536111c01280150fe6238e2a08105021224fc499876112951fce19080db077a0a6c3f980a3018620ee46f87fb91a61d8446247f3814a009400a817d026e040a1dec30f07560f32190c3d1058f1fcc7f9429b814a0a6c29e818085371abc052900701b6009c00a829b06421b7c39383bd148a288c4a5833d0c6218d456d82c713b90ef636183bc8643036c1908ff30ff31b041dec3170da50c8606d830f06420d4e36086d286430c3c223843f014a2b2c5228a2312962bdc19e83cd075226042ba855102823df214dc6af07a20a6c50a876114110a6e3f986df0e4e02948038027002a0c8451d8a55066618c431a820315860a6c4e84321814a401c01380150ec20c8412783530c622964163c203053707647814263888e0a8c358830b05921ca4077822381ea15020d1c8b71075036e0d182630ec21d54163822301b60a6c1de89b90bee17b42f98a8915de2b8c2cf86ad0c6210a42e3429b8ff21fca131c2c70446068c0138015134a1fec14d85ed0be62b1c561859f0d5a18c42e481fb06f2098a14dc2c705361fee0d18223134a0b1c3f986df0d8617b42f98ac712da2b0a3fcc6df156d1fce8098ea68f2b05cc77c4637804e005453e82cb06e207fa1dec3ab1f9d04260848636858f068c11183bd20420eac7e780da8447036c0d180a504460b1c5474791876225c2163c0a5014616340cf84db09e2139c06b80ef026e0b1c34b869914210b1e163801500520fcc35c80a50f22267c4cd89a31322255c23d810f05661e3441e8fb1097e106420a81891d590ace14e80a50fe620d415984970662147c0c04791858e292c21f801d0052103435c829d0ff21e4419882b30fe21e543fd85f70be63fac538896914f21b14751810f2066081c169839f13d51e4614e80a50302147c47182b50fee1e4441c84970bee11ec53848e383a2074c0eb85f7139629e431982688ff317dc53647938f261fe2163c30305f62642141c29d0565088e06d84f10346088c55989228447088c06d84f109ce068c012801505060b1c47181050b1a164c23b88f691f31b0c36f874491ef1ac447888e70eae258c4cb48f18d861b7c4e1874491c7029405186370b0e067c47888f712ad0b1e11182c711c523de2fb896891e33ba405280a3031a06247a548e38b2618da163c283004a005406d84e7020a0a6e1ba83d08507088c06d84e7088e15140d180db0c6e04e414184f105360b1c3ae89628537068c06d863702720a0c09b84f10536290c3a788e309af028c0614473912620d214dc0db027228e2141c9b50eba1d3c4cb8a391371088e141822312450a0e06d84f103462acc111c5930213029452440db8346088c14d81090506135c06d87570e9e29944da847311e2253c2238aa30a8a29d2478c9b5014a028c013801502fe05f447885870a720ddc513819f154627840fd80dd130a074c7ac81871e99036e14189b915f61d7453488f9154e23dc06e80db145623c44a948f7937202940518027002a23dc0bf817d11e2161c1bb8a2b033e07ec4f2898703a63d340c68f6691ef111c2a2863712a523c6052837302f9135e0d1829b0212088c012801509ae26e457d875d14d223dc47c88f091ef009400a88f90205135e0d181090446009400a87570e9e29944da84d708e6040a26bc025002a135c478c0ff0f7b0dcc1e844d7936a11ce27182c78bee2a12141c9170e9e246a084c2230346009400a847315760424163828301f90b1e2c98ad311ee2aec47588f10c6e037c48084e30bee23f2084c2230b26088c2398abb12be0b1c56981091226243a084c473058e2b4c08482231576122c271895900e228344898936858f088c2398abb004a005407e84730446009400a8abb05070b1c07f410983460c142398223004a00543de8abb0212035c07e80ff025e0dd418384cf079e0ea41414109844611cc0d183050f7a2aec05280a315a624ec09781090216135c573891e89af0294051801d002a18dc7418587013a067c26b82829277088c23981a315760294051893b1426067c1d48587079e25f44e78a4982c205bc77c49cf939e24aa49dc93b12bf11dc455493b81b2257a3dec1a308e6088c3de878d0fe6) (ReplayFast.packedGroup 6 0xa947d64a7d94ae29ac3aa8a62908f211c439881894eb055c00f80b894e33cdc0b58efa94db1ba43a44a698dfa1882532cd0d19f61d5468849c78146271a195c2a5075e0caa4c0c16302e23be2219c43308621bf44c04a618dfa2e0252ec6830c2a177c32d4a5597062dec3aa8b7e94a7160c29849c7817202f401189c6949f0a941954a4b8d1e27a41f0844a94930b6413f47b18f7e038c44587b0948b00e47944a43877e0a523f7c80f0fdd27fe00989fe947711f4347498193021882519c22f1fa928be0678104945700840ff49ff804207ea0e0c7bf13fe07024cac1631329289e439879c94471d043474a1f88ee11c45bb47b38046112a03ec0e30f3222343d9407b80fa000403d479b85321e6c43f87e88e573f942d8872a8f6b21fc3da483f910e20fa50ac21104fd0ca615283289423028c02d80c1017128360de8a098f7e27fe44587ca8fa7203c3e949f3889627a630a86130d1d27961df81c293c3004c010826703fd27761ed8045085a0fd24ecc267181920d670b883493a3095431040e1825600d406480e0939f00b422549cb8e8615d24e3c64b0895270e372832893730f8434749b5885e11e24d8c26f0529269618883ca934715f4298499f8576040a4cdcfe910c1265e3be83d0901b21cc4064995863e0d6a4c8c4a70a81263e43987d08fbb1f7444587e4930f12ac0814985911a21124c0c8671fc214c24bec50b0ae925d6285873d0b1615d24b8c6af0e4d25b60b8853092d30294067900892cb0f1c14a4963819e145c0ab49598d8e1b0c2b7495785c21a2c2ee49538d861b44529493b807216d4115885f90be0faa499c4a90d9e13ea3e2c8730f8924ae36884fe923f15dc424491b85520a9c018486990a621a431047ed90a61fb22bbc85310d115ce2bb843b0ae5243e21e84450ae1241e3288649089523f636183b113611d26361874891e3011421683f691df0c5c11e48eb854603bc18582c8864f0a9419347a38f46222c3cb4833906610da193c3af064d239e051883a91bf01dc46dc87f0f3522de15e8238913322dc44c48cf8f4a218e446886284c71d3413148c9826e030a462c3ab0ee60f4a460c0a3074e230245dc2d907a50c8e14f8141064522ce14f8322915f0b6c16b819c9137226c44c48a78a12063c0a2481585ce0f4a402c88d10291b4e05280a30da51cae7fb83ea8deb0ea41e982db03391b4e1d9827d05d60672159c82310fe1e9a143c287014a005400e80a305660a3445980c308ea11dc04e89a5026606cc74e8956856740740528015003a028c4c782b3018611d423b809d13e604cc0d98e9d12b50ace1468aaa850f0acc0518287077200a400e843f0dea28cc36984f109b613cc20688e7087e0074014840d0146232445d88cf11b6237c1fe872b04de3d5a37ac0a50052009c00a801d087e028c37a819f0ada0edc0ce8ff111a606ec45346f5915e06cc46946d3915e06bc4534561826e0262159c6c3088e029400a80250146158418b83f90da61aa423a80c308ee023c29f84f902061bd4084817f056623aa3fac8870fe91fee06e82828fe7226c40245618146030c23a8477011e13fc37a82b3120e06cc47742b3835e06ec4ba42638566098c238847711910ace131859301b623dc13182b308ee237a159c7fb002a098c01282b306020bec2b08abb07a20dd408281091255158623b88c485671fec13180db004a005415984db0ac22aec18780ff07a60f4408483a7074a0de4497456184c60acc26d86c70ff6036c47b80a5143e04240bf8933132a1b7c2b0874913b223e2159c7fb01b623dc1318025002a11dc159891b121e0f441ba87f28f1b02941b490068567036c13187fb11ee104c27e8477087e0074014840d014a028c55d818102fe0e0c1b78131056624ec0ce83b311e21d5c47e89e9145d0ace209843f003a00a420688cf123e043c052817f01ae06041c086b9149e282434b847b05661e3441e8fb10aae23c249dc413087e0074014840d123e2592497c929125e0904493491f8eae23c248dc413087e0074014840d002a0fcc48d48f1802a00a420983f311e2246e4738eaf115523c600a802908260fcc75785f115c5239e361864d047d22ae2f585f115ad1fee131853709ce1abc06d891b08ee23c447b8025002a237c4738757118a2aec1e883750ff622aa48dc58d04c5243e46288df0eae239a47ec9c70eae277247ac2150bbd20ee1d3883a8ff703f408447f3820a1e4608488aa8643043c23d84be85371b04818426384c6036c013801505360c3c1bc837506421e44332432184c60a6c1ba837901b60c3c013801506421e463188203077b08dc17283d28643036c14d826306ea0dec1bc830f11ee112421f8029004e00541e982e507560e9c11b823d077a196c101842f0d5a167c2e383f3095e129c084429b921e036c47b8263089210fc0518029004e007400a82c70d861b7c143879111fa24ec16b82df05ca0b9c1db88f512b2258c3a187fb070a1fcc31a8265123e1abc392823d03e2103c1fa829b0b560c823fdc96301b6098c48780a311ee0b1c143879111fa24ec17283b711ea256417382d70dbe0e0c4a986ad0c621c9429e87fb123613da4b1c0db121e23dc163893b05ca0edc4ac895312bf18c433249598d86111c21f864d1d3223e44a7c4c70ae123d657589e90ec223d249dc0270052)) (q (ReplayFast.packedGroup 6 0x430e81a90750f5a212a860c0af217f190485ec8750f5542ee22881871e9942e620f8ab6a03f0f6402b81870022407a0e7c2190b4e073a85bc4530c8142d62db90b0a167161c29f50b18c06187a84ec04507b63ab455b85b9207a427481d4133827604cc17850af8d5a1722856c4530f7142ae3028fe4a1530c2c16450a787ca296a852c27904f60bc2851c4a520c5428628585870a81427e0cc819b05e140d62bf9034a13b146c225509b851a32ba84cc177019e056a84bc44b02b61bb4194509583d600c2849c7f10561424609e908f85ae0682846c1890a120512845c5950a7d267e09c899ea113181c123508780c601941784acb83262b2a25ec47b097a125c239883c895f12bc55b50858a0e061c0a28a09037d4086283818720420512841c021040142064f48fd6a0ff04e409882f0a0fb41d483dc1bf20f3263c3d4500d8082403283bc06b05e141d622a818d015541ce02084ab026e03fa838c4c309113f5e0528fd6909b0ebc426506f825601d282cd0590f4941b62be852c9f7f09bc0e48fbea0d70c3c11b506988aa063c057506783ca00c2832c0fd0d6e03fa1ffc44f0baa0ffa831c6110c1e1a3a830c50f0d1e1844225505f8be2301282ec7ff109d416e1ed844aa0b3181c3ff5057805607fa82ac5c3151d2bce57982c8820f11442ea827708060acc75a4101820e005c080504f8b8216ec82750538c5a112a828c5190d1d2a8e38e870b0a1e2a8c347504f8a1e150c2a0870b122d11fe1fa8ab7089616e42df847f0a2a1a3a826c317046d412e20a9044a093190443788710fbe208c7e99047800e100a822c5b507d5410e24883e8a083167c2ee4f67889e3d9a3e2c4571e9510de3e28436a07f08bc20d807715f60fa281ec6110c1e40ee24f84ad0d1d40e62f483eaa06b14142975033903e204a818c6af0e5140be40f8796a05b001c0544fc1807a3f02814c48101a91cf639e856ea04b03240b48144a0473ef405550218f8a1ea4055501f8f4a02aa80ac6f70c49404e0e482469faf119c7eb500f8d661722804c42d156d3fee37b86209fe709547f94ff9898e102a7f9c26f1fe21e940564ff18fbe181413787ff001e091a7f6c6050ffd3ede1378fb714b93fae3dc88609f5b3eb41234fe7908614ba7f1c05d012d3f0630f8ff71f393ed63dc8fb190c23f927d6c7e310653eae2ea86409f5314144194fa78b7a17143474f9d89220fb27ccc6a70b3e17227bec8750c813d9e2ea84029ec3100c7aec64110ea20927acc0cf02ad3d5e30287b89e9b013c0554f4b809e3f6253ac46500ce02fa52ec60504de09224e5c5750dd60ec419449c784ea3ad24e1c18f114e25d600280aa9277180c13a8642914b001c058489388ca019c05c489184de3ad2446c26f0159217e1eb885e911719ec52e4887883624ea43fc6c71f4d21f623589c68c6f0c1c31b486d88363fe242ec46713950c8635f832090b311847fd43e987ae0fa21f6c3d707d90f9e1eb83e687d70f5c1f544bd8d7e12f2429c6bf1f611b2e35c86ca897f1afc25f47378d761cda399c6bb0e651ce635d87388e6b1aec39a43ff87b20ffa201c3d908050abe14e82ae85630a7415842b5853a0ad2200c3d90801213615289c2906f11a453a481188ce25d2065c8110195202e408880a8f5f221c3d7480f910e20da3f1c80f0fc51f6e40787da8f93203c3e447ad901e1eb23ffc88d0ffd004644680108fab22343ea484190b2210241cc859107120c64498890900f224c403482f90a62292088c87f022120b643f885c904721fc41147b991161ee2415c88b10d920a6445884c8cdf21f43374437905e10da400c82d086d1ffe41584368ffb20c421b47b9905210da169c80105a51ebe3ff82d28f131ff416941118f720442065c7af019500463c4801095df0f5c20d85b100722bba75ac4511f813ab602283f491e30f6c47848f58d8a23d2753c6c31d693a8e36290328eeb1b0c3ba4e9d8d8a3fb211fc6c5047d0566052815882ab02940aa415b814a056a0aec0a502b93a6e20d8fe688230f74208440b87ba102a05bc0a3016d07d605181f4817f028c05f47458d861d12197c2a5065d0cb6152832c8e8f1b0c3a34157814a055a244c3df09111d2e361874a81ab0aa406a42c985460b222efc6c50bbd3a663628faa8bc71b142f145db8d8a176a70bc6c51f51177636285dc8bc31b142f0440d87ba10322d5c3e10b550fc61ed83f087ef0f6c1fb43f587b60fd20e7c2a7039d02f605180bc8173028c05c495781463ed2266c6c7099902ee23580ba8d031a044ab4a1188be2842439c77711ed036e3a680da90a321cc4284afb900a1e62563c4630895143e2878ac6929f11844a7487590a621d257bc7310c850fce02283db094e10b41f94af3808e07fa02ec05d00be0bc22fcc5d50bf12bbe1f587a19fee187a050c80f0f41027e04f801301412bae356872695cf0f6c253804b07e521ee37e8530840b0b4c337887b0ff907f6102801903f902ee051806504f202ea565c19105e12b1e286868e8f7f1efc44587cb0385289e3f087c690070b4c40888028f8322343e047d1944e1f4255dc02b0205211681d8844956f0f6c1f94a758146145c0ca8a7495673bcc0b28f16955708bc03d4aa7878e1bdc5c04aa387be112a54dc58d16f52a3e1ed804b07e92a267cc86f71f39258e0528962950b) (q (ReplayFast.packedGroup 6 0x2405648d391aa234c01850d18766454a7edd0d11fb547f625584f8a3f7063405790d18f5621d48684561808215828fcc6a70ff14326864855a90ab1eb442a51f786ee0f4288bc0af222e0a528fac1c91fa547c6390868e80a7142c22d91f080a3014402951f380ce00c28f8c5890ae947a63e2827523d147be23b8dc8a3db09bc8f5c88d23d3445c1494fc582de3f1289bc607226d3d762ea82710c0e3d728f3c26f0525479618582c49ff311847fc51dda3ba02b28d1c4c72345478e030809aa3c3110c01848eb8d5623aa811d02300e9477e3ac8dbc9457004c51551dd8f5621d432151db8042172c2074f5d889e3d742014827904e1eb405651d98c821f8e3f18876a3af116421291d580c2103a8e1c59f0bb5432642a87ad015540be22c91c2886340bc03c414580b6255a054c055083243247ea4005830e070c3e687cb0f823ef405780a9086200140a251d382e227928e8c17512c5473e11881cb03f547362e085bb0d1d472e1bc872ca3930634691518f88d6019c2eb840e939f029428d8325139d10062288400a2bb16348c7487b82e215fc282887aa1df14144148fbd0afe41d40c6804d21dd100640f8fbd00ae100405584b722b9471e22286290a89471622c85932387108c23c440380aa100a8e0c58908f146fe0c3902ca37b1b9c67351bb8cea12d28dccfc70ff546de34486750b3e0fd425a485987ba107c42c466980ce126e1ee8858892b126c3348494a36b043c42951b38a4a1a7424d51b18dae1cca8d7c2fb0d9541de0349076a35b023c18a91a923570bac11e51a9811e0c5409e51a788b2116c26651a5832a05728d1c50b08c215ba8d0c42f026e14028cec4232339467e43f84f680a7014c4824019805600640814abb808e2aec101519d898e13da8ccc47b092d2b1e1d491988b370f7456342058b3608128cdc06708ca103261bcc35186e0f9461d519986220f3a8cbc7ed1361465658e9193963217cc58549cf939e056a8c8c41f07e1420e0099082a31f116c23c518d8f1e0ad28c5c02b0401462625b918788a210028c2c27505252e765898b1507ca2c625c2cb85171e0f945ce518388be02e28c0c17b020145fe34b86ca9cd714dc35787249a5f1594692c3b70e95348e027902300ed347615182a91cd5346e68d8d3b1a460ccc6974d1b9a36349419f8d1c9a370ce41a58d1a897b153c25e517581ea45d28bec71b0a8d270e7dd8fbd08aa270a8bdc04f00ae3a328bccafb1fa945de08e8030910f0f5c44351758d6e0b2a8b9d16722e33c6c12d8f0ca2df1b5c6f5870122db20c444e516b8f2619ba8b4c54d10a5459e12e825f1e0545963f9888ea2c7013c03b516180d2103a834c04701f940fe40287e69f7300e481f4e6d8b6216cc7364eb5852a445c75a48a7a0d23ee4453515f899a1014280515d830a15c24bac9750289456e269840ca2b3015c2015157876609fa816c25504de0a543f387e50fbe3ef48168246a2ab1b9419551538132026c10881328a673f84299515188be11e28a7c7310ab9100602b8400a04b141c81247c98f92212a8a6c31f10661f8c1244135826a452e15c80fc84971814125514987f207ea8a3c64f043617728a2c211046d450e28b8158a28300c448d821705e144fe37086e3089544f605a81a4a2770e8439a513980260084101513784e2092289ac6dd116544ce34e852b0e0144c61b983cea25f019c2328fee9bd71b5c39a47fb8d3a0bfc1a587fa9bcf018420684db013137963b483b50ca63a9a673c9070e8d33961c088ea865705341954ce39bca339c67285e519c537966f385f30bda37926f3cdeb0bd2379a896c6df0e91268e28289a2a257142c233844a90030f6440048258baa17f43c58824a25315042a385030de6449e3dc88610c41449621e890f921e15bc1db8746a1a7434c7ac458b8b161cf2837c03520dd1cf6233873ca047408c3cb51239fc214b2890c6890c2d407e064901ea23f061c05547db8fb621aa400cf670c06200288ec4690ae1446e28387fea2330a4c05791179f7a1f9288ac455031a02ba4f9c3dd13e53f760e4803f0b6a3f447ee83ea8e570f5c3955113803e0272888c5170349443e250868e94bb09540278a5d04de1f843d580a89f6f09542288fb692c706544b150f18d6a43c2886c1c903b91ff67be87fca21718145775109a0ba156a527c6e5149d412e01f904aa1cb181441987c90fc64392883cfdd03b9441601880e9040542ae12a90aaa207028403b4fb584aa3ed2880c199017143fe0028072a1fb167c34750e5a1ca051287dc5150a264332444c60504aa3fac30f48039006222287cc03f0b6e0fb287bc05708a202aa400c823100143d6265840ca1e70bac0d250f183ee405a877c55b096e10324f9c46313e543b613a80ae848f181412a8246a1d7181412350e982b621340ab50e780c20f742138858a1cb002c1234fd988ae3f62871c4912086211c81a50e18dee160c29950df85d609fa825d04b21bb3f747e850db9052210a3dbc819103a1edc05090d7a1ae038a86cc5430a821abc370868ea1af001403a508d819242321d8c6eb07621d1a86ac04f007a41bc57d9042a1a70ebc0ad5043807a410a868c6070c81433e03585dd081541f60c6857f20f9146628d8519219b16e42df868ea197015401a841920de43263cb90c7903e3d9a862c8632161) (ReplayFast.packedGroup 6 0x49862bc84db0ae9497e1388642a4bb21242bb9014a4b704ac4fb87c70f861f644eac8db13a949669278624a4af09ec0cd81f4a4ab0f1c2c081c29fcf14142bf816f09223f9a929c5110a89491e1388255248d1ec609589f702c203243d84a2784a6058c18f9137144e051a928c1890a12156a21bc509086e27da927c299249b218c3f34245877e058c18f8295048a1f92403c8070f11492e0b7924aa0d3033c0ba9068a497124481a52498a220562884c5050afe4422923d08913363d5290fc517243d455e86c844a9127224c8ab912ea48b09c4320524387520f2a920c3c7053121ee0b8857f10f621144f2523f9056218291ed23b0a821c84287523b8a86151c254850ea133144484c52398786070a84ac1f92129415e00b9056a46f060c90f8180a203018c88051c7832a07d400f815c89931b143638067082104c68e386388247018c0cc84c9019a04c4091490b8b6a072448550898392422291ac5090f7142b628286072159051e2848189028d48ce15482a502b548c600f80b8a45f20a42ac522d8b1a15d2915c72302f214442c98542a453033c0ba8047244f0af408250518a364142912c4450c71488e00d802f03f50ade15b81fca43f033c0ae5219887a18e280bc6b5202d4856363811f05e10e3e1c3814d071d2bde2298af6a3930af40fe490b807e242a124c7510491407e228901ea0430594810508582ca42127f8c2551fe110fe351843ea33b11548e44de7884e379a7dbc0571f6d069e34d81a6a27b16348ce510b84aa442a09ac041026944c6183913085430ecc89e40cb8542032a7cec03d1f39481e17d921ea39f010c8e74397872e48528acc45122b145d61ce9206a26b0e7489a50718a2641c23d0c7a107d545b6234819b076a02fa0a2c0c10289441e185917499cb1ac46725103975e2e0c3ae8bb095e72bcc0fe50ef882a3d9a871c1150349434610d83a70509432618383d2a16b14142ad50b38afa453a854c1392295423635a85c6a03b01041ee80a5019e476c0184fbf8b3e385a7bfc427201925a60bb89689ef310847564f738b2645427aac25d21692b8e28590b295bf05bc87148038182200a083c057020d2b6e0608a1122ae051256bc5d510bd2b0e22c840c956711842254aaf81ce00c254bc04f20e929e643c888f0e01296622589b987be26e251fc41b045e230474d4a1b8a223d924fbc16121192756039800703b926b61ec8505089a1ee24d4c5650e91200620c8800930316b41f844af88522ce2024c049085212ba4bcc45521dd250e0228421156d242e88383ea91af089c128804f006e235c03b48e7831a11542bf85052191235e3cb8fbd0f321f7c7df48c1a2062072455c505215920ee20c8f669007016c50890d102891e3606781548cb313242b846578cae196422547358db61c02399c6a105051b4e4c08ab28c6f153c8da443f81be149c8cc42878d6e03d4854427d8d6e03d431b41a786aa07641584027834e009c13e8a58834f069c56f802714b226b414389d4886b12ac1644027804e069c3be8ade850f0a1c561828b086a27da13ec2871586069c56f81b9086a250c4fb8383051627520d3c027034e09f43b98a5884fb0a1c561827d0376242a11dc06f047509f61438ac3034e029405181b31ef225e20d3c287158609f44fb81a714b210d60d99222850f1664013427d804e1664561827d034e296446b80a30376030c047890a84fb26a40d3828d14b1069e57186bb004e1d3413e89f70742069c179831306220c1c1878a1315b6242c50d89a912f21a4c365829d0412042c401427d95c61b5c013874d014a028c47383a713521e0c56d828104fa1a4c181863b05d61b2c440889b0e6a1ccc1d185490869069e57183a10dae009c3a680a501461e143c18ac315b61a4c14389a906061b2c440889b0e6e15242a8854d12f22abc1d4811f034d0a1e013878315b61e14561874d04e244ec44f8885107e1b2c167830512160a1c10a88ab14f213ac26f8a9722d22aba143c23d011e235a013c449002a007421f80250146009c06d826315be0a1c57187530e9e1d4452c8adb158620ec18783f909e613bc27284d913ee286c1a9890b14f22a5c0818aaf081a19d406e88f515ae196c31e8f72850f009c06d8287061e28e2143c02704c60a1c52c4027804e0cc41e883bf14b1009e0518edb004e09bc4fb88c10da629640d58978804f3d5401389d512860df41c191f714362b7c52c82f50d3e3dfc13789f70f1a0ac40e882650c3240723c6c36b147e0e443f887f322da1e327bfc0a31db53d5605280a31eaa3dfc13789f722db061c911478d86d60e0c51f921915bd024e27680fc804f009c1288f10804f093c224916d0c72009c00a80a3040607fc18483f90f1a2b6c51f824113ee0a04108864f047a22ac46b809314f145b612a8f46a03b028c140901d0c762b8c1cb86d71bd645b437f52238da625e2910c69f0505487e34c82b0a43b1ac480b521b81de05f28d7c699235d486636d88b2a42f0ed43a552158ea6484e36b8736a4230eb4197520f86fe1cb221ac1a712f100160b2800484931b5c1cb87f10f26226c44b87370afe1c02122cfe91f760924122843500160522906c8311105477622b91dca4170ed489652098e36150a903c6dd0e6d481618486b503e60b2a901c30d0591480618686ab202d47fe46d8072a2a7))))) (q (q (q (ReplayFast.packedGroup 6 0x4da61d992149b931d3c3aa8dc8a6cf3c8402b8ecea6cb4d849b1cf270b663c129b0c5b10b6a3c3283ec16f20f94d7e035932aa6bb12ac2c9935b8a2205dc2a046558caa086c9954e7d818239f293ec51b24f94d662d085c8852b09d414a447f87b6004c00e847ea46f48dc8a14ab38a2e02941ee8ab2a13b029484e52758b1249d29abc01300d641041fa51c188b647029aac1950ae9403e12a826f1ff649344b24f79878e40b24a1cf79201e250a9a9c2190b4e177a9a8c18721ed4d3e3c18352856b0be406e82b4a69b011c15e8202822f045408b80b89de73c5c77081691de5456e3a78b80a0534ba45d2414b8c1e16aa08dc4e922b503ae08d814b01d640a29a5c415020d4d267f783b301714b1e2c192c6823b121408e80d4a4131654904534780ce119420753458ba649123d9c0a308d61ecc0fa51f381460a9c15483dd23e53f4e306912a9c3308a470c47dd9fa609c43ee8292a68704ac57f4c3f814630fa0aece21030e05729a0c7f5113d4cfe34f933d84920ac299bc271266d4cee1308386a67308a414c533784de398298cc04b04c24c62734c1611cd1390672081b1035230e2720cbd5035a2ee2713c8631f9105760c282a505523884713818d02ba145c7205319854e0a8c2e18202a463145c9184c3f80b64c62616cc3f067e30b2998c17926614cd634f8734a667032481053318a2248ca997c5b30b623c12996c7cb037d49f6067832524f944863429120a65716942ee5329837e42d441487caa4e305bc79150c7a4e24b3400090c710c14c9e11f91c30b9607fa953c30b254d4c960ca80be921f10f42c384c3121d447628b819522394c8e8658ee29077015441d530b831227dc284930aa643033c93e531f8a0e0594529480180aa113c40050eb806e08ac054504780aa43bc819d0331d353d9e37b92de8863106402a822b08623d9a438c603089e190443788710fbe208c82390eaa63b418c97a531b8b5a443298cc3db008a246a8ecc42f1005422630391d921114c5e022842b10054c5612b8f04a62727040eb89d6a6231a14393530f84ae4432291c52307cd4c364378871100a208c1f580011ecd050e12c8142a20311a48804e299c52389c178530b8f82213c2ae443788a610da56bc5b515ad39f62178f729cf739ec73e82f0a6131b1c27d507382f641ca983c11503414c1639192d4a3e31c6c96a470f8e1e47c2981c6750c2d4a2615e804725114c06027906e832f108c28b92f90936065c83b5111a222056a97fcb0b0bd22c6a944c3eb07d216b42459288a2fb12ac8be52fd89563d92561c061084a2b0a97dc061084e02743fc8500a5bb116c2c492dca5f316344a7502388aa408a97bc13720d14bd63918638a29f115c284818f229d04c639181309eff01847bf52f38d4e08027acc1751eb14bc623481950171478e21291e2a5df16342b852ed87c21694225484d92d242644269252a5770a8c95d424b91361cda0a1c31f0496002c0a152eb822a04f2974c72f14aa1d5c3ac8ba0a5cf108c20752e584ee2bda7fbcff707d94b8e1fc8200a5c31a1439252df8c061872811c04f20454b762858400a4e316c493852dba0ee126a96cc1390962140296bc53f122f12a448b4a538dee294a96ac51102f2150a834c2bd20d1494e0bb9252a4a3114c92852d3863a09b48e3c517238d4b460bd8546a59f05dc4b1517d82f645f2966c6031fc94a660669298933f011c4cf5235889a48d2965c22f01514b26209899aa58f0f1c0e352c587c2073401841c58b020f1c0e252c384361782960c47d09994afe09b929ea57b04dc2558500a5770c1c1785137863e44da95cc03922f33a6c1179178a56f12c41618102a563180c3fe47c9a5621f2481252b5923e1892959c4b7030a42d2958c507092205a4297472b8c0a095439552af84be1bf431252ad8ffe21ba955d16d0dd21d1a954c76d1d4d4a9e14382c90d62151a952c6c109fd4a2e115910c9157180c45550939fa61f74945405180a2424a506c189141a27da3dbc0390256410c248816f0f6d4a8e3c283d09f6b0f5c3028fb4a5430eac3a55071894241c294fc4ab24d514ce2998818a53b1bb4196529b82c60c7c0a35299819e0682838c0d120e14a5e0e685aa93a318144e852958ba6103a122c27104891cf6261873c8487090c14b52938e2614fa3b1c3c70e621d8a948c03d0e554a3e100802b02094a361df928b84e2094c14a5289820a00ac1015287845e2cc23d0c44f0f414996932881aa50b142482e92508f4317543d04f7d86fa08023d0c5b10c060fac3d0885f10360a247be52638b6200f493183ea9fbb09447ee50df85ce437a7f4cfe9048d4a0e1d4837707954a0634485c6a4ff0a8c1538200858b07b4184837d0589411601f904484670a8c15386790d16171c10041278baa4912088c2e50341031e119823105e101660638059024e12ec088527d82ea056a93dc28f051632fa93cc11505e1290e12f8a42a4ef0624934527582f615024cdc5b10c0a09544cd80030f4149ce43a92448f1f1e3c8d752718c061e824cdd0ab1336091a122c253048949163039244a4df15b43c3526d805607ea935c2bd230149a60b189e4a4cf09ec53a44c988ca1322932c5771f9129a612f8a68a46311a40ca923102b93f2612a8fc8a4c7206c2bb90aa8c47181488687db0c45493e1e3924f2029) (ReplayFast.packedGroup 6 0x2142368475017a01b42038c03186229c42f68c2f18d60d0c60b494786161ad480b81f9050e0a8c9cf92c50882110c26f93aa8813252c4a38922880b1ad41518a030b3e41041ee8409080a191c9cf8447275537ee18586b5202e07e43ca921b02d60a1c55b8bfb1ce2410432e83d0816f016c05b477f8efe0f42636c2551e3530c66188c6d068630626fbc6970d3a31b26f9c89b22e933fe2f885f519f133b62f98cea98cf0c0c8bf4c5598aa313c1f28c66980b21fc6234bfb97f6301243fc87f0bea417a43fcc630bee30023cacc59075237d4143887f088a056467283d121161e525f6c2531e352f965a78b5b0be22d5a43fc28710fe33949518ad30f292e6e0c69398971f177c6714ad38a2214fa43fd2a310fe0c2c6fa8c5907521e3416486b50d5605ac7048ad3173646a46768b8f0aa22f945f685f117d533b66378c4f0be2319a5cdcb17161215445904ad390fe37d462c83a902b210ec0aa801f06161e3416486b50cea034c8f28ad3228605ac78c8b9b274233b4779826707a219742ee4c4799fe311a676c30b03da18e411e93a3011e2c325cdc30b05921aac14384f690ff37d462c83a906161e3416486b50cea4794569816b10fe18e40f683d1027a197404884270bc64bfc58c4b8f98ba316c2f98bfe90ff37d462c83a906161e3409e830b0f1a0b2435a809504ce3bca0b5d2a302be31641d48df5050e0f440b5878d0da61df42a343418682149c2948df6868337cc2958dfa82d70f4462c83a91c1237d4569830b05921aac09e86750cee0a1c1a0809109ee05ac43f86610bba475a0b5c15f254e05aa1a0c15f254e0d040b5d14302d50d061438b2f06160b2433a867702be4a9c8da815502b2007c21d83410cba17749d08a891e6d0d0613383411e2d2cbe0af8b8f27492c96676852b19f52a265448b9b165e15345924b9b8a9e15445cd53af86160e9c1e553ad87520682683c30b01ce341a8dac15f254e05aa779c78d02aa415c8f24c4d839607fa0b5c16b1de50d6630d8b1e86830d645ba834116b90d661ac834516952e5e2ab91b495132e945cb8557164d1bee37d8a891e351bee37d86f91f4131166218c4d0a4a31126dbc78307f131261d4819c980715cc5f38f1897f72fec2f585f718052fee5fd85ed189133366db85ed19994eae24486f10d1d4ea61ed93a78c62171a704c6c307564aea634c7550eb63822625ccf50bee376a0ced111033930166258c050bde31a2703c8f102791e56077818284b30964789416b8f2a3b740b58ee68f2b059c3ca4ccf8e9e33f2538ca7117ee301c1a18bf094e315cc5388c7b06b20d046674cff97f617cc6254ce399fe338a683c2c90cee0352680c5b11e4533fe67f85e70bea17c46834cff99fe17ac2f78d0099ff33fc2fb8e069a87358c65885f71a85444688881549beb0e9462cc30b07952e3e2958529171d315e29585291be92fbe22d856e97cf2f9c5f78c570aae31825f7c5510a9e31625f3cbe917ce15345f7518380ca460a58ad3a5162e149458a53a5963e2e4c2938ba2a747097c79f4c119826306c2928c10a743137c20784cca73f425480b4aaf81e62aba9c8c21327214dae10880b526d51b7636e889b04e244ea996c161030e270c996539d8ca609fa9cdc61508954e66925816f10961f4c0df539782de430a9cac6f713454e163018640a047013c473490b8836242a7f6c18d2045091e2889384801f1f7c7f68271001e091a9c9c18d21d936960f68da48d2b1a543655391841e00c29c7c6e70e894e360bd813088ff118442c841f08fe01ac9958ff8a7170f5c85641e1806e01ca0edc1e10006076a75bc229045e3ada9c4c599205d4e1e0c48b28a00b19cc802538587ba1164225530f85ca0b5c11a521f8a0a11540278ff2a163013c51fc039147d1f6e98787db1f91296643290b08e171c2c314871d14b1272e28b921f1eb2272a9c1c60d08ce416a9c0c42922b940260229008a6ff106c3db536989522b8a30bc5a50c2d04ce04f809b00be04ca90ec27b03e922ce36d86ff22ca22ca6d2c30924391c1e10893688e071c0c3338706886b0c3421a4d59875206926aac1ed24010d561aa83431b4910f621d843d0de131ee63d8d5518fa155c6b04c7b9ab231ec2a68c829ab3153c2a88d589b4f0cd41a783471b4d4df616c82eb009204f299ac3db0b724182210c0450842018404e4eb3845e08a47594dc98eae372296cc33f2669431e20a90c6a56f1b3c96c523587b248d20c5c047256d01660c580588f6300d43d8493b88ae24ea8fac25123e94d3e189934ea1a7033c86942b58d460ad298bcc3f262d0a8608a82a0a12f029484b50d7806a435a882c0472209436622290d8a6f71b9c22551fd845e2c2a573c42915cd4676326856ea1cb08bc8ce48a78b2647f22b0c26f114d10c601b8430831f109c2b040b184de11540c78ff121ca1e9400480b0a16f180c85b4669884619a27f5c6031fd642c29bcc6890b91077612e81dca517133c8cd4fcb878e3c7a03cc0791f964a2a876c45721d92aae20d8aaaa6ef193c74e52df8b261444253853f08520fc43568ae7014a416c31893588a4716c430183d710c620143ff852325bd0ace1599186a6eb1754301844f0c814dce33082809efb3df40ff53718ca60ed43a345cf8d5a27c42e7536f802e007c04d536da69209fa9b5c3b30509)) (q (ReplayFast.packedGroup 6 0x5941ac8c30965301b41b981ad06ea2c645c8852b175125167258e2d0b6e38da0d6c08d068a03cc03680e7046a0dcc1ae830b054625145948e3f035a22de3c6932118922b2c21d8441116d06b61fb8f231df206b48ae93ac835b06b45c2858d270e3cda594c345026e25140368345057a08d4062837118b23c247478b95044e32c24a2c08d068a03cc1fb806d057a08d4062840891e3311c7d044099e723c8c2db8f08868b08d41858bfd1c0e0d1479185b1081201b41b98b93061604f411a83451dce381c791808d16e20d741ba81ad170a136c4a288f118c631943c28f3d0e9e231462a48f1835a2e140b08b991df205648a1851b0eea3cdc2ab88f0928b327c5f58ca102c23be40ac91430f0a146c3ba8f3d0e9e328a0d6cb29035a2c62204c40900da0dc45c9830b027a08d41a28e3f011a031415183a916562e52204c23500da0dc45c9830b068a381c5fe8d0116ad0d165c9806d06e60dc41ba8c31011a0c2c5c9806d06e6381c5fe8375068a10243ca8945163d102630d86f708120f24777816f163130460b781651db9149e608852b0a4e3782608cdd50a52374a5fecb93011a08d4062806d06e60c2c09e8e0716e230ba5c9c30b027a02248d4806d06e22e4c5fe8c1097272e4c1858e07011a08d4062806d06e630be79c8f271dd612440b78c51185e310a5c9c2551725311e2d98f8a97270c2c09e80891c0e46a40468235018a01b41b8837306ba0dd462383c91726304636086ab18224aea5c9c06d07920c2c09e80891c0e46a40468235018a0dc41b9837519c61e143628b93257631349b28f09045232c2623c30b07f20f4c1d48c4702aa415c9b28d42988f311c23b83d307560ea46028d0118a531a670085271bf1316e906873498b3023c11c4c539a56358c6ad8c6918fe05047c24c4788ee2e4a618cb5d161a14ac5a840b787520e9c05b4c2f8be2314a60bc6db064645940454c11989a0b2a5fec3c907f12dc618586ab026e0b2c360806d06e20a8c23683f90792031a595c0c708d9023627a847500da0cc41ba835d06e213c426f8373162a02347048a79046a03141858b95057a04f404a90571c7e4aec1d483c90ae62a240aa8b2b1f0529e65a98b5d16962d545cd8b7116be223c2a68df2811b01b41ba837309e22c5426f8235018a0dc41ae833106160b941e9874d011a2e545ab8b5316ba2d2c5a88b710d7e11ec34d829f0db6225453c880f0b5e124a046c08d00da0dc418582bd189a025409e4bab910a203c6339199047232b2046c30b01e6023409e434586e60dd458a434186820d125c9cc1117562e4c6af4bab8a5614a46a64b2597562c94294852517f92eae6788cfb0a4e301a5cdc75b0ea235a25b4cb4505122da25cacf3904ba3c22592cb2517fd2e4e2938d5096e32d745a58b5b0d261cd2224c44923c12cb62238441006123c65d58b9507ca2e323cacb9317520f945c5457999a2090466342358b2608d2203d30f07a508d6036837306ea0c2c2a380f5027a01b41b983750a8e441c1b88043046a0b061188c4c846b01b41b983750a8e441c02180f506e2135424e84ed09d60b0421d84470882144406a813104690b06036837306ea150a11aca2b258a10345c741318086020c83340c580da0dc41b98375244a031409884e70a850316062823505460c2c036837506ba0dcc1b88b2d1c12489490c932102b6056400f83a9242a4aec2b78671034a0b2c82b83d3080e197413f423580da0dd41b88b2d046a36dc160808f0122338c32f932b0c710b06036837506e22cb470480c505460c2c90c922505820ea490a856f03410b06036837506ba0dcc1b88b2d1c1208d40628db70f2a15e495d83c9026e0b0404a84df16562a2477d45798d8e2a2472140c580da0dd41b884f306160d741b98b2d1c1208d4273857b244a4864092813709e2136c4788b7105d20ea40ac8a110af2197c23b86392656183c30891d7018a08dc5c740c585460afc3478489018a305c7648edd1df63be45cd8ef4982f305c79b8ee7265a3b4a60bd08502ca2e747674b7186161022160c06d06ea0dc46db823506ba0dcc596922502b2251c49b82c1008611b404181e500622cbe08e80d5090213da236c0431456026a160c30b220e08dc5974235965a01b4185813d057a08d41ba837101ea0b0407382a31b6e11b417492250cbe18e4995906319c6137c2444b2f962a2cac77c4b2d85ca11b245bc065116d2c565978b1496572cac5968b7123252dd607a813c96e33cf40b48eee965b2cb45b88141162e1d6c58f4b7196ea1d6c5b84b2d964e1d6c5964b2b963a2dcc0a08b2a96df1d6c58e4a71912a223c44287f314e244d45d78b4718ce2e52538cb73166a319c5b7494b84a23c224a3c4490c7122de17282ed116d25160b78ee2926f110c31c48b7814645047f7487f80ca02e23cad219244a15d2236c30b0cc60f4a203cfef011e101a204c78507a5101e036830b116e04f21a2cc6518a2149462d406d861601b417283ca86470e6c191416b8aa20e8c909408b868a1cd2036cdb70f2a486c683816b00da0c2c11b8ffd0116020c04a81f303ca0d0c20285f1129a252c0184405928a009c0184343926e24e4018406d8f2a486c0b5806d10fe311c23a919480db1e5490d8997050e4a8c2a38d0702d631641d482e9275e38246fa830b21e237ec2028409128e) (ReplayFast.packedGroup 6 0x17403f805f0146111c90481091246249c1449373125101fe0f982bd0e9a1ad4198802d088248244a2815b018a24fc49e894d12a224c44928df718ce149462d405f80ba01b43c682bd010607e40f581f302660f2407981690d6a0dc41b9835d06ea0cc4018805f0cfe035409f807f09d64b543628e251c7e05bc5fd407f8cfa0bb4363874d09ee024421685c70c32197413f86c30d8e2c545388a790e062da202fc78d010607ac0fc805d006210bc036813307920c2c1ba835d06e6020c0b480f30f1a0af402e81f903d607cc35a82a301362cbc069805f0d060554060937280bf2cbc069809b07921a3c28d81590182017c0d2843d0cc615bc2e384d5156d017e069868f0a361cec0d2815880bb0c2c036878d057a020c0fc81f302660f24079816906e60d741ba82a3003e021403f805b00ba4444362805f17f50e6e1ed83e10b9906b659281ad17f617dc2f78c5718d1055635a82a321fa1ae2099c13300fe0244185839b00da1e3415e80f302d2020c35a837306ba0dd415183d305d20ea40aa84810a8e13dc062848502b2450c237851b08911206240887f01a905560fc81eb02aa2cb42a180c482670e6c036878d057a1e44079816901060dc41b9835d06ea0cc4151813305d20ea41d5892f003e05540628547209e1354062851f0ae62a2453c82551e7d24be0fc8795885e026a099c30b07a5017e062854709d6026c099805f0f290e6e185806d0f220dc41b9839b07a60e9c403439b861601b43c682bd0736020c0fc81eb0f2203cc35a837106e60dd41fb807f125e2cb44a29095124624a41448926928b0f7c1ed8543096924fe4a0893f212924be1ae82bd0d6a0dcc151848101aa0f4c43fc2e9075249240ac84b50a363e9a1cdc30b00da1e3415e80f302d2020c35a837106e60d741ba82a310fe0fdc048807f09ee1b1c1e983a9075624bc1cd811d090a450c0ac851b234e112687e93a0873707e40f586b5054642542248b2d073521fe18583f700da1e441b88373100d02de05b83d2900f2c3c585828916191e36041830b026e409a35cc2a32576017410f452787ee2314332846d88ba196a1dec62726b10e6e37889b881e70c2c041859901e607cc1de40f38b3201b41b9835d06161ae4278878d061601b427385990d7203cc15e835d010621fc293846d07361ad455b85cd07a60ea42cf85f70bda33346498141100d22de17483d2911f145c990487f87361664036835d06160fdc23b8b3504822cca405c74f168d201e1288ef08d730c2c2cc846d00da0dcc1ae813d09e2164c35c47959c52058471246b98f2a0312293c527073605a4036835d08ee1ae23c6c9010f191e56480815508ee4dba35ccb6704822dca293c30b0b320fda236c30b0b320fdc036837308da2fcc29384f1183d149e036837302d217dc611446d873601b41b9835d051209045fb439b8b32139c0b4806d06e20dcc1ae837506160e6c1fb8c0917e2302c60d8c1907a60eac60e874f0dba220423643f7874e0f4a1cdc16900da0dc41ba839b196e359c2fb84f11a8d0e6e0b4806d06e2149c1cd83f709b6355a1fbc16900da0dc4185859906ba34b436d88c5066224046b48c810646202441f8b968737149c036837106ba0c2c1cd8ca507ee231469843f780da139c1ba83310e9e1b5c403439b8a4e1a74295806d06e20d74198830b0db60e6c4628cb90e9e1e54899888f0fe6226c1fb439b8db60a7c35c869d0a5601b41b88331060621fc1cd83231012202c44b808b0e9e17dc45b8e0909b6081c3d7810f09e234fa45bc06d06e213c46a4487f8b32139c036837106ea0cc4185894510fe22da4a2c599061628e245bc901190521fe36d874f100f22dc899452789ce05a4036837106ba0dd41988cab1a9e34a418186db100e354c3a789450a4e21fc404480789ce01b41ae83711a520a7c0b48d4f0d721664198830b1c12136c48082071a9631e41cd8323021e201a4a2c4e700da0d741b88d2902d2353c3498375011622de44a887f910a11b23cacca5182e31c23c8c083026e4812293c165226911b618184f10d961a5c34985f71ba90fde89a9175027e15249d6423587561d220b4c0830d6a4d3a098d2711dc503166088ef902c23b9a046c46910fd022677a8f2302d23b8a041c08d09da023407a830b027a0314036837306e20234883808901ea1adc11a837509ce13ac23687910106120475684b48107020c0f280430262234c456852911c90b0602182c0818b01b41b88089046a0ee409280c516ae2d6c1fb822105321fa446d85f117ca01ec04a8e8e87ef0dc45ad8b570be62cc2062c235018a0d6612a8f3884fb1d6c5aa4089811a03d48838235018a01b41b8830b2352135409e84e70112313413e8e091e7238fc12a92bb075215cc63d8f3684fb01b41b8808d01ea46a4883830b027a02246268a2b04fa415c962809109ce1354062837306ba0d64624919b171d0d661b9835d02aa38242b9837106e60dd46088be71e7e390c12a92bb06b20f247a143598dee160c6af43458c0a403a1a0c16502de3d6a0d6c527188902361ac81ad00da0dcc1ba808d08ee0d02046c34501e601b415e808d07ee03149b180c500da0d1415e936086b306b4046834501e60fdc03682bd01ce03141b8837306ba0dd418582a31652251445b835918621e545ce861b02ca3bf21accef51e4e))) (q (q (ReplayFast.packedGroup 6 0x15f489188668f231814534478d93ba167c4a14701853a0e547e3866a83471a5c5cb81a30d951ae618983528d430eac536468d857a011c947468b8af2011c90045c98a9a0e5c2e484c08d0f0ecc93c466b8d3e0d2c1584667861a1aac5799200892f199c33584968b93210445045798d56480a193c14d064d0b2e355830d0595048609091768a8f043409744af821a11ec06e84bf1d4204ba24ac36f149d084e1098fa489031a7414187f70f2620e444b8497089319ac3804403882e100a223c607089e20ca1e4c2e105be0b541718e2902ca38f21cfc60308ae20ca1b9c2a50552145c8d2423385c20b5411e823280ff0dcc723825500fd0dce03f82531c5e0b7c17083730cbe09fc3408e4f1c564c64719839f23ae051471c934b1c410e7e1b9865f1c9e09c471586631caa0b5433c835305be1a1c3a3807f049e0b8413f82a5054608f470781fd045e18c42bc8cc30e9e33121b9c25100fd03ce01c841b0f8a1e943d3880511b603cc1f542c7845e079e1e39000810309fc05e407f810201fc17082df04fe05140f384751c9e09c470782e105aa1a0411e9347045e38e420c8cbc83cf01fc04082df05c209fc449868b0bc6393c71c827103cd06b6211934682b310749a340f38bd2458a040c2e105be01fc14286870cf20b5417182c7266e05640408e7b0cc61d1c1a983731cfd02060ac807f01020b1c07991d7266e0b8416f82851c7219e416a85d51982345c72386630c660d4c6cb85f31b3d056603f8081058e03cc8eb81ad266e056472741e78baa2d920acc6190d1619e41e492cd02b2171c73a839f0baa079a0acc60302b10f26430882b26ea38e20d6c2c701e6475c04082e105be01fc1428e5d266e01fc73085d51982345c1148e59073e16b43198e5f26ea431443740f3858e020417082df00fe0a14343867905aa03cc1e48e5f1c2a198c117874706a6398c99b8cc7035a330c2388755197d0f2607982c701020b8416f807f050a19e416a82e3079208bc02784471cf6198c1a99337035a11d459943c981e60b1c17082df00fe0a14343867905aa387470d82750cc61d1c1a98e1f06e706b4238847516c62d9c3aa8b6a858f01fc34041e780fe393c13a84570c06190443788631c563d54719408784ca2d22040c2d505c208f4217808105c201fc16f8285266e0b54170823700fe1a0433c80870cca079c1b98d131b0636040f882c686e70dcc1e485eb1a3207c46cc43c99a2e07c46cb43738bce17c46cf41e78662074415282a30f061ddc3b78781070e07c41b981e70bce35cc6bd8da31b42363c17a86a12679079e6bc8d9b1b1a36740f38d7086e735b46ba8d871b0a35f40f3c2f5267d021e33187f90359020603f868105c20b7c14286790102198c3fc8087266e06b60d681e71a26360c31982c78bca35fa0f3c5e70bd634643198d98835b360468b8d9f0c6617c46cb408785aa020433186790ff201fc17082370d0208f48eb8043044211c423a808705aa0b7c1e686870e8e0b84142933703ce06b473f8e73078229520d6c5d51cf2397416384570359079e4fd89fd1235020603f82d505c208f411b82df050a1a2c33c83730b8e0f6c0f8807f05524cdc4de81e701022d221b9c07f04420b54170823d0d02475c4ee8e4f06e60f2496690c710d639743f79184888f09d422b91ea880f1d3c3a88d9086e7396c1b98e748793397c1b98e76873f010c93f439b8b5a43121b9c05708a209d48f5427d878e329a0fccfc9119e22320f5ce270f3106b645e91eb009a246a0b4c8e902bb1d5c47041598c3e16b44ee407f80fe197c3308e471caa38840ae8f7881e70b54170823d01e6383c710822f02ab09bc7e48109a49a0a4a079c5ad0b6616c47158e33009649fa03fc65f00fd02463ef901280ff391c345867905c20b5404885c701e6042411e823300fd042634582e101e647cc2ef80910cf2171c16a866106a6028c02d80c11236237446c85e511c103ce33c868b0122171c72380f30182010c1328e6d16ad03ce00d80130cf21a2c04885c705aa19841a98e4708d6028c17082df05c608f4079847708ea2e3c671919b0c8e193c22581f50ad206842888109008e01fe03f8e6d04ca32c2084c67905aa1a34171813d096a457a079c2d505c208f433c868b0122171c330835308d63fbc32780f3045e383a079cb431682179459f409185aa19e433083530d160b8461f823d0122012c2e4807f04ca2cc46588cb508ea17c465440918d160b848f985df05aa30fc11e86790cc20d4c8f98c3f05be0b54048847507a6383c1178e551c7210641e38cd28123383c1178b43168217ac257408b8b2611e2041c5eb15b901fe1178e1880db15b41db811f0e921a14266405f873e042c482405d861601b41ba837306e2020c35a816901e6017402f807f027a03d415e808b080e01242e6859f08ea06b44a58eb7196632a42f58cb481170c2c03680830d6a05a4079807f00ba04f407a82bd0116030c05183c907364aec0328aaf0b4601242e6408b8d8e11d427b40858ace29b203fc06d06e20dcc02e830b027a0af407a80d700be03cc0b4835d06ea2c544a58b51161a2d745a58b5b00fe1a5c747808b112a203c5d5849509be106c5a7407f96ba09f45ad405f80ba03cc036837306ea0c2c5ba854680bb03cc0b4808300da0dc41b9835d06ea04cc3c682bd03e6) (ReplayFast.packedGroup 6 0xcae1b0832a86cf0ea41d380bc869b11ec2a3883509310c86349875b0d950b163bc86b8855b4d3c0d3c6ab1b5a1aa46eb86a51be21b3436781a7055a37041908331067e36e41d283ce855b1aac6d681a717ae0be43548dd701ba0a743538de90d4a37c40d7834b0ff61fc43fb8793201620e424a84d91bc614943af8480834f13cc6f182c5192a069c0d98dc0834f1aa46eb86ab1b5a0b1464a86a51be21b342798de30a4a13846ec869106ce12f406f8c4f0c6e20f455f854f0ae61a9c6f4834d1b0e0ab40d391f71a910ab61568f1923ee125a162c6cd0d9e0b144808dc0858b1aa46eb82c5022a1a946f886ab1b5a1a9c6f482f5069619ac39981d701ae33ac8d48b8c858b04542708dd908f61a946f884f31bc6149436786a71bd21aac6d686910cf21b043fb87931072225c21f8493189e0b1425f8d87173a2dac6f685e919d512fe25f82c58d9a1aac6d686a51be20ea41d78dc11b720b1496c44bf8d9e1b343538de90d5636b43528df1097e37041a582c50b621c0a25fcac71286125e1b089251a910c861a68d870d5636b414e86a71bd237c434e8bd701ba0be414187f10fee1e4c8058839112e0c8424a84d91bc614948d984970b621c1224acbd70d3a122c5458dd909f21afc23d810d10a612fc8cc857b0b3a1134282905d0ab90c8680586ab1b5a0be414e867517ee06c46f68de309b2376435f832100be0fec10385de86cf042c0878bd709c237621a6c3a706170c4c1e942c5863213cc14d8de30ebe37c2143c53b0ef626fa0fbcdef1b8212546d6828706160d346a481f7066243c46f483671be20d4462780ef058a33b21b3c30b066243c46f48a1319d907de1a68d49092a36b4143830b1bde07dc509837f129233aa0fbc34d1a9237bc24a8dad03ee220c4188dc11bc61d846f887870d263c7c1b2837d1b72313c2948734869b0a1c6f784951b5a07dc44188311b82378c3b0834d0d2a37c43c386931e3e06e462783671b721b6c12a86fe8d2b3394420434d869e0d346f88ce5189d0a1e6f182871b8107de6e08de303ee0a1e0dd8bd683ef37041808de30ec245fc6eb82870d2a33ac0fb8d490be637a418086cb0d2617b46f88ded06d24ddc6dc82411b0d1a566e083010ec245fc6eb80f5240a1a546f444959bde378c6e08761235e370424a8de2908306e462744959bde0c0434c849511062afc14180d7056207440dd8bd7171a46b4675884103a637a46a4863304c91256198834906960ccc6278df11b7245540d98c9483ef45fc2f98dd71bd207dc883414d829a0ebc24a4a1386fe3692193c36b064d252687885f31bd124961208db8908317cc6f747b38d4e4d3a3c7c50b0a851a8634c87550f1e0a0a260c6a90d710b4e35f82d310821302328c22f1a45159e9bd8ce689af421c05f423587561dcc1e9830f0ca23f3c23a84d70ace1a8411a92a10dce194c48387b30046006c54f456787561dcc5d48bab06ee0de47e7865107a60c3c189847509ae24942b3847709fd249649284432379249623a89bd0046006c492809d0ce6030c9b887b30e8d135e00e8015013a135a492c47708ea26f4016801b0a0203f44a2465197560ddc1af877307560f4c16d8a1317ce1924328819d1ab200b42b589bc8ca32f9c32983ab0ee60f4c509830f05b63f3c5d5837906ee0d7c5d486510e9215ac2b291c7124a2fea3a0c7411dc5249632689070a8600b400d80fd018a25242f6892497f70eac3b98bab06ee3f3c1e982db17ce19443a485650ad6284c1898907122a25340db8acc8e83058477a46518ca219243a089cf03412f9e1d5877307a60c4c7e78bab06f20ddc5d492a10e8e34bc5fd856b0ada19cc016801b17cd2fee37386e907561dcc1e98a13137a4a825fbc6bd041a017a5f5c885235d2f9e07e894509f52f9623a8ce297571dcc1e84ba9860e0dc41e64b9d8d8a086c1784b99915e490a5cbc16f02e23b825cad3530bbe0f840184a4b88524542252c4a50966292a5c9c7c504ea115c85f4b918782094c8494adb828a084456d4b8584aa09447864b75882a3f722e4c10d0b912c562d88fc0816314240584b0f962a2c3a2bac4cd234e15d25b9c6c725492dc621d847896d708443434b6984c24c72213c4270bae47525b3cfbd0c061ee40048fd895af08a456b4b658bc23a8c10e8956969748ec91e849d0e1d2d262879156966b1b1c362840a96671c8c38d866495f72bec5554b2f9c0638143ae8dca96570b6c16b81a49653037c1414b25862a0c5c27f4b15962a34ec3a78d38962b1d5c3a98d66961f35ac69e875d1ad12c3687d938295e70c1c1878200955f19cc2e34a79a1d2401a538ca3904c224da534c26126991cae20a872a949f17cc5314a398e1a1c7c4dc49718a0a1bdc83642c98d620b22438c25110e11b6689f89708cdf16048a7444988e620c422484928b3b1a6c36c859d0cdd27f637b92b527292606245898081e71f143d588750c0e09dc22b80f30c8127ee12e822723d126f622d844a933702d4808494386ee0f3a068c0d1008e05ec15e84a5020924fe22d8513089524be21490549253249c61e8c410eaa30e2493c92718de1d6462e49278eae1d84630492388aa09d4398864492374d240d048cf84de266a251c4a32669228622891ec912b01ac2ec840e90ff1754438c271211120ce2ea827110e1203e28290150dee)) (q (ReplayFast.packedGroup 6 0x125415f802908860f6c00d83df087200b4155893111da03f449c89510e5a1a9425a8725127a273c37280dd070a3dbc7b68f5b049e141c29888490c0a21a249cc2ab1242253424a82bf126a00a442083e107b60f7c37987530df625541c48f2720321bdc3548f6d01ba24f2498c92109e62532490c495057e24d4420802f0036008c016875d0ec21d5c4a8894112aa1dac36f8913124210140d788ed09e217c449c4495857e24d4420844107c20f6c1ef8023087200b46218495129a1d843ab894112aa1b0c6f2876b0dbe01fc05f815712421c3c4dc8a850d6224c449683331ef6061c7a94495857e24d4621802910820f841ef86c10b2625043ac895500fe1c3c24a4c43908211042a189510a8a1d74272894c988339943874be792a225343ad8940857f00a41ed8f27057e0f445f3837718852f9e01483db1e4e2f9c15f83d110823104621c25511713106220802d06e20d7c1bc815b07b6006c01688e111ca22b43a7874111d203f418888c4987f159447e4c3387b61d04618c01b005a03f4273810497cf0c4c14d83d117ce0ddc1ed86b90d5211042a282bf005a0d7c0ad801b07f2041404488ac97cf1ae435383f900520f6c017801b04062f9c616d3151e4d2f9e15f88b893a70f841ee8be6857f0afc1e8425984b23c9a15fc02908860f841ee89d306ee0dec15f88f5061e149a15fc029057e30b423a89b71862263430d89aa986309544e685f513ad26de4db8a870bea2b82616c3db1e4d0afe1f083db005e006c1ea85c7057e07ea4e9cc2d186600a442083db1e4e199423a847704aa30c44e94c3387f20c4c14d838d074a0f4a618c9cd07c20f744ef8a790eaa17dc47a864d137530b64208379186211dc6164c3188ee00b4220835f02b60de41b88841003630bc07e810509da3f3c1d58c1e985f0f6c3a04c2d9282254411a875112a9308e12a8f26983f307c6118ad50e9e2b42611c7550eb62bf260fcaf515f21d445664c1d8d5e12d2604c3e107ba193c74c4bab82823dea0ead31303a6075450e4aa395462bf43ac8ad095471d7c3a98ad483ff07fc57a876115a129c606e8f688f672be43a98af4879b1d6c52b41ff8eba1d7c56641a78de24734538402987c20f745d581a703fe18d43d983cd005217cc2f88a0594fe23d44ce47b387c20f7457489df0bb623d432789b305122802014c1ff0c6218d403f8bab08860f84017801b005210e41ee83cd0be61ecc36186df154628e481b8203140a2f9e32685da940b0f6c5f389da8f6701fc4208a050eae1d543fb87b307c20f7436285df14720b647fa4a0587c20f7457888f513751fde1f083dd0fee297a1e6c63100fe21041f083dd15b21b142ed85df0c9a28e416c82e515ca0f343ab8a5a90a717d42fb8adc83ff0f741f08bab034e07fc4298a0491770b9445d4a0590822ba457685f70eb629fc3d9c471159107fe0d38bab108207fc57489e515da26bc3a7830f118a2bc20ffc3e107ba07fc2ed434d87c20f7456c88f5135507fe1f083dd11ea19344d989b70e9e26ea0d3c84107c20f740ff85db11ea177c8a3864d0ba20b64172829b06a6069c1e98a671332296c53585f50ea229342778a56834f21041a681a7051a28120d3c8410ebe1d4c56a8ae509de17d40d3434d936e1d4c4dd41ff87f21b0403f8bab07b600bc00d8a21069a18d431888f70d4a28e40ff89db135e0b140e98c0914bd0d361fc8bab144221041ed801b005a0f74576869f0f662bc43a88ac909e6139427784d91222040c54e8a7f156a0be406e8f6b08320d323d9cbab0886306452f87b30c7208d446e4c19878e210260bc6c30dbe26e2608ca630bca296a335c2f50cd52a7e57085e7150d196e221843909260c3c1fb865a81072a7c0418a7a953f179c54f4c0b94de179c54c4c09868e3e1a5fec47508ee2fec4db89b30eb6269a5fdc5ed0bde2a0a5fbc241148d2eae32f8baa94f329e44e64be79e26096c7824bd795062a1c3a78a8c9427284c4db4835906a22d25d5c3db07ba2e5e7908b6b8baa3ca2586c3db07ba3e5c2ea8f9a958f0f841ed802f0036452435385cc953f17945414a8b8482280233cc2d50cf20d4a4f2c9e515d929e64ef85eb13b5284e4cc875d13652796574875d14bd252657a85ed136d249654185ed14fd225e5268a830eba2a1a420c3db1e56210474b8039124a3d1c44b92cb1287197c7a44925912e21041ed8f2b25723a5a44bc3dd1e6921061ee88411e69214e32f85da9083006c72b8e5523b23b6c02b845107b63cac44687a50f4e208c42090ef1e91210643183db1e56197c8558f46907b1e940a1c7c10fbe050a41cc30f07ed20d62f688e0902b110421c92608fef23d44cc4793863a3eda1abc441005a24d41ab8a7914cd1ade463847514990b3635b82cc8ef3429c52847358bd229fa19ac33513920cec5054335866a0ccc4e047338d5a171a382c469014614549cd462384ae188a381c2db10291bfe6168333069630ca36dc677262102ae2268057031a02ac367d07913c910fe21f817102da3b9a299c4910a663e72244c013002e1314244843b08191a5628a91cc8a8f1b0427b4529961a0fd225fc4550a0a3fca25ec6350eee1cb224cc44f1ec1125e18a8b6a892b1b7c35287670e4d0b462a6889b2016484c168916889270c3c46244818d4e171a21fcb971e2d0f3e28b846926a9) (q (ReplayFast.packedGroup 6 0x2aa42c688fc821727b44b58a7f141e23fc35e820d05ea076408587008a572a644fc897b15b2287448683930d7a083414e82f506db1fec0858fc686af0cdc12780df067a24dc1a784ef077200a427983f909ca0d5c30d8f1b070e0db41f28aa908ee457447e436d951a26744e9873486af25ec0d7890c867b47e4563433781be13bc19b847711950cde272802908ee22e446683e511b20afe3198480840727e41f289ee83af25ec1f2896e82af0f841ee8a0481bf21043ae82031081024e1db89a881130f94562402990820f6c01482bf03ae057c0ab836d066e024c0448357086a3c9c06f8afd0dee3db4272893081bf210404480df03ae1d4c19e815710820db404482bf09e610d206fc1d702be055c044809306ae0cdc15f802910820f6c5338a0b1e4e1bdc7b680d901be23ec2768a50886b2a8c5358a670ea2295a044c09302ae1b040eb815f08820f841ed83df005a1a94044893513721c3c372815b1dc63c4c0b38ef48113055c352809303ae057c014844307b610e43968725139e0222049c33702ae075c0af801b005a024a1b6c15707f2055c0eb815f003600b41b68093812604121b6c2bf06da30645058a6702ae075c0af802910820f841ed83df06ae1bec1c490190d522944295886886db055c35283698cf2305a1abc4410a8613942a2433d836a246219bc3f902ad080e0ff847711c1055e1b483570406055c19e833705461ac460b415786ae21043ae8203005a075c0af844102ae056c15f802903fe274c4f285e515c212546194357840600b40eb815f0882055c0ad82bf005221041f083db14c60d5c5338f2713a61bdc3ad89e514ae25044b383b70aca1d2433985c718210d5e15f8a630406075c19e8935182e1ab452d85f30bca1fda19ec1d702be006c01689391259080e01681d702be11040ab815b057e21041ed8c1914c629ac3a78a6704060cf41ab8088867b0afc60c82031416298c4208a6b0e9e299c1e681d702be006c0168537020a0cf2101c841057e30645318a6b0e9e299c49c893c82af075c0af82bf005221041ed801b005a055c1e6836d0f661b941a08e6b020a0cdc5508a2501be0d2410189211ed10db642082bf02ae0f340eb815f00520f6c00d802d14c629ac3a78a670dca0d047358a0b020a294419e80df0e5a244c1b6853914b623dc4e443cd886a29f20abc2bf10820f841ef901902ae25440ff8a63079a299a4a8c1d702be00a422083db003600b41a086af020a1504098415783ae057c0ab8fae928328c40af844107b605047c085450352139c47d4157888200b40ad8c3f02ad1ece3d9875d0eae2bf249ec02d03ae057c22080290682056c617493980520d040eb82bf108200b40af844102b60f6c1e3893906fe0af461689c892730f6c49c81631de924e61ed8f12925b0414255835687871b0c36f807f13710d5e0eb815f003600b408286af057e00a4420872518621b7c21a892d14ad0cf642082bf03ae24d40af83db078629ac3aa8a570a6e294406f89211ed20cf41ab8a30926b057c22083db246639a473243c38dbe1b0c0af844107c20f6c1ef802d0e1e26e43578a510a82037c3b58f6902ae0cf45428a30866f21041f083db07be1d5c19b86af096a14dc21a86c30dbe01fc48b433783ae0f6c09881d702be210422083db0a8224d419b83c31ed10cde0af844107b600b4498876b02ae2a1449c8337140e037c51b4337866e2eaa49cc96101be25ba49ac3e107be248449886c300fe1c3a498caa901be28b2490c3e107b60f7c7338c4086d3210415f83c714c50d0635886e506d21c9a101caa100521cb40eb815f07b600bc00d802d0e4a244c3588add144a041406f834106da080c4ef88f783b23d8a1a0c3db1eda057c220802d02b60d02434c0df1ed912561f083db211912061f083db0901075e42083c703ad10d621a8ad50eae2b3221ac7610eb22be2134cac50ec22b720ebc02907b610d41ea82bf07c20f7452d892114ce075c4cc88f510e6304452f41d7857e296c4908a6700520f6c793807f086a21a424a83e107be075c1c188f70e1e075473741d7857e293c1ed8435057e2484533849510d214ec52b89311416075c7c380290d4a1c9c3728a3104d20cd2498c2bf0052210435892010e4e298c36f892d8eaa29aa490c02907b63c9c15f861b139210d40148264886b12540178921003610d47be82bf14b621a4014844107b63c9c47b8203070614e453187f90d523a7a47bc38106fa299c30d89c8886b0afc4908a5b00520f6c47b8a671e4e186c4e4843514c614e40f685f3133114e652d83e1005e006c1ee820111ea24b221ac8f7124221a4220802f003614e429f86a9086a1fe4100453987b6210415f88f714ce00a479386f910d2125400d802d0a7229441fc84f3141623ec0818a7091ef24844348495057e14ec52b82bf14b600bc00d893114c623dc9714931857e21043aa8a6b13a624b62f28a5e924321a401483e107b61ccc01483db08820f847ff8e9e90d3125415f802907b600bc00d8c19125a299c39683810706248415f892d14ce00a4396838313920e0450583db0b9e296c0ec8868925b210401483db1e4e1bdc79149219d5e080a434c3db04aa3e3224ac2bf0052210449a849512422534434875f0eb225444aa88ed8d4a1b7c39248699242253443483f9125921a64a08921129a) (ReplayFast.packedGroup 6 0x233446885250c6e466445880d725d50dde2a78ac0840b14341024361888a44921aec3b527390b463a882d086ab094c89b433f87be24fa19ec3d9088d0cde20c8f5c86470d3c1aa42fd8a1649d20b5c75102d50be62318426850f0e0c14342f788b24b9a089c1131a0d0b1635282c485e7118c44a42d387564aa204ec6f301390ad601a925a856315fc99442058d0a243a0e9c42d2139043e0b08a0c813b0ac40878841013a074c60f8493040a193415a8bfd15d10816420809d03a6307c08783ab118a0b649ce820509260f841ee83b10bc6075415ac75b134e17b456442b1908202740e9802f0036008c01688e10eb6234a102c10f108202740e98c1f0756110400d802d23ee2ea446283d117ce150c188835f01fa056c06241d5948e2a2c4ef41d388e20274087805f10820f841ee81d3092623d457c8bd70bd62bc20e9c09d03a6274c0ea89b3133a07c62f589ae83ab274c49289d30bee17bc57441d3813a017c4208af917ae17dc4dd4141834e00a204ec14109de027206fc1d51356264c0ec898c813b0504272810f00be00a41ee81d301be0ab41068aa9145a47e42e884d909e626ec5788ac1123a0bdc04e41d3821e050435c86730b1a1dd20d3c8d911960f94466408981122a520a0c10f00be2104220801b087200b40a081a7055606a456a82ad09ea13a448e84dd0a7e2aa408180dd0ade14942c08f7483530c4c46241a7821e0c4c0d3805f07f228b20d3c8c5021d0506087805f0d72104c15f831300521aa4462820c821f017c0368a6b021e0afc4e98a5b14be179c03686b6821f01b4531884100be29ac3ad8a5708e2225c4e98204821717d44cc40d987b60f7c35484b4812718cc0f883d480bf01b4420872f0126307c085874f14c6069c420874f00be0e94512802f003600b41e883d306be0d84187831113be25344d981fb122a03f480d405f90821d3c51286d70d7611041f08023087200b41ee8a47073a0f440e98377129a056c02f89b3061e23d432d83f707a62ba450083a90c7a260c05f814104de3d3a02fc703067e1a7c14e82f7056a2804104805f07a60ea44c1832310121fd43d781a91652043c48a8aa109aa2ae202fc29d05ae0c4448a80d924421fc402f82b112090ad617b833f053a0e9c60483f715d20c44105891501b248843f887f3120a0c8c158c10d1306158c55c41d390821d3c5238703144a0cfc1ce869f053a1b5c35d83df07ba277c1588a01074e30241fb8ae905b20bcc187831103a609fc4d989150fe218ec105889b0e7224142a4810d099a2ae2158c8410e9e2fdc4ef41d385e60c3c15881d31365069e049806d1082042c3a78a630f7a0c1c420874f129a0f4c38183a900ba260c0d489148217042c0368a67056a22ec0d342b582162bb40498948834f01b4533872f00fe110c22083df061e08dc29383d307a20ba41d281a6821701b453383e107ba22ec2ef40df89ca0a8c169409d80e20ff425740938e5e2104220801b087200b404e809309ea13bc274891909ba2b441fc8aa50a7e2af42b78a290206153406e85831ee9024e15f809d01262a1a04ec2bf00fe037c39788410ea2042c56284e505a613cc15f8a1d09de139400d802d0206139454c890d01ba0be453d802909b22ac404e834d07fa106c257409d87b6006c01183dd044202747e6410b8dae21043a886bb00521a6c15a84f509de13a448484dd07f22a54556810b14310ad6420875101be0ad417e833709822a5219bc4e507c20f742fa89a111ea179c54e42fd94ee139453742b58dae21043a886bb00520f9415a8a7685a71b042218441003600b427986ab13721bc41d2835d226203fc2bc42b580520f9434d84f307f2136447f8a0f14e6042e23d829d0b6a16bc8b582b481bf1cbc0368029108210d42728a51057e13bc52d83e5149901b60148841077201b43978753086a1ecc27784e5057e2a1c55283e515c101b603680df15ea21041dc810b112e0b4c2fb8a1285a72bd4420889707c20f7447a82058bd62792085c0df108211c40ff40df857e01b4570802901be2b442778a8707ca139455240df80da024c54384f503762462049cae10052104c1f28aa50d521fe44db406d90821d7c06f806d01262a8c9b886730ff20cf2049c06d01be00a427282bf09de302410684d9076a194c9b88d2f0e9619cc36a86eb0a9213cc3fc809303ae0e5410289a1153a240c548810b146d08161f289ab15b224345588a4102170bf4105810d07fa0a7c1694093933a29bc53d88ff14e628d453f82fd04161a7408686bf08f60a7c1c8820480db037c014810b00da1394049833709de0afc1064337805234bc27782bf066e267453d864d0e690cde326833707ca0db64d583578bde2b6219bcc0b1539024e01491f909de083404986730ff108365468ae507ca2aa2036c8410ebe00a41f083dd154627d40368393155a1afc19b91f907f21fe447a8ac514321aa4564829d05ea2a5410683e514ee13d4484810d23710cde420833d1545042e06f88410ebe042c55189f512ee0cdc19ec357158a0afe15f833c86af269c4e985e915910cde1c988410ebe00a41f083dd23f20fe43fc88f5158a28643548ac9053a0bd454a86bd041a0f9453b84f506da2422085c0df077200a41f083dd09de0cdc127834f067a24dc272835707f223d4279852b0c363c6c1c3810b07ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5740eb41a383fe305c2a786ad04d20f9454a8761154105ae56689d30bd62b220b4c6ad182d056e02e885302af274c1fe414d80fe055a02ec07f00ba056c07a814d02af1dbc2d7806c829b056c02e80f5149a29dc541876110821da40ab8169012a00bc00d8023005a06e40d9834312d603c408a91a9133a0a340a64169949a29dc0d9896b02bb0e4c27b415794ee055c526414d933627b207aca4d14ee2a343ac884101ea2a0c3c3814d02af06ec47f414d94ee2a34017801b004600b40a68a6f0a7206e41a1414d86021d6404a802f0036008c016917f037222041a1889b036625ac0a68a350dba45d44f68549054103d63ac8841005e006c011802d0eee2a1c07a8331069e0d441a58339139a0d0c5078a3511d623fc0d8832712d503d63ac88410eee2a1c07a889d10621b5c7d98a6f037613b447f40f5872e05ac2a4854d12d612bc539405d82b6017407a83ab0eda3f3c03f8c170d5e1a9428040f580ba056c53b8a8d0efa21043aa82c515050176543809d0ee62a1c04e815b00ba26740ab80f514fd055e0ab8a87013a1e0c5468a7714e6153454386d7013a1d34541830318120c844f688810742092a0abca87151a1b5c04e874d14ee055c53f878315060c0c604832113da22041d0889b0e6e05ac2a484af12d5055e543809d01eb1e0c5fd405d950e2a3436b809d0e9a056c53b8221061e01fc3c1815715061a4c07a805d1102226c1d8816b13da1c1c4b5405da35e10d450788ff0232017207aca830d2602743a68a730a9a057444f8885107e0c848d78435059e020c50788ff22d2481407a8a6e82bb1b5c04e874d012a0ec40ae91b113da25ac31d936a82bb0e8c2ab921282b711dc04a414185ea2a8204ac1a302b605740a088cd00fe02543578c170796068c0b4884082bb13940d341418796068c4208141057e05720a0c15b08e2122c0d1814085eb2a0c1f28adc82bb057404a86ad06c50b5647f83e512190b261bf89be84470f849d441a382b61dec04a415b82b6231c017801b004600b446981a3012a0e443b0854483470e5404a82d50a7a23341f083df10821c4c3848223117e0bd4164833311860a940a690190d1e22c447486c70d8223440d188e0859302541ca87090e261c6c16442d5872a025422088ad0a821abc1d288410e361c2411188bf06920b2603f82d485470d1c4e24223812a0e5438487130e360f841ef82a30d1e0b74164822309560f3636093088447110467282228793296c3ac8ae487870e0c4df4395879a0e541d2c39111a90e564208395012a1ddc4704395879a0e941ca8840874b1b241e14395812a0f240ad83a50a72339446a88c70e9a025418081b3119a22fc8bf88b10d2e220c0a68abf11860ccc141920701ae07440c183830e320e521e6c0950d4a0f3447088d51082056c3b088c6879b0f241e680950d6222fa1e6c0950e2a060c35288e101ae025438887150e9a1ab4348815b235e136417d888303a22afc1358283079a275c1a38a5a879b076445c43cb82b6231a1e1c15b012a0f0c1e643c982b600bc00d8023005a231c45681b911a50e460ad88c7012a1d641b1c3c311d10b56017802d0036008c469809508820f841ef8439182e1a3c474895907223c620adc0950a4e23343578563115a0f2c1b18379118622e40ad844705aa0f4c1d3824111790b561bc837505ba0c3c51c92231709056e2b1802d088202541b1815b05aa0b7c1e9871b07910f2e1f083df07a217441e5868f05aa11ea1e5c2dd05d20f2a2e8c441005a1b94384815b0da516be3528c168acb0dec1e8453981e214e22b1c09506f6265a29cc6af0a71153e3578c168a730f6c1ef853d096914ae18886868a4f149c04a852b0a720b4a2a2c6a511c114e604a86df0d8608841f083df00fe193434788dd0d4a20d2295c8e9012a0f841ed852b0a6f1ab49d3452b8916111c29588d5034e238429385f311b1069e01482bf09de069a295c841012a1d5416288e0888f1df404a4391888e0e42293c48b116a149c04a82d311d21df4439895f108200a447081a70eaa11c446a4527916a02541f083dd11ea1df432d419d875204540ce447b85be0f2a239c5490a9a12bc55a409587c20f74472809d0cc619842ed88dd012a22d42f4883509022362223c5490a9a12bc46844278d3213621c8c55111610256472809d0b320252182c2db2355025621c8479085e0e4404a809d0cc602743a683e107ba23d446e88c711520c3c3c18773047a111c47088e904220c1436586d708f622f21c8c095087211e404e8441005e006c011802d085e238c1c8876f09ba23bc2b782eb04223fbc0d288a911a606c44584391813a198c22383e107ba23d411c81d10722237445f88e103e6179446c4391813a1d3417a866b157e220c2134095887211e404e8663062a13d404a844704723ff40e882eb027a035c29384eb013a1d34017801b004600b446988cd07222384180917e87232204441900b08e60e42293c09d0e9a238426c88bf00ba231a26cc2fb231a46ba257c3df07ba124e08f84cc88f722641d8444787c20f6c34886930d36171c56e4435860a1b2a213c6cb11c10ff6041834d14fe17c457443b18c7a44ea1d2c02f0036008c01688c711a606ec4544395970a22e21c9c06d07be0f7408f84cd0b1e49ba036c06d013a299a02fc09d00be2bf21c8c4eb09be) (ReplayFast.packedGroup 6 0x4182106c01b0cad082e00d913e8413006c89542038036425a0ffc01b220907ce00d908083e3006c7eb41db8036241a0ebc01b0895075600d8fa48063006c01841ab84a609c43039048834f124429741578b6608a40ab41a38dde0cb20b5c03f15ad05a6437924482b7142c2c541578c4a076c1a58298829b181c13892ad15ed05066458c9107ca3232097ce41036606bc0d58bba822b029428d89f282171acc51d40f59586475c4ee90091f7e135421040df8ea61d5c5d640d98c062e4a04ec84d0e46494a04ac30903e6405a047c683155d02261bc82668107006c10c821d006101b600d8a6d26f61d2202ec1a109ad00be2b58a6c805b116420e840d26ae102a014c4232335008e08284eb01f9006e0d3805d00520f841ed83dd0cc6198479385db003601b411083fd0126095453c401b87c20f7402e80290cc2176c04a84770cc61e0c0a6848101ea006c2fa83568037025423b805d00521e0c0a680f50cc612041ed8f27003600b401785e7004626ac198825f1aaa275a017c05d00521ddc22184410f06053403f86c1003600b435589b90de200bc331848107c20f7433085db07b63c9c4d78ad90c36276c1b28d54804701740148777088611043c1814d00fe1b0435589b90de2025423b80f50cc6120433083db0bce2c341b28c2313ad006e02e80290f06198c240809508ee053407a8023005e1b0403f834b00361b344dc402f80ba00a433184810eee0f841ee86610bb62a7c576402d812a11dc02e80290f06053407a866309020f841ee86610bb628742f38a2080471fdc2f38a5a803701740148783029a198404a847701ea198c24087770886110437883db1e4e00bc00d8023005a020c2f38b0d158a296c0dc840504aa0dac4eb40838d3e01740148783029a0f841ee86610bb6025423b80f50cc6120408a83db1e4e2b243fb8ad9049216cc335406d80da020c2fb8bfb15d1020e0f889b280db0174014874d07ba26745418bfb0be629fc53d8c0913a6470c4f68a8d0c7619741d080d9092a2a1c5078deb17d6227a02fc6c70a8d017604e805f00da0f841ee80df0f0204bc04484e900ba19842ed8083134e17bc5644083825e020c1f083dd013a017c03680df011213a433085db00ba0db408581bb011d022604e805f00da037c3c0808f01060222097c08f013a017c03680df0f02020c0978089834e01743bc81bb011104be1f083dd11ea023c04e805f00da037c3c0814d010613a4269805d082a04540978aed14be2b242e48ab4825f017420a808f013a017c03680df0f02020c54f85e7158a296c2e48ab0822b2b942f38af0811f027402f806d01be020c04a83e107ba11d4330805d0bb6023c276890d0bce2442047c12f022a0f841ee809d00be01b433085db012a11d402e80df0f0205340418441087208340a0808f11de1384108856f0406105475f8ebd0c7a07540ab412f812a11d420d805c822b0f841ee809d00be01b433085db012a11d402e80df022a13b447985ef122104561f083dd013a017c03686610bb6025423a805d01060db41f285f51341020e04a84750105043602b88e68107027402f806d07c20f6c04186cd0cc6171a02fc05f0352037a02fc09d00be069c3c18082813b027406fc09508ea020a06cc3e107b61cca04ec2c502d21ddc42080df03461b0404a83e107be01fc23a847710e60afc387805d013a13b426980d901ae043457285f51375043635d8115147a295c5568909134e0a7c1ce807105fe043409787bb120a082410589f518122b2208ac3c90eb2042a04ec09d00b9037e3bb815b034621cc15f80df02b61cb40d38441005e15e4333811525f9037e017801b0402099c06f816b1e0507562398ac882b7198c04a81d508ea056a0eac02f00360f7436081a3034e017403f86350c6221cc16283f91472452406f816b082a3e220d3c4750129068e15286e50d821a944dc419d86f20f420b5c33514620a8c50341698d4a1d9c1b4409d811202743bc4115810605a415f811482d30e0c29e84bc822b020c352807f182e0a1c02f884100ba083404487590aca1de204ec7590419020e1f083db010614dc03f815b0106027404a844107c20f6c017801b07be008c01683dd02d211dc33086630f0e171c1ea8fff0bb6125433892230a0213dc18881190aea0ea494189a505e204141af821f016a0f7c01683dd0f0a067408a8815233d05a60ad866307b6020c04983e107ba056c3a6809d012a110400d83df005a12541ea85c71ffe074433984770f0e140427b8311011e04647fe813d0aea084406b81050656075421389c113ce0904503415d84aa3baa0adc083013a017c3568222810701741f083dd10a6020c1fe834d11ea17c44d9415782ae2b541bb898882af055c4bb854d12e5055e2a885571559050616a8902822b11040ae409d80ba01fc08a8773013a056c4e9816915da17ac57a411580fe017408a877100da153c0b48157028105763598944822b017408a8a6313a617ac52f411580ba05ac02e807f034621043b481b3034e260c1c9811507c20f6c3318fff09ed04560d3805d0366260c0dd8915022a06e44a6809502ba2b7407891a90bea26ca0d3c05d00fe068c42081a707c20f6c0eb86631ffd075e02e81578bee055a0d3c05d00fe068c0d988410ed2274c27b83930bd625fa0aec05d00fe068c42087690366)) (q (ReplayFast.packedGroup 6 0x115c376471d84ba1c723b1c4150f411a162c08762822b1a1408a4781882a1e322cac5950f01049e2278126802f009400b41158cf604520d5c44f03551b5e1ec86d70a061eba3e4c20b0e49121622784848f7f0bac2ee91608f7b165c8f847bb84ea271c85e93748f6706340c38efa8f1f16243c747af8c0609d402b89c723ba1e9c3978823231215ba3d1cde311f237823c8c4610a16075a3c6c5b126191dce2648e3a85130a243b94421833e321a09ac13508411e162838ef48f0312a4949442d8eea3c1a143c7751f21074e21681d30e1a0a1a3becf510eeb08a43ba45559f7a15520fcc26f03f23f2203ecf9922bd01ee01a807d00f51dce3b98d148ef744840eb47798a2e075a3bac1c904a21f723b9d09b1a690536282814c8ee3489429f476584a6181c3b2476d8422135a15fc51102ee0afa3b4d38b1fcd102e0b6840a8ecb14248a643e1808e0f823a5c17b1d111d1630392e48e7b058c0c3883d223d1ce62c391a282230bac08846ef8cea27c2376cfbd04ee454c85644f18dda1bba24ac5bf09e10ca619486ed0929122681d8489083e0e8a223c41f088d13c683183de888f118459a844689b713c426d919a8ddf1bbc0eb47058e0a3d62367c1710afe1b3a39ac517246d1c7611485b324b11b3e0c686cf27251c6e7a091f51e15031e02180c7012d1c661278a2a86ef11f429f411382260dda38ac25517d905ae20a816a8d2316cc3484713830a1f22388c41524c51c2e396927d0e4914e620691db0a71163e222858f13d11c265048fc48e0f3d5c4094705a1a6438c83447018b623fdc85546ff88aa14240b1843d24d116de2db926521f11bee22a86f18b6242ac13781f983f221840038fe8834f05bc0d341218a02048427f46eb882a233a34cc3d70d324e4a372c4550db11b763d280ae8db314147da42cf859e247c957412188fa048236bc699138d15562aa8b6682af097c0ab45559276155487641dd845216cc0ee46d5a3364acc53a46cd8256043a0b4c453001e05a2365c67726f11afe22a8505097e001c004860504aa09bc7d646b7889a2222350c8552169005e01580168d3f16548be469d8fde4a3234dd0ed0d331eb41cf4697877e097c3c8886b0fde26c234ac57713a11a4611487da885b10b486689dc8d0f139427783f0874f0fdc1d38a488cf34e3c3a286e903ad19ae1288f0e8c8709c432146678a0a0f5c0a6c4530299190e30391f50fc6190a24ac495200602940eb465d8e961d1416b867306a5163e2c7873c85f70bec350465b84aa20ca242c25110fd005e00b848486771b0c19d410b8d8e042a1b6c5bb06d911fe25592d082ab09540aa4447888e11fa32bc07f0e15112634e84488163095405846378f1a475a30dc6750d061ca22f9c2dd05da08f22a8c1f70aa217b66ef8dbb0eae07da2f4c3c11a721d5469e4289a4f60a2466a42318cea0d4a099c04305d60b6411891cf02663f8a242c485024117967518ce289b313645c54121824213322f1cc9d19361d3c64c45138a261a5215bc30f056d174601c803d1d05155e23182f3166a155a2e4ca650ea21d6c68745af94aa4ba48148761175d162e58f8b170ebe2c422bcc3f90ff207f22b3cb6f163d158e1d792668aaf41dc87a82f08aa31d548ef454f84c6082a2a3c01724d915165888b1d0eae2c8229ecdbb051635f229cc11d00610ce637f8c2518560ce461340dfa206037c8ad8b7e8a6f2d144058b42880f364c2038d948a5329946678cf88a4f0edc036451984a63c7a26ccb890e9e2e3225ec193243912ce5978dc91c021d4c6e3433b8d5e40aa191c4b31a360c8c6d4833b1b6912ce1dc8da71a35069e2da81a68823106c7ee40ad809e11548b187a30159103e20784d1082112be0b781a6892b1bbc19444818256013c83e444b8896335223dc41f233511ce1db912c889733ec3a98cfc888f216420f8013003a14a2221c91b0171110650481c2887b1f343e587c11f7a25d20c7c061031d073e02081cf07c110e6137818d222d069e7ce8847034d10d612891e6885b011421683a28843087c11b42b784c20ada205c5812471070e1e38583038510161e3834f869e22321fec26107a10f9611782291d0d0f8605280cf00610f7e052851903ad0f76357820b0e510f6e0dd8bc08797121c06a43c993ee06243df43b1807223041f543a58986288a1d1c49f156d0d3683181d6839b07341a643a1a6da3fba1cbc3c71e910e5625990a2872717b43b2422d845a0f1414c439188021e5c5194377802e462a196c61106590db6307929686d3181c92f408381062e52121c24305310d961dc872f0d921e1a159ced307e63b3a0adc81102b6061425b82b321ed0d5e79d83571e510d8e1db921c86bf033c081435787e63a521a8c86313a10d3e8cb87aa869b184c2d543478c26245a1a1c61316950cd61df825313290c862338320865b14540eb432b88d24c92144c2891aed0c9e13091c88643145430a81d6860719dc254919e81230244448430187a20a7c6dd42ff8c1e086217ac50b08d2075a16ac71d26d10246128826f01221e92167c6fd12d90afe06790d304050a8e0958fec8543005c889429f877e3f2a143c3250879006e00d870484d3006c829424b80362d22124c01b0acd090600d86d88427006c1094223803626f2090c01b0241087e00d9390843b006c7e942198036) (ReplayFast.packedGroup 6 0x442338069014e145c15f81971d263ce42c690e7085e3cc420a84010cc2204c7a390450b063c3497b8300832f029c03480110b1a065c9b083d5054a459c135866107a21292152c17504ca2e1460a8d5b036e2d5c4648bd0832f00442338517014e01a415f858d12b2065c330872d07a20a9474780c3154e3a5a152c07f08ce145c2c68959019e41c409b8438832f011c28b80cf111e05d47ac92f721520a9418e8185032e20fa21cc18b03e50aae28b858d20e2119c21184c7032e3fe42b792b70bae288a008c65f00220aac8588f3e85f30f5c7d442ab8d520042151d0b11e7105568588f308023197c00841418e5a0f4414f8f1f01571bdc8f74011828200447498e910d7e3a3a008c0110f6602ac79c8efd1e7e14140b28455087a070c065c6611e8d02ae00887b300d202ac77d8f370a0e0f5c06584511e5e3dfc11085b102a902ae35f80aa81ff3bc44198f108157115400887b307ae043477c4011885e117403482a31e723cfc2bf80111e3605c43bf80ab1e61004622a85050afe39247228e471c96033c09f813700820f5c06b906902ea49f478680fd20ca03fc01f82ab091612845c2868f04de072417c91151f5a004479842a380d20a8c21c8f370d2e3c6221cc6bf00d20a8c78b83bf04be115421c42a3819e04dc020906902ea03fc24582a30d7e16dc78542a38b6e3c22086c5090197181412a826f1fe23eb43d288a480231e9402b810d130a1f5400884bb097214b40ef80cb0b390a862c083c7191d05060538069057e067c2c9845d0cc205040618e911d2e11e40c6858110150506053819f0b2612ac2178041026e46841fc918102060f4415091f90f660a7c0a041f1845e47fc3e7415b82ca070a034c65f05463c9c0f8815b05462274117804f00de029c034873d1ed50e4620c839082b707c401a889d0546013c037812b045e01cc3ce898f02b604c479192c71169056e053842111123c84209815a8c3b04ac01a804f10c21e5c30e93010bea01ca44ec2a31e4a07c4446c455009e2232151c1f111620a8c44e841b045e00e402780770f2e3ef42c6845d00de029c0348f712176100428b8f5e913b0a8c45881f108364c0486a87971e724b742108f30854722c40f882a31eee1aa601c841b21c90a8e45881f100720a8c79f45738846131c44e40698846126c034801d1ff2175c2338b35098e1634190807f0c9a191c2b98ab3067e22bc347813d09f21aa427f48bf8c0a187245ec4171e5922c685881f08547106c15147118e563a320f8c7111e4e07c438888b091733c8c1a288b58cc23caa458c0a70cc23cac7909367078e11441a7471183e21c42456cddb1d5e3782454c6d10a01228679680570b6210541f588131f7a207c9a8907521ee461c77c8f37030a12dc28b92ee903305bc2488f9d095e20642828fe121c23d0a44fc3451e851c463888eeb0dd63b92388c711007a3cc4330826f11223d1c3d287ab0f4e0f1c40287ed1046105414b903922b11c46388866104de095479a8965249a42aa1a1c32502f20d0a44cc3bf20590e962c3850b08ce15c41d2897c8e73029c389c0c323891bee0c69254894b0a7c69b4463892216da210c4230e7107c621086fb03e23ae433083451d7507c623184230cc212947548ec50b06226476184c70b1a3fe4323864d03e215cc3898eb0894b198428f84a504aa181458a489d9ff22dc48ce46fb88423a2c21084231d1e3a4c37d8e910e73126c2858739003a076a210c421113a439c79286bf1e4d22762128463113a439c77588991e7d2276873860504aa1b942d88fc11dd110868738421113a3c94330818d1ef23caa210d0e723ae029c79c8f3f0b2619840c686470c9e3d1c13782470b02108244ed0e7113a1bec79b489da3ae198432382470df63d0c3d98f78913325e47f341a3a53a068c0eb488d845e223244bc67725c1225623b8cf88d2b1a54424488d84aa47b212bc239167901e62d9822b04ae01e230ec6f70c39222606191c0864b029428881d6857f0c9415f488581862c22434c8551dd90e560978bb310d22f8a04ec511014a075c1ca809c91070a3459e488188ee323c1468c7690ff11dc61c8c21051a2ffa434c1250376202242ac1611dfd204615f881090a71c544ec481187a22e64408484d83021b4c588484788ee30e215fc45d057d1dfe0c689790f96474a37ec3bf0dfa05c46068c1b0efe304a422ce851d2e21060c38832907f29747db8e8c907b3a2c90f8f24906b0d14780483382ca4c7c42281c2901711d42388b26864b1174288933102ee0c94405483184ce1c545a64809977e323c0da8be88e7b095445044a5894a3a92202ceef068a3b9a123c0a5048d056e611845100ae056c2028f2a894b0d14755434f84aa0d3a1a0c64723ad0c962c48958840745ec7428e890e7a3a320d2c17b01a21c3c3c7417788ba02942888177019e25a484c90d30406069419290e305de1294404810124a6165c1a0480b8b121174052880a8e7b114439e4815806e00d476f480b8642202628880a5094a4d6a3fdc459084a018480e47f788ee3622350c457031a1a849c9455590561552043c281170a021a3bcc45b0ef11fd697a839527191fce583847717b11f8e2f58b428fb73e9c54747cda1963cc23d0d07b1e991e3688d87a5223d188e2d980370456188a2aac4570aa91c160ba87048ddb))) (q (q (ReplayFast.packedGroup 6 0x30c77687a9050209bc4c78b2323a6067c78e817508cd009e0ef892f1e52029c22d858d044a030c74a902f045e00e479980270722061c28b8efe844b16340ef892f1e5210bc87386631e663d2420a83c70b0636ec1d3826f1af9077e78781df044a3d041418e9521ce27747998b751e510a0e053806f11ae104c21c42259e1e094413780a7050215fc88a87ab0fda08940618e9516c6089c2cc83970521089613791151e1e09443d287d50392077c4ee8fd11e51077e78784351e5200fc1eb85ad1ca23934053828104de09440e4862307da3e74247848d0c6e3d0422a85050afe063488a8fad0f4a1ea430586090faa263c43c910d03be474c3f88225050518de2c686630c6634542c18f488c47072412890dc886b16b478780491dda00ec1148251221a1f5c3f484348c1b45ec22b8e911e5e209c41d400d8c1a002400690208c1b061c88d86dc8b6f09bc12983bf1d69167613b8fda88c3118459a92da8a47148c41045739de2409476f452d809e09d48ee44bf88463fe225dc50b0cad12e6211849b00d6116c59a84c70b1a4be42b783b70e8e4b6c83f892a894b131c01644a1885210e21a6c42300390aa686d843a81a742f43a24025855200940699051069910f622d858d065a10f223cc9c70f5621d409343498b260d22233c0cf008e0af4834922900461c1427380c316e111067de8f4a887b2dcc347443b8a0a42ca101c4570c0e080c3e243498e4611fa00ec49b003a0d2221cc0c322b910361db84230936004c7fc84c708b22cd4340840125b646dc4a9913c880b31d467081b319a51006867840c877b0ef45ef85f517990ef62f885f7179501f626584c5098e198c2cc807c874703d4061434588520d121b5c593132100562148014838f164c0e384a7085210ec1f886310a7d0d3e2cb81c7094e10a4573843b07e214fc3bb86cb233d0d2e16a906286933fe424d935f0f210d1602583a30fb5005628584a715ce0fc455b8ae3002a1ab41de8222867b007c24e86c7234e005c48b83250b4a0bda199c0a705010c861a4834b180d0c061b5923102fd0be618e933a857f141c19e4003845e0afc00187dc857f09c411782930fba1fa400388de854b236c3da90d685471bdc311408b8c0a449a005c08b0016029c9c080c301160a8c00580492012127c03f858d095a07cc4ee85ad21ce197c33082bf1dee0a9479842bf88a2015c0fc8efd26663baa0e1c25d03850a8e005808b2702029c15180c283e7119c28b895903e50a8e005808b0cbe198487383f31e5a3ce479e845100ae0f1c1a741f184be0a620e3c42903e1022e005845d014e071c0458049085207c406241c3a4ba4382045c00b009219840e3808b0a3e029c0cf87b302fe0a8c0e18efb1dd23d0c22090248547029c44241c3801610a4330845d2012122c0e1408b838e002c330845d0852029c0458f3703e30fcc2c980c308f1022e0248429014e07c4061808b057d07c61f98ef91e7a1bec4e187ca838f002c02482ab038e07c479b816f1dd107c60e3800b0556198402481f102de197c2028eea83e3002c155818d0cc23cf41e3865f205a3ce20e3c00b0cc2012415182f906023ba47a18e91078e00d42c1804f025607c40e343018cbe1afc17dce9309023baa17cc2a30cc2197c17c889f1e7d0be600586612012122c151842908ba070e2bf8505031a430c29780571086212c4bc87d303863cd2151c00b05560a8c79b800b0cc2012415fc18d08aa3b9c79e8e8f0b0204ac3d042ab88ba4b7a151c00b07e63cdc0059009095a127c1f986610852002c32f8e3f1c7a0a8c08a87db0c6d0a8e0c68f3d1e5a495483c90f68467029422e82bf0a2218340eb42038f5a0be209ac0cf014a010409a419794c23c7a081c42f026e01042558593257a229c1fc8017020504d60ba9069026905de0bd847f1a3a1c3a0adc4191e4103fe1518e8e80d312fc748400b8cbe002a013c4510832348a005c00b1e4e009c78983bf00d246fc77a406980163c9c03480a7057e22e2013c00b1e4e009c03480111e4603fc77a818702b503fe7198e3700d20aac44787931e41009e0058069014e3c9c7198f25031a009c789887b1e4605dc77a86610dfe1604795402780163c940c68f2700d2029c013819f1dea03fc791815b906622d207fc5930d3e11fc79587210b020a84593880b0d724af4061402780163c947198f2700d2029c0bb86bf1e45004625582fc8017197c00880a7001601bc06180ff004e029c03780c302b6055420b84510072065c77e81870ca1065e053806f0186056c375815482b71634233857281ff01bc9b083d5047208bc59f40278022119c2c6851712b2002c037803900d2011c11982ab07220552005c01100d2065c0058e931dfa439c2178137030e3cc487b84150f4e1ea43308823131e3d1c8c384b7114e056c79c400b8022065c034820307aa4d84013830121ce119c33082fb00160a9477b400b88a2015c41a8187204203fc005825d20950bee784803f11410a964208f34804f009c2c6846701ae029c28584ab15020bf433081a30642076c393881122ce09ac69586a50d6234dc6908d5b1aca358c19982fa840700440cb806904060c0487382a486033a3c3308844854b19843758f2d068a3cd2101c58d0a1612ac2108a8105fa198413382030033011c09b91a110e60fe400c9148832f) (ReplayFast.packedGroup 6 0x3bb40648869084600742b08f4080ef001413a8663020e16342c98f3d00ee3cda083c1070846116422b804f014e40bc06191d50ba621c2083c04f03a20a0a027c04f020d03ce102833e81b711642118b34809f013c0028f3915ce3c9c0058f4508ae09d40c38f3f01b63cc40798e9323ae174c8fd40db809e001479c8ae701b63c9a0c3c0051e72002c7a2834d26963cc206dc00b26963d12027c005001624bc0278f3b04ee3c8c3318f3d01e63a3c03b8f3721ce4d2c7964077878e1cc488a85810f561fb443a882f052e0e4c491404f80ee11e403b8275009e010c21785930016029c33180db1cae3cd422c801d23ae018456191db1e860a0413184cb05f606340cf895b0a71036e331804f085e01dc2c9800b014e036c1a68281078e08943d590ed1fb2061c0038ef7172248ac78a422584ea115c05387ed10ea4a3414b8369248a3c5439785ef260a014c37a8d7481b7013c03b800b015a3cbc069c0d3272502b63318043085e164c22c91d700c22b0c59a91db0996098c17d82250a7202b47df80da85f701fc2c980a50a220c9432b80310c220cf429f426380c212ac09b900d25f619d470b4225a3b604740be8539165a098c2a140ad88b2164c1a48723260a09844a38538809f01dc027892f014e02b43898e8c83f31a2433a85bb16d102b69a58e8a80ef198c005804f1d2a10bc4978f290b26029c7a480ad03f23d0403b8581031a0f4438192a11ab2178c13086b90d4e13043b841f98016394c72780a708b6142c1a68ae3050209bc799849d082a0d2c4f581d6815b002c7a48e530b261c8c13183d100ee116c25d4077878e029c7a08581031a0a840fc826f1aed013e497800b044a3ca420d8039009e002c11780770f2e3ef41378891015a3ccc1a68f40844b01bc497860705f603cc792866304490bee497800b069a03cc19b8f20820f001417d8f09002a3c1419981071d0d0cce0058f0f21ce11e4783410780163c3c0028f09014e01bc20d8713020e3c1a17dcf0d1e1606340058f0f000a3c249c987a50f521f044c782fb1dbe27dc778922b1e06102c3318f1085f7002c78793930f5221440028f0926ba198c778866f1e210a4620a85d503550a1639885811b95038e09580e283f30ecc8798284832f186428f872d07a20a7c5538196837f145437381d681eb105429190ee80af1cc42be8b47001b11dc67e400581ea06fc02b8005001a002c0fc8f3321ce1b947a041f9800a115c07a86f1037d03d602b8005001a002c4ee80f50b5a3ccc22b81f8837f015c006800b1e423ca48738ac31e4a12dc2bf86a080af00143dd805680d3160c37b88ac80af002c02b8f290dd6001202bc00d13ba16b422881f9000b0034002800b1e8a115c02b8f3f21ce0d847984057800a00342bf800b1e8a4e4c35087a7096e208c5618f3100ae43bc793804920123bac2459396801b06fc006800b052201a474a8e8b1d22115c36c4069809e0a440df806921620a440df800d10790a46148842308b2002c28f80a70b1a131c7fc80c308021a045b88683129e15bc25c840c852306fc006800504060a440aa8f20852300340df820300160a448588b6a85230a4406c8f288523114481984028407002c74a8e8d1d16115c301878104ea3eaa0dfc00d000a3a4c0df8f2683a74b1c7a341bf800a06fc798842308b20f5c027800b1e8a115c723841b21aa3bac0e98f3f098e1004341860709721e3428b8efc83a7001400582031e8906fe20b80050016041c7a2400d800a002c024800d1e8a3a4c77581bf094a1f320dfc005001a012417d8f3e801b00340058e95037e002c0248eed09023d020dfc0a70941003605384a10019037642188611ece26044b8400d8c06115c024800b014e00347488ee921963cbc0138f4308821872013c3a327110036024800b0a0a00347419023100212dc0168ee4801b1bb442187cb031a15fc3018457085201240b78481272a40d40df8e970916049406e8599156e140427c804b059612dc50b9108800b002c01381d3001a09d41c8851f014e0a4474884791e5e116433180f523aa01845618f431e4a13142c183c7000a3bec05287fb0cf23ba42488333072e307408d84cf080d0e5e3fb8b6121a22de21c8c42f08461832148c1d3001a009c3e287a50fbe03cc792892f0e350036013800d082610a42178423020e3a340798f20801b029c21c90e7004e0034141c47908590036013860704ee029c21c90e70cc6115c4978291001a0a0a1b0c5d50b390a46795934b1e690a0e0138277014e0a0421c90e70cc616341418361014a0a442c183c71aed0d862ea8ef685231c0c1e8845b065a16343bc851706c2189c26182b7120223142ba4283804e09dc05382810872439c2c684570b3a3bdc2c180a50ef2363c30785da844b3cac74587310a59077e11c83e519fa197447c92a119f233ec3ae8cd483a715fc013822503be141422b93930d9e06343d287a90f821f7c428855d0e5e0a0c8fa8049031a38b47818edf1c5615cc24081d31d0d0a0e8fa8f04844b077c22b892f272606343d488510876198c79541df87ae141422b90592725009e05381df125e3ca40138f4108aa14142bf818d044a3a54217828104de44543d287a9130a263c428924b23a6156c7768f1d096e4bdc561819f1e6610546424225804e3d040c6857f03be029c0378481152e)) (q (ReplayFast.packedGroup 6 0x1e643e089f7021a057c0b780170a220daa0e1c1c301ce00ec07e84850161070e0c780d30092044c002816f08523ab42d69009091602c433080d90386197c06341cfa1f618cc313898b20b5063e058803b16ea03f201dc0b10076038c0c780d3083608ac11c80c308462ce20c7c18f00761c4a0c7c0b10076038c00b818f018e073c33082a301b1073e0248113094a02dc28281cf10ce3f8401380d902de294a0e7c0e70b663d9c01380d8831f107401d8459014e111c33180b701b214142be865f01ce00b42298731096e13142ac884f0f82077c0248113014e035426783f113ee1254086403b8162063c089803b0eea039a01dc0b10076197c34880c6834f14142bf81a6831f0184212845923aa073c086842508b247548738f7f016e067c10a8189031e005c2c9904d2579063e0c7842508b247547bf821521ce02dc02480d3016215fc83582370b6a081406c84770541081602485990cc6325c95b8e70840708bc51f92b910da013494a80fc83f7198406c41f987a20f7419141c98c0e26b20e0c6b3094506360fc87f501a2170410c416b830a0e920aac0a305e905464fb81890b020702099c57f13ee06243844005800a0aca089c0051d8d04360028ec881ff001476640fd800a3b42073c0051db1038e0028e8081b3001476d40d5800a388a069c0051d9d031e0028ed6816f001476a40b1800a3b2a053c0051c41025e39884530b024c2a048c01f002603f2043c5d302d101de0ca89ca803b00d4071400b9d1e0074005801700ee010c31d805b01822b6c3ca4077800a1df402d86190c76117c0608145269209fc176821b262e475c1ea8287218e17544788ba6803b3a3c0058f39002e016c31d845f0182051456d934921be09fc10d91d7003a01dc5ac85d5050d01de319863b028a016c060845f269209fc10d91d715b60a1c2ea8b41174e17d42178b86803b051410d821705c20bb402d80c108be4d2450880a30086031c1b68031003a098403b862b03ad01de0638151090e044c06a85132531007602182e105da07ec16086270d6a039c0eb90510795002e0058e8f051e005c31d8e3d1c7e03040a2894b0086200c2128f2d2586175456d8b40802f0014769400b800a3a3c76983590c762b6c02d824f08be03049a48e3f028a284471e800b166e198c4a58043026614ac04b400b80b618ec060814504523c24021809723c63cb496185d516fa0c4433180b6800b01dc00b801d0016001479b8f3b0122439c043409180ee001400b8f37003a002c79d8e8f01b2174c25f80878f763cb203bc01d0016024403b80a7016245ec0438a3f1d2902c60538738810f029c04380a7003a02c42c3845b012201dc36b84170405029e05890e7003a024403b800b014e1bac79940a7812201dc053801c816300740488077002e002c7a080a788ae1bc2048c017003a002c1f980151e823a4457389fb1e1501de00b801d0016029c7948f2500ee030c87387bb1e4101de00b8f2508b6142c2c3801d00163ca48e091c508261ebc7904017802e223400e401780ee012403b801d0016034c9ae80171d163a540b58e84802f01dc069935d08aa00740058005031a005c1ab8eff07ae043200bc0d300ee04dc21788a7031a152400e827521da1eac43a90b70ba6475c00b9073012102be01e87628123007413a845527261eac3f6887514864e142ea8f14810f007430c8e8d02aa3c844fd81c880ef02c4069801d001601dc799826f222a095430280910f4a3c3c4318ae71fca3ca203bc01d00ee02c40698593015e14440528277014e002c14084550a9218640c691150f5621d49c2893b01fe1a6410280c31646021c59592eb15ce2c0c0958e8a840b002c1f98b9681ff152400e800b0c32154c2a58d8b190e2d8c08f846f0ef61332057c277014e002c1408549033e063464380a70a92067c0c6895d08aa007405787ab0f5a21d41cf854b127502c60698455003a029c8e280c323ae174c0588603031a09dc86040b1814e034c8e280c3158613148eb807f0846116459a8593003a002c0c680b1048e169486c817911323c72058c077003a002c77f88550161034e00282051e5a00740058f3b04ea115430c80a701a64e4c79e87ab004e21d479193850ba6475c07f4205803a002c00287bb1e75041e301810683932b9c78341878ebe378a083c5d50f0218fa03bc01d00163bb40e48077030e3b8a03bc01d00163bb40e48077077e0f1c34c81071dc107260028ee680ef00147738077003a002c776818795ce0fcc76f89fb1d0505ae284869880ef3b8c1eb818d003a002c77680051dce1a6c03b80d30a12097c7778edd0f7a3b82083ceef0a121ef476e4077803a0a542aa87e4809f111430786110c524b5a00ec01d00163d140028f39009e01dc798816b1e4e01241f98eeb1d2600ec9654077809e0074114800b1e8a09d422b80051e72164c0e8845908460d343328f3f00ee0fcc8ea93650ba644540c687ab22321fb443a878b22e20a5c32285fb16660d9203bc01d000a1ce479c403f85de0b7409e8b72803b01dc01f800b009e00140538f3b1e3a164c0e3825b077e3ca408384230cc600741e88f491e8216042da8d350c66370a083c00b007e3c742db8f32807f002c0278005014e01dc79d81c7069248ac7948eed1dfe00fc0838f330392407a083c00b000a3cec9158eff0692) (q (ReplayFast.packedGroup 6 0x3a5c74a8e1300d203cc9158e91012e3a1210cce870cbe1dd474a421788a610ea052c0a50ef107ee002816f03f63a0a102c20b1fbd080e051845f03ad07ee0af816512c63a120e7c0f30e2e064e2c992d6831f0ca40c983ad0179034e05187790caa0caa03bc0050cd2073c4978f21039e00143348203047e0db42c6818f11c617cc18281fb0146034c03f846908363ccc3db8ee500ee41c477b91cd0d1e12c4071824514d23c52101c1fb000a19a42c681cf125e3c8420d80a301a601fc23487b71c763ccc772807720e23bdc8e68327048a3c520e7c0050cd23c1c00286690b1a07ec117818f0472028c06984690a3e073c128890b0eea3e7a0e7c58d00fe10a40248663007e09440e783f11f8612b481e903b0ef2052c062817f0bc2301416c835283f700142c6818f0cd23a320efc50b08b62564850847d21b103ce16a807f08b6142c0eb80f305fd071e36d837683871db417841ab9e623a4c78684311e89067e3528724831f117c06089b482d314942a682d110ae16120a6c5b30b6a3e8a030c0610ebe1d6468841359d0a05847414113899216e474e87bf0bba1a0453a82e507be0682086c45f0146195c29f40ff99fe17dc62586310a51039e39880e681fb05e419440c38e8e066c06140e7974a11c45c640e38056072c4cf82f081bb106c50f40d9883e16e424490cc81ab0ed403640d388d20cb2063d211065e0ebc05f40c3876a02f205bc5290d72112a040c3a100c60684040406b80163b02034c0a30009005e20b801680c3337c3a88cdc807b0f1c2c1822f19a900ee20d8002803b43fc00e402d8256009e57d8e9a802f01541d8400580c2039c01e80c7004e005c071842f000a03f401d841501a62a3c2d68127247e3f22013c00501fa0184073803d0cb6031a00bc00501fa0184061400580c200ec034800501a6012c20e90b9005a1294267802701a9001600b8005016d005e211806101ce00f40638603007612fc873849b0ba6038c035886d15de41041108718800b0f5c03080e7000a005c01e80c701b2038c74d88ab102503660348005002e2b7c089857f00c2039c22983d7007a031c3018ac30ff612dc942810c81ab02dc03080e7007a031c002801701b21bdc398857d0f4501a6030806901c6037401680d481bb104c03080e7007a031c0028017096e131c05b850508a603fc09a814d01b21cc491780dc829b03fc0308026826b001400b84c70afe02da07fc06901c6035620d80d2814f20a445140698826116401e80c700c2039c002801723aa439c2e980b70a0a05a2030c0610b3201842bd845d000a005c01e80c7007601a406983d70b1a02dc28285b11032044c0238477014e038c6f386b701f9029e053806901a6117401e818e814f01a406983d700c2001400b803d018e16342178423016e038c07e85051d361134383406981b200ec02580610af6001400b803d018e16342148049016e2a3c55b81130a0a16b4245816f0a5e21242bb88be80c3117401e80c7000a005c01d80a701aa0184069866101b21bdc2c18345009218542a78113159e05bc0eb8c5f0a3605fa030c14d01c610bc01e80c70b62053407183e3000a005c034841501fa018487380b70a0a15fc25782cf022603fc09b900d026a04340cf82550312325c0498c7c829b053407e8039007a45e4063414d88360f8c01e80c70b62108c034c03d018e001400b81fb0e9a01a2081c255101d02c635787c8807b00f432f80e6815b1a248dd403d807624bc069863b000a005c053803d01c6106c05680fd0846198c06c822f050209c465e88e30cce02dc2c684c7164a1182056c03d066e038a01ec03b125e034c021842f007a03f42ea841501fa18ec01d827103560a0407f8d8104c24c9a01ec03b000a005c49780d307ae439c33180b7029a0362002c03b000a039c57380d3007a02c421786630502036413883c7015a0fec2ea84151b0235d445d85e0816300f408180e2815b03f41a680ac807b00ec00280e715ce034c1eb8593018e180c05880fd089e175420a9047218e041c071824f0e5e010c21793271bba00f440f87b907fe140c2a584b717de02da01ec03b000a039c57380d3018e02c407e904701c610542d885931026216c1f583e70bf200f424586c92342044a058c0c700762b9c06985b1016221847e440b1800a039c05880e3084611648ea85d3069a02dc229882b2489040e01d800501ce2b9c069841b0cc6036408180fd08b20d3421180b70e620a0413889eb0cf2361a081c00501870cdc0734005800a038c32f80c7018603f402a803b15ce28fc06940198cee4a02002c0c301fa147c01d80050b26198432f80c70206142c395803d022612ac95f8a8104ce0062081c0c301fa147c00284150cbe031c330810324c6044a061c45d0186044c21080b70cc2036405880e3078e16041a08325021a05841e4418f8406031a061c421007602dc05880e304661984086819f01b206242c992bf07a20a82058c06f0e2500ee05881c301c6089c01d80fd00aa063c0698049022610a409580c303c245743ce80b7131e077c0e380170afe4b1c06c859904ad071e0c780d30092044c21481c30186457405b80e3025602c4113803b01fa01540f087990f8227dc08681c7069e0aac33241df831e034c02481130852070c061915d016e038c09580b1044e00ec07e805503c2) (ReplayFast.packedGroup 6 0x53600282db05ce064426b414987aa338a0a2c013003e05d48a54141800a018c0c880b8826b001428d818c825f114c15489a2823f3d0c7888f3d1e56069c777410985b2240207ac005018a05fc1ea80f5163203040008239045e300207ac0f5018a05fc3308109000a19a408f8001028a10bc9618b130bce2c6a08fc06f045e08e45854109800a0304084800081fb099407e410984ca08e411780fd970a2fc207ac0f5029a3e5207ac5b10b663e3a079c1d31e71014e03480050a2e0dcc0ca84690b12014c104911d10ba083430991c701fa077a04bcf351e2210c47a4408b800a01a40aa860f08d20cb4285858912b201fc0e7406b800a39f400040598cd20012019c395025e20240db81b9177900563238664801f0d443f34001800a0004748808b1d2e01ac0078e8f00663a0c3de8e8513ee1f1c2bb80f31d2609548558e8b0cc20162007c08b1d2e00cc74180f31d2609540008e91002a14143308e9508a609c400787690fce3a2c1498429156e012c1f2408b80663a0c0798e930c0a09540008e9101163a3c37b8ffb10ce3f840b789a2811700cc00a808b02be286c09a408b80d600cc74180011d22022c74289f703123eec3e592548117005428881791ec901ae0198e8301e63a4c12a80011d22099c744806b1d2e1be41e0808b07a216040b688531a7614ec69a408b9d1203cc7498e970df209540008e911d1e1cb428281730afa278c219808a80d7025c0358e8501e600cc7418e930c0a095422f80150b2e0c9456986e125be3a2c2e892910e56104c3308e8d0c2e4d1a04bce8901e6099c0198e9304aa00047488e8f030615fc37e406b9d1200cc74180011d221424064831f02ce05243e387e106aa0932019c0f31d26181412a80011d22012474580331d1e01ac0338e8d135a3ec2019c0f31d26012474583d70c0a09540008e91002a4d742c98e8500663a5422982710eca1d2c8944033a6ba3a142c980f31d26012474580330c0a00047488e13215621847dd92351d1a108c01484c5231e05dc94d8e8880d703cc74980491d160f5c302825500023a4422f80150a3e42ac2d88861115626b474a8e8d08460bdc8c786611d2e27f42be9147225e02fc0c2883302e205049278e8524520f92019c0f31d2600cc02386911d0d016674280011d2200540798e950c06114c03587c70f861f042bb87ed0fb221d44278059232242e420e81590b5a012c8cd85d31f32189425b86410c7e1bcc928809704da1cbc2bd8e9714ea1e1c08f93ac80b33a540008e911c1a38441f1851f002a3a3402c809708522b9c1f88e8707ca08e40ab93390b5a470c14985d5045a0eec312827319de11243c4406b9d0a00044fb8e90802b01ac00a800101e601a40028e931c26383c7488e9508be180c22984a70b2612ac254849d1d163a0c1eb80f51d1a06b42e984371d0a0c942d2824b248a05e443b869d1d1103d603584ab094e3a2c2e880151d2a03cc3b18e9280d703d4745806b00923a0a035c0151d2a122c03580f31d260004748857f0a0a001407a8e8b02de14bc424884310ea20a4214810303923a32081c453035a1b542e9826d270903d600a8e9501e63a4c0008e9108a6005436c806a815f0b6c9608b24802b122c00080f31d263a4400a8e8f0cc23a5c0578970802b00542538e8a815f1bdc34a4015802a3a3c0798e93091616c405786611d2d02be0008e9101e6040c749401581e63a4c24584ab0ba21c02000c0051c26383c0008e8f02aa005400d8613122e00047478223044a00047478ae30de642840af801504aa00140aa86010c42219c435880d0fde02bc74483bf066a290c1ad92d31d0902be0008e8f000a089417e85d10cd21c4200ace9504e2089412a80f5000a000474781550c02383c7098015259e011c74282451d1205ec0d282bd0f1e16842d482010de608840848620802b000474780151d0600141128e951d1619a40578e8c820f19cc98140f580023a3c11182251d0e491c74a4001800a19a474681971d2a113c08383d90b1a08942ea80011d1610a41f88ab70b5a470c02582331d0e0f9411c825d19de14847f54001889e1d8c00080f4832f001411281fb0b1a198474b83c70dee160c0cb801b08ea19a4746851f1c1e384c38e8e87068a3a2c2d884151bb6244c6f04197848e065a083c48b03f608940838e970dee1a54870424d8cc23a52083c0050cd23a341ec82250cc23a54301844f0baa041c742850704e21ff2083c0050cd23a343308e95089e163411283cf0e5e1cec12681071d15093600286691d1a113c7078e130852127c3ed86431d0d091e58b8b7b06f62e8a119c3e5047233da0ccc1990cb1088e00a8e8a814711d4051918f268e466c8a3864714ea15a4111422b97aa2eec3f98bdd07a20dec3a78bda844b03cc749421b88b6066c39f922c843313c4197418d8c22080a093c5810e6211d423b8de281e7086432f818d043609c430380f300d624bc03b8e8b07b2113c2ea8127082a0a4424c87fd10de3a2400385030a0e1f7c402824d1d0a410c18e93211d05086e32f8e94831b197c74a818d125e3a2a0c6c0f30cbe01ac3318e910cce3a5a079c66301e60f1c74b40f38cc608640c6800508be3a5c32f8e951c2601a407985931d2219e42c087311b960ff46b0418d800a117c3318e0f1c2601a432f8219049e094c744818d1d06))))) (q (q (q (ReplayFast.packedGroup 6 0x106402a822f027e07ac8378eef249e3b9a09fcf391dd63d1c0b7812b054a1f3c96340f3809610a455b848b15ce01240228001045e00f42e185ad02ba04ac12a8f3902de0454798841903660a947a287cf0cc203ca086c27904b6132c7cc93770a024244123403f885200f42df85b9008a06e42c9803f0a1e07040864133830a091a08ac03d085209e42cf807f01b606e416884c5040a011402585c5068a42e417084d302ae13549bb8247022a2ed45e78bc517922f345e1818302fe0e643ad8693066204fc45941159f7e238c08a8170806f04ac01b924081033bbc0998f0080d301a4293400581020012170c06909e1063e0c7800481a7034c00240c381860012081c1030009028e05180048387070c00242d5874200120d6c1ad0009080e10180048333066400240c7818e001210dc21b000905560aa8004840b01a41024113822600120e0c06903810436086800485a311ec00241bf80d206fa167c3010009068e03481a2841301a410442cd8ee60012163c32b00090b060348678856712f4002412180d20482155c56300090aa6933800485470d8c00242a1a4ae001214bc443000901b6034806c805300a40024295879e001200dc01b000909a60348268810701a4041424980d20922148ca4b00090a3e26b8004848301a4120428786ce0012109c06904250a0e034833e811b0234002421f80d2087a140d183000909ee90e8004822f045c0024279a68e001213bd34900090876034821c84eb4404002426fa3a20012131d2f10009097e84f800484b7466c0024257a14a0012129c8930009093656580048497471c002412382460012123ca75000909168b68004841b01a4106423380d2166a116cf73000908ae8a88004844f44bc0024225a31e0012105c069041507fe03481fe817702ec002422390fa001210cc8370009076e03481da84033fbc00241f583ea001205fc0bf00090196032800480c7018c00241fb88d600120ebc06903ad07e613d800483e709e400241d580d20752060c0c10009016e02d8004806301a401840bd817a001205cc0b90009077e4ab8004832b0654002419b83360012059c0b3000902d605a8004839f11a400241c988ca00120dcc45f0009019e0338004806f00dc3f387e90faa27520dbcb0516ee01c459b41b3904a20ea022c42b0089069e127838f22e502c603480b0832f074c05283b9039d06461e8829f109906365b2800481ff03fc002417d8b660974658411b99e634142a68cf482130014100908303960e8207fcc4d14560e8207ec00500ca08444ab40d580d2001429380d5017902966578cb70eb632d201ec069000a277422f807f0852012454783f507e2004c256849f094e00f433080a50f9203fc2c681f324ae05fc062826500d208e40008b85043203f40dc81a71d66441c0fc40ff800a10a401e83f500262a3c4ee823901fe1a1c23b89570c9e338a07fc069000a10a454789dd007a01241f883f5002612b424f84a70cc202945c282650472117c3e48fc300fe000401f89e9040603fc0bf80c50a3a304c0dc8c1b17e21ba42768b9b039103fe002806913d208e425e9051231e16ac75180bf032e053c0d382cd087e07e47598bf0814b197c01ec069000a10a41fa801307e2012403f89dd08be06440db866308ee00fc81e8203007a4aac33c403d800a01fc21483f1036e2774024819108ee00fc81e820308be198c24f84ad07ea004c7e1803d014a216428a868f074e052c05f81090bc102960db84290cc601fc1f889dd0092064423b803f207a00f407f84ad0d722a3c11c84a7014a3bbc0c68c04814b08e41f2811b0b020294670411b9e821dd478540ff87a247dc1bd8638807b001403f842907e206dc4ee8049032211dc01f903d04062a3c11c845f0cc6129c25683f500263f0c000803d02fe053c82880bf02963a8c8cd811b09aa03fc1178405077a054e0958eee81ff08e41638000814b03fc67c403d800a01a403f842907e206dc4ee8049032211dc01f903d0406117c33184a7093e12b41fa80131f862a3c0a9803d02fa249c26984ed0596046c1a982db05b20b5c2f0814b2076414421e84f10416068419c8389180500f611c8001018a029401e858104720f941e38cd4807b00f479b415388520fc40db80490cc6129c0a9818d1ddd054e00281b708522a3c4ee800108be198c117807f07e201240c88477007e40f4101823907ea004c0be81b3016a054c1658c0483672ffc0d98be082a701a40028bf5017e2fcc1458bf10c6a0c8478f838909e2054c06341d38966074c3ad87550ec237420e9c1d30eb21d7c70541d39b9a1d446e741b788522a3c5c282650cca074c0c8847708522a3c4ee8239195e0fc40db878309da0f6c65341b788522a3c4ee8239036d053686f814c83a727741178000839f073c5cd8d4700e22f4a0e7cd4100e208aa0e4c2271e2106e65f88c0f00e22eda0dbccb5195217c465841a7871643241c6419780d213c40a992ed0d1d0646002842907e2292c0ab84e507ea004c4ab8a8f13ba08e42f2418d82de3cf20bec42907e22a3c4ee8001186a05f461e84ed177201c411c8bf882fb10a461a85f118750116002804500b60304804915109ce02620bbc70f02f905ce002801b207505c6002806710b2107c0ac855680bb0174002416789b600120acc2db211d055e00284e32515) (ReplayFast.packedGroup 6 0xd4c27d825d00c628ac00c807d0412133212ec07f037209dc90a80b884ab08ac0d5824302ba05ca121c0470576261a0d5c1b9003e01e40ef864b02a9022e143808a8313057418783170b5d05ae8a38665015a22a20b3d10b1e7d057607e817c82af0bbc16e806f16e5050e3f381890285048e0db8b470ea61d5c5a28b430416067a08dc5b1023501ee0038c2300f6095479c8e4b00fe1c545c2824f019608bc20d815700b23cc43db833700aa005c0ae8f451f7216b415e812309164d3489c82a101c5055e12a8007184601ec79c8f3f02d63d1c3338f450afa14145c2807f1c96032c20d822f00720f5c38a824f0f6e0f1c0ae82bd03563cc40d684230bb2174c42f823d0b5a055c0b38aba847b33846dd81c3861e05f20d5c22f089a28cc3cc879f0ffe1fb4121416b84aa2e1403f8e4b019605ac2118f31066e063e3308f4482d716643a682551e7e001c6118b8500fe392c065841b045e01ec79c81d103721c542bf87b719c2057415e8dab084e377c18b817d00ca0bac17281c303560682065c1b900b603040c98173008604f405c40c9847a06b204dc1b900b603040c9817300860b54108809a80f7032c0038c230b26058401c802700f63cfc0648f4515564b2c229879f1e6221d49a281ac8197164c0b08715170a0494095929f02b9032603d8f3f1c9601fc38a859302e23bf40b080c901950586060810782e608aa064c00718461c545c28189078e1b340ae929f024a2aac3e881c480f7392c03f800718461c545c2824f02aa041c117841b031e014c33086131dfa3d1c0d283c702ba04ac0b080c9155601ec3ce848b131e2b8c0de872102d5063e0038c23049e2e1408380391e8a4b2c1a68f30820f055400381b900b603040c9804304ee192c083807d031d08f62e9810c84770b7418a899f0316443a11cc2e1018d087620d8130840308bc06041ed862a05f20f5c30903da08ea0f0c38304cd077610a831702f903be1338f1f06460fe407780f90a01070669e8d390eaa34d20dfc2270c9e06b20d9c14101760bc20d5c3e120d2072c83f41a3832a1cd20ccc2d905ae09fa0c9c1b900b60304100418f942a03fa0c0c22f1d3640fc0f8413d8136125c000406f80de04f20bec06f04790266037823880030264000409b8136000204fc09f000105ce2178000826f04dc000413b82760002020c0410001030606080008087010c000405b80b60002081c423020505c60fd834281c70a9c071415380fe064a0a8c2cf03050536114817c827f05840a840cf83f6222a03cc0cf00f101de03b82c081c30584070411585c60532089c18f0345030e0e780c2821b08bc436401d8c5a0072085c76711d903ce0e7819881b307248ed409980b6026204dc05b013503360e78570816f073c0df40a9839e2562045c30f07a5020691484d520d101f62d085c680f3007c066829680ef06fc06140619a4a485c05e404b843a022a024c17b16961a7c1128664808b0e2c1c482bd04c900fe033803f0b9600c201fc0670392103a01ec1830302011c1af403780c2112a00ec5a10e65001e01e81b900fe10a401b8007003a036c13c805901b21844089401d80fe0124003803f0372198c01e85bf006e012c0228001003a08bc11c808100f23cb42c1807708ee18c416080b680f30114000801d009200dc21480070cc6020403f803f102a012c11782390152106423b8f3b0b063382003c04500020074024803700fa025c09581ab007a205411785ad00f23ccc783825d01e61e640f0800703ba1f5c52c40f3808a000400e8049006e01f404b812b035608bc40a803d00f23c1c12e839b1e6501e609580550152106403c8f0e812f3b7c77290eb1dd902060a9809680fb007401e9005006e10a403f804504f2096c2cf85dd02164df403e8664806f0114000801d045e00f42d681b90cc2020432f80371e223c1c78680f325be3c245c2924e806f197c040866100920114000822f007a16b40868f351dca00dc798410d803a00f432f90050cc201140008049102a10a4117823900ce09e402c85d71f3242bc07982b30e9209945c28cb9196e32d43a786911e8d03ce01e807f003a197c802842904f2175c12d810b00b20124025804508ee043201bc25d006d020632f8661003a01140008049102a08bc7ea87990f3e1f543f680811e222e149204081803a2e14022801d000208bc0248815263600f2025c0450002007411782390096020459d404b808a000400e822f047200f41f78b390456012427381572686012a040c045000200741178239007a122c214804905222adc59c801303be4ddc0d68b4100964d0c27987e280971064772401d81e6012c2148ab7093e2b9c024807f008a0004117803d0b8616f42e285ad027e0b3400e866102e627a41019051018a02041e392410fd6263c08a8ee71e6e1b3477c4115a49e4b1c0958eea81033cf40408f42803b04fc079804b08522adc2458ae700920114000822f007a170c2d68171003a3bac798812b02de04520b8c13f009610a455b8ae700920114000822f007a3b9c79d8f2d025609e412d82711f7e13549bb8bc2803b181430f886510d6236c3da87ef052605c401a812b02de00720b8c2711dd904fe079804b08522adc2458ae700920114000822f007a170c2d68419036604fc3308f451e763bb40b7812b054a21947e4413f8002)) (q (ReplayFast.packedGroup 6 0x6b4286804d00b902163aa87590ea2351469982c51a8d00b6025807b00d6099404c8ca8803301ac025807b0b2607ec008874d048600640c48265250d0076025826700221d341e8807b000e00b400e806b08ea34cc04280e188363c9a042c04b00f6099c008874d07a2007423a8007005a34cc070813f1e2600443a683d10b2634d40fd804b0df234ec10582410e4e2bac352807d0bd213dc0ed82a30109038620d806a805b0f1c008401d8096099c008874d07a201ec2c981fb04862d545af875910610046016801103a200740bc80e301e6001c0dc806b045e38c471a8ee31e4a00d409580511dea1ef41928f13077e07c40b687e90fd6236c4c78a33037a3c840c281ad0caa091a028c12b006a043c4fb87b107760f141df87c311b61ed403980e10d460142079c007005a3caa071c179003a001c0168f2b0d3e4d74003806b045e3c4c7928ef5077e07c40b18142803b001c0168011020e3cac00381550a162a0400e92fd09560bf42c980a901e6012c10d80e304ce01f40ff4107800e00b4795850b0b2602a402c815500fe001c03585950b1e041a008c17700b2012c035802d000e02640b3814d0022049a0bbc04b00d600b40038c2d0132059c0a6822f02ee05e47958f05265e3c943de82b51de905e6003802d00963c9a0a6c3d504d63c6c0a68f8682ef001c0168f2b000e1a7c77141678096001c198825904d604fe035822f0132012c1ea93651961049e79581218cc2041a016c02d0096048406d842300fe164c09380491e364d7402c8f3f1e8e3bf43308a271e89049e0258121035a174c02c802d00d6049c3308f3f1dd63d14229812b155649cc3cf4127809600b47a3412180d600b4025803902423cc4965818e8243012c7a3402d805a01ac064c039045e106c95c85b110be046479a402d80d600b434f80c925723c541df8180819303240354015809600540d6402d80d600b4035811ba572032477241198ba606b2073c0071e4d02d603f850b0b1202a40d2409d811608bc57f404b809601aa027d30702b2000404f80432289012e2c9804f238a012c331841b045e013c32f847504f2027407380b5197a046466983c70516000c7a441198cbe0f4445d8901260a4cac0aa815881cf072403380bf074e101204ec1c90cbe0854995817d02aa0c940cc8159048d012e117804f0392197c00386631e523cac04e8477078e012c79282c10b021cc41428cfd1176070a04ed1c5009f013c32f8039000e3c8419b8f28809f197c3318119009e106c0258f331e6a06e41608f2f0b02049c073404f8cc606e432f807f259628cc7a48e530f3a0f1c4c7804f1dda027477f804b06923d0478e858124ed013e095865f1ca6198c7a481b900fe164c025804f1e820c9409f8efe8233001c79092cb1e51041e79093231e51033e1178536818f08440be407d80ca016c89c8a2b061205f203ac66100fe07ec03a820b00fa1c9c06386c106a605c40ac40c783f601d4105866100fa1c9c11580c100fe031c02f850109ee467c0b881190d120564037817b2479031e11580c100fe12ac29a849d02ae27a4101407d8d4a0c0a03ac22b016607ec33080c700ea19c43398675019e01f42228152819f19d433986710a22054a063c2e1075e031c96a832880eb01d411580b5018207ec330806900fe147c31d810705ba0b640ac80cf064a0d1c569410780f624041a98b0f0836351c6a28d271a663524349839d077e45ba03ac22b016a03040fd866100d2001c13392d502b204440be890106a6074c03a85c7171d01d6344861308da280c249811a80bb194c0368069017e0b9c16b80130042133409084f909520d4a026c511088a006406081b900ba198403a831909c20d4c12d86750d4e01f40838653009a02fa083c4e104b60c641a986a70cea0a6c36080ef03e60fdc0be81aa81df01fc0dc828f08da0b942ef407d816a044403485df08d901d602e86610a22143400c80c100fe06e403a82e705d20b9416b81f902fa01bc02384ab233e019c12382250556012415193ad0a1e099c16181fd0a8e041410281d301dd01d633085110a1a03040dc806d260e3f3c031919f091614d40e9841b0411018e0d68247044a451a02ec4750031014e03f81b905d607cc02e404d80ca018c037817d21060af44f0401983721984115841304860064092811702c2137c275803904aa01f42888297009a01d43ce898f00a501f6003853f04061504325801d19ca077c0f0913880a7059c5448185038a28fc7a340198372198412181bf0456104c03f81070446006424584d1041209542d78703050e0f440e382dd02e2068200cc223037e01f4330807f037200641e684fb02f205540298ae32142130c309817682f30b6c2668677090605e2111c107045606e4330824309d2137400c893305b60b5c12a81790a2206860d08a8902cd05e629f82230a82082c393817902b109562858bee848703543248154841300e41f4881d014228cc79a41c7850e0f4a00cc661017601fc0dc8161079a057400c827703be02e412e83d306ba097c27d829b06a61a9c0d5c11b031708bc01b411b9e8e3d0c117811a803305840ae83cd037e198405d807f000e06e4009802100c6095c17880bd0336006427d83f925e60d4a00cc4cd090600642a08f7d038d01f60df86610176001c0d5824304aa4a7c255818b04ce) (q (ReplayFast.packedGroup 6 0x16342d784e909ea0402022c01d0e9a01142778053006f06e4024402d80961d341fc8037005a01dc022c1b90e9a012406f402d8e9a012c016803786e20f42016c74d07f2012c0dc803706fe00b406f40378372044c03a801103721d340d1813501aa40dc06f401d8022007c02581b90e9a00740618037008a01e4035811709e613b402986a507860b2431a870b020a004c14b40778022483a035c01f0372000400e874d018602d2022c011003e012c3a6858d00a62dc41e182c917de134c2708100806f1d340dc801d0186007c000804b008a163401b8b7100d60134042807709c2066c0664077809a1b0403f8007037241fc05d874704ca023c15e8047021101160dc80d4803b06e43a6801d01aa0074361801f009601fc0dc874d0b1a00dc035804523ee0a1c45d837120fe024427f856d0171011600f874d003a00dc035826f0b1a012c02e81b91f5e011403b856d09fe03c427b4077811a0d7405e406b84ce012a02ec1b900ba01ac03b401d8022007c02581b90e9a00740ce85af0b1a0f0c164863500f202c40828061808e099200ec01f000201fc0dc874d09b2037c14388bb003a022c83f80610a6d00060b9800080a3071c0458311013d007e00f81b90e9a0354028808903721d3406f81c701160c4429b822f00c705cc04f406180e20272028c08903721d3436080c301a20184071805300a213cc277806304ee016c05ac04d0109018e00881b902fe050403f82f101fa021404f406180220344360801f00fe06e43a680c5016a018403181b2816b06e4068874d01861b04044807f00a613cc27780b50196027c07e8236816b00440dc804b016a03140a0815f01a21d3406186c1011201fc07980fd03d609341788389075a02f2079c74d0372030c044805309de13cc04240d180221d340dc80c3003e022405a8007062e0c6418680d102be04c41c488fd00a613bc04f841b045e2ce2068c011061a0b5c16c874d0372030c00f8089009602d4068817f01c6014c27780f30cbe18ac0eb827f029e02f2079c011062e0c6404f874d0372030c117812281c71d340dc801f01a903463a6838911fa0142061c313038d007e0088089009606e43a6858d003e086406280c3162e071c18985668113004402580b50e9a0de41c180890b1a08640628b11162e1d643b08b21163a00dc0854089802206e4105874d009602d41bc805d0c6a067c034838300fe16bc2a2808901960992044c011037203140a08471041618d439286750162067c44b891301a202ec0df85df19c6133404440d18c6a1992044c08909f902d6025874d00ee004405a874d07a206e421f818301aa030e2c6858a816b00443a683d1087e060c0284089822e0c540374085878e06da03bc011137d01d6008874d032101ae008837f070609d403f86c3006e1b7c061872501761d0c35786ad05e2099408083150d1901a600886710cf61c92031c3b703f202f202ed20b08e602f2029c05317062e043a88b7a80a7014c5d8875f1749014e3a98759174501465908b110ea62c7a000c13700820002026c0fd00fe1b0418b815d019608da025c04d16be01445a687530eb21d5c5ae8b5516b621cc2798471009501460268b5f03721d340e3808b06220c4c0258b5b0eaa11c45aa404d83721d34024c04901a9012e5808b31169e01c404f4049837201dc3a182490ca615ac05e4037837200b632f8076803f00440a8401d85ba22da00ac7511b75004602580150022006e3a68664803308bc13e4015803a012c03d8593000e07ec008874d00d6006400a82430312006c016801f04c900b6008801b0e9a01ac96a847f0e8208bc58591f7006d007e0088593009601ec035801503f61d34121801b003a0624116801900fe001c1c180890b5e1b0427484f502e249ac3a091fc80372d545af87550eb21d445ad8b4d058a2d7200ac01d000e11d40248051003e006c00c800700d60124028801d08ea00b494f859300fe2dcc0b88741003e012c03d81fb00221d34026806700520054031822509961314179823304724eb40ac870f0a1e05f40cb86ab070d0146025807b027d01360248475000e012c00c801d00f6164c008806b003e056c042404988ea001c0258019003a164c03f806b04ca074400f801b005a2dcc94f804c805b007400f801b0b2601fc035804b005a036c0148063099601240b8815900dd006e2c9807f02aa142c054801b04aa130c309870f02a500b60e88007003200742c9807f00d600b40ab804d82e208bc77a8ee31c6238d40288f24805b00443a684ab08fe034409c829b233d007e2c981fb00221d3403586490c9a076c0aa81ad0a1a29b402e806905ce0b5c13d806f003e004c255817b244d0066035801d009601ec2c980070022006423a822f083600b4026808500ea038c675809303de078c0298af3062e07da029c59300fe01ac0be82ed042a084c0b881cd00a501d60088593009601ec0268085000e01ac670809303de078c079810702fa031c0328215042607d40e68053058e01d2029c2ed05ca043c05a8052821f0b942c9806b02ae014c08e8254820f2bcc18b85ec81e7164c03f804b00ce036c0148049006205c408e40e380d6106c11780390022012c3aa875905321f9c3f4880511b620b474d8a330bfe046479840859a8202146a4404d8b2607ec008874d0096192432681db02aa) (ReplayFast.packedGroup 6 0x414200ec011000a0064006826108ea11dc00a871f0e9a15e403e865f0026030400381b901b6036413c825b14d2385c10a8483015a00840be811501a60c548af4019802a18a41014013800a030403f81b9002a1d3436188f91d4e004c00f8a2b0a2609a2006c00d0cbe006200dc01106de092c0bf4019802200b411780990e9a001c00a85cf000a11dc132807b195e32c42c18408801b0014060801d003208bc00d80150046012c1e3804905321f9c026800d0fbe1c6a026c00708363ca2025c22f003a006400d866b04a2012a006c0050b020032025c0111e12015c785400d8e620032024ccd306f232a201bc1b9006d0086008817f018a24a200dc01b002a18c400a801d0032012401082d900960c3418980590b1a17840cc8635002208bc14483c70b0632ec66f8cd719923364653863d03b23e4a025c015003a01240108005039e012c033862908ea080c12d8569033202fa025c01d0092008416c85e117ca0012024c007000a1b14338867d0d8211d42e68ce28043008400d40378e9a00da017c011002a1d343774021802a1d3414d8021002a1c3438f800500fe0074017868f0b46169c5f2402f805e0052010c01b002a18a400a871f0e1a01fc3a682830d1e0a6c02c8020806f24041fb80be8043004400a870d000a006400e874d045e11dc48985ab0bc222ec0f34019802200543a688f90dbe3a9c12282e500ce008400c86750e4a1784318814a80331b0c00a874d11f23a9c16f86df0032099438f862f05061a3a00cc74d002a3a9c47c86c305be1b7c169801d00321c7c347802f8c520a0a00cc07b0031007604c802c802b007400a830f0e9a0f4c00f802c804b01ec1494015800a001c0608037078e012400a865f0092001401b83c7005e160c00e8025009603040038477047e371420d8b96809300141e3802f0b0602aa012c005018200dc1e38007002b009400a402f805e00de00280c1037200743a68067009200dc00982a3014601b2009c2c1048a004a024c1dd035900be1e38049002b012c00280c100fe06e400e874d08ee11d400a8dbb1b7e1b0c3ad8dbd062e031c332801f051e00bc0ed404b800a03040dc801d0e9a11dc23a865f002a007c0094049800e00140608011117a3c8a00fc2e505ae05f200ec0050182007c00e8005045e01240258d0d0ec211dc67d404b800a1d743af8894809300740028cdb19ba1d6c23b8cd4806f001423b81d2803f00dc002802d08ee007400f800508ee007411a807b045e029201bc00508ee06e4016874d0cbe00dc00e801e806f0eac009402d81820012012cf27082e3cc2011c4750009007600e802d006e00140dc874d08ee197c329864900f6080c1fc80490166009402580232106099413e404b86320f1c66a8c7303622f1a024c2a3005e02fa01bc02d000a030423b818a805b00743a6831303520c2c48083f7005a0aa418986c10d7219d4077402d803a184c00281a9003a0c4c3a6865f00f603041858901055209ec45d86b907f2177c353908308ee11d4132822f195e00b465b40258402001200ec00508ee0074172874d004a0e9c1d583a9048e0014060874d0d721784353822f08ea00dc0168d031a12179c674403799ee33d42f38ce0805b1d3435c86a70ea20ab468585e71a09009600e8005018211d43a6802505ae008c117802d19d2334c3af8ce0805b0f1c66c85e719ad009616b82e50462177200ec00501821d3418581b9002600740c540238d4e0d4a00ac0231b7e00546e04023804637843ac8df080471d4c0c3401d88ee0012009c06d016e1d1a002c1b9003a01ec32f800500b6064c13b8a150026018c2798160802700140128192800b1d3401b80050372004c04580c3019d004e3a68037000a004c06f805309de13cc04c822f036e2d143a98b46802700b4011801303be0096002801d03721d3403d865f006e06640e380de8047009400e824f037201ec32f80ff01fa008a016c025003a093c3a6804d07f207f2012c01d03721d3403d865f0b8200dc02480250026077c16a819911761d341a9802c80931d3400e807b006e001432f81b901fa1fe416a805b02ba0c3c06f402583720074127807b0cbe1d3401282d513fe0fe40248307038d01263a68037005b001406f40258372007403d85bb0b82019417681cb0062009414082ed00fe06e408885130c4e075a002c01d049e06e4002807b005a02ec07e80490c6203fa024c74d005a0b6414d88bb01fa0bac01b80050086011c03785af08e20212016c0110372007403d820b0e9a093c00289130047197c03e82d4800b004400e894b0b0606e4002807b000e008c379874d009205cc028865f005a3c3a024c25100390016008801d1296160c0028099045e163459e4005803a01ec32f8011003a252c2c183c7000e008c12781b90e9a012414383d11176071c04585650622001416a825304fe0514403816f012d012606e8b7a808b06e402d8277017205cc0c9915d009d00b60dc805b0172061400083c7153600b40b78ee90d0a029c10b402d8372016c05c8185000204bc7858ee90b6a14ca011c2511e09007e11785c90a510076025801d0c6a01143a68037003e000402581b90116030c0ce80ce803b004400f8001009606e43a6801d0116472c061874d006e033a00ec011005a007400f804b03721d34022805d0e5a0e0c030802300f2)))) (q (q (ReplayFast.packedGroup 6 0x15fc1dc89850f8214c40a386f305f1006e00880050012000c14f8013001e00040038f2b1e7a3d1c79a8039082e098451987990142201494481750cbe3c0415f8f4880270024001800500023c44002800708223caa007c0050012000c000800701923caa001c01300120004117800304da19843318025000e1f9c3f287e9100a20ac0078e9b035a016479485d3216e3c92009c003001219843318599000e3c9c0088001083600e41178f451e724b2c798842300b23cfc2bf8ce1003e2852001c0090002198433183bf0b32004c0018227031a001c01580270036009c0118b97004215fc5cf402b800e00aa001c009000219843318013077e001c001802100b2008c015cf2700723d149658f30804700440138f291e463c4c790826f0f0a2002010cf25004e3cfa001c0090002198c00980070006004479180271e71000e00380090002198433180130b32008423a83b90afe008c20d853d0005008e28280070002008407388011e42021c0d640219e52009c7a24013804206bc0da81bb00120004094812d024a198c2cc80d700fe001c0dc83b9077e0eec015847500462dcc017817d003e026400981dd00ca081c107828f03a2011c3bb876f00624a642a48033051600d401b803d0fe20abc6d58d1f0126179c6d7403d800a226c482829d0cda1cdc6d94037800a37fc6fe8db124424d0490940358d761af46ff40339ade363c14e82af0d7a3f1a017c3b9001216643318125037606d40d78021077e0004015802308ea21fc0178cbf00e235f2017c47507760efc0d781bb00120004094812d024a19842cc80d707720a344408ce1199602cc017850119f203ac07b803f0bd6020c67b402f800a0a743bb876f19f633f491086bb0fe2226c48282731bd500ae5b1815d1105008e00084750046140401582bd01320a241be887e80574804345802b051221fc0f480e9006202cc4408c86805748040be8d55012a079403281ff18da304a011c0fb01da03e443f821f02f900860dd81250cc6166400483b90da2008418d82b9057609ac14440218da20c24009c009000202640d781b5037604942cc80d7004211d428080230026364462e8c99051603ac05981d51ab9008e0d781b5037632246148d6f016603ac14581d51a3d00865d08b6d0027001421381d1013100060608000801f205c0078f311d363c82007c82311b628cc41d8a448013004c0078007004200243318f26801300440038ee3006a04ac791822f026200ac0d6802900b200bc2e984b70cc23c940398f290a0a114c158800900464ac2017c0110f2e20a43cf8875000e3c8c02c86611e4a3ca4016c57f020500ae0038120804709b409940218026003c3318011083600840138f390f6e3baa010c12b02363baa00dc0111e45004e0078663000a006c00981b90182016c05c82770326003c1dc859902e61984027801d0042138427682cb0eee1dbc0d3826516aa2d4c5af8b5102d22d72010c193037203040b9800f00b609dc05c80130b32013c0a0807f0036198400e813b173a45140038148803b004406081730326001c0319145062e05ac28081ad015d006e0078019802201fc003859902e6032c338867f096a017a009c00f00220014060805b04c6198c00380f50cc2026a007c00d0026003c00ac011000a3cf472b8eef0372030402d80b9032601fc0038f4315be104c09e8043023d004e0028eef001a0014008937f1e79003e02d80c104c60112006c005000e3caa002c005001a11d4007400d801a1d3414f400f80220054006874d0372082c39486a51526001406083d1045e0064008800d000a1d3400a81b90e5a082c81b90310182026400787290d4a0f4403f861b0cbe18d423b80131252060c01e80e50059006666b8cdb0be2334a007c01102be1b4c21f8047145d0036008800d002a1d3400c80210e4a1ab4357801b000e0e0c00e8005001e3c8c1e38475186d003e2c18005078e211a006c011002a1d3400c80210e4a1abc006800f1e7205940b78efd24523baa007c0110032003400d80150e9a008439286ad0d5e0e0c12786f300461a34110800f2481008e0088007000a03048858130804306e410580148037004400c80150e9a006c35887250dc21b8c101401b801a008c89c80150e9a006c010802b11f10086008801900f606e400e8015000a1d34105819f08ee0f1c0e0401b8022006400280c10372003401181fd003a1d3400a801b041602c40cf8477052a00849a68abb039607b200dc01100320014060807f037200340119139003a00bc3a68015112e1b7c19d82450e8e44e40fe803702fa0c5400d876b0abe083405f401b9576006c1c28033032a3eba00dc011003605fc28b820c806f07f489c820f04224d34163801b04720e12015c2a32259008e00c8015005e001c399401d80220064017874d002a01a444b800d06ea0de40dc807f003a081489c81fd107202fa00ec01100fe06e400a837906ea0064017874d00d2225c0068901061e08140fe4019802a00641ba800d04c2007415b9139006d00763188014803300543188011001a098432f8013000a030400380150e3e1d342bc847708ea154400c81fd064e0e0410e892880330034130865f0026005438f874d0af2001400c847708ea030403f870d003a08fc1b6802314d200ac016c047043e08ec0be4023800a030403f802102ae) (ReplayFast.packedGroup 4 0xc000401f84da005a00dc0090026008a00bc0030325004e00180c08013016c001c0130006002400692b90055004e0098003003e198400d4013a2160022001c0030012186403d4003804e005c00481ad00b2174c117810d00061f94414882b002600b40104027801206b42e9810d0cc2003200bc009006600e400b8029045e16c420d811910bd005e0198055147e00260048663002d006e19b8012802f011c01c800900624dfc01780170092006c965802b084606b406c85d3110e009c534803f0075012632f8008802f106c11780390b5a005c1f5802b103606b43c585d30bf9011e00486630019004603f813c800f01fc0654005800a001c00880f4801700440054045800e4cba01fc0050a3100f603f8496806f001c1ea403580223cea019c011000e3c8a018c011000a3cf2017c0051ddd000e00182988057001479a402980223cb2013c0051e2100960038f04804706e405c4021800e3c9200fc0071e41006e0028f488027001c794400f800e38da004c00f001200440028003002606b42118f470b323ce479f857f045e338410a823c8027001c070400f80b20026798807b000e000c7938039045e1e6c5194003800a0044001801b00b23d0c14f8013001200a404084b7057a003c79e8f471e0215fc00f884f24a2250a00fc1650a0a)) (q (ReplayFast.packedGroup 2 0xc0008f3f0042002c02180411e16118c7744001801a000c00a801b002e002c00c800f01ce166400080070cc200740228025006e00f4114857f19e90066006800300460064006801504ca01ec0058599006e4d842bf8d5a80170034001800b0cc200d200ac663001b004c001800d02e600048ae80148047) (q (ReplayFast.packedGroup 1 0x10c0208004800f000c0008173001a005c001801b002616440088b7101510006000801f0006006c00b8013002a008479f8e43000e4b240084007802a) (ReplayFast.packedGroup 0 0x48003002a004c0008263000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32267 : (runProg 6 (evenMask 217) (s32267,get4 s32267 0) p32267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h24 h38 h52 h70 h80 h85 h102 h104 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,Z4412,Z933,Z933⟩,⟨Z1787,Z5082,Z1787,Z1787⟩,⟨Z2700,Z5850,Z2700,Z2700⟩⟩,⟨⟨Z173,Z3858,Z173,Z173⟩,⟨(R (R Z1197 u85 85) u88 88),Z4578,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z5219,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),(R (R Z6713 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z508,Z4086,Z508,Z508⟩,⟨(R u27 Z1401 27),(R Z4736 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z5405,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3181,(R (R Z6931 u6 6) u70 70),Z3181,Z3181⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4242,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1545,(R Z4857 u8 8),Z1545,Z1545⟩,⟨(R u16 Z2445 16),Z5546,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u120 Z3307 120),Z7356,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z4452,Z989,Z989⟩,⟨Z1848,Z5108,Z1848,Z1848⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6030 u6 6) u70 70),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z193,Z3885,Z193,Z193⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4612,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2147 108),Z5301,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2955 57),Z6754,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4124,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1461 21),(R Z4767 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2330,Z5437,Z2330,Z2330⟩,⟨Z3203,(R (R Z6992 u6 6) u70 70),Z3203,Z3203⟩⟩,⟨⟨(R Z773 u80 80),Z4280,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1571 27),(R Z4886 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),Z5579,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3359,Z7756,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1044 21),Z4492,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1898 101),Z5147,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2829 u56 56),(R (R Z6082 u6 6) u70 70),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4002 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1352,Z4648,Z1352,Z1352⟩,⟨(R Z2195 u44 44),Z5335,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6872,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z621,Z4164,Z621,Z621⟩,⟨Z1508,(R Z4794 u8 8),Z1508,Z1508⟩,⟨(R Z2377 u102 102),Z5466,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3251,(R (R Z7029 u6 6) u70 70),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z800 16),Z4320,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u24 Z1621 24),Z4937,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2585,Z5716,Z2585,Z2585⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,Z4542,Z1139,Z1139⟩,⟨(R u101 Z1995 101),Z5177,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6162,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z480,(R Z4040 u8 8),Z480,Z480⟩,⟨(R u91 Z1384 91),Z4688,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2259 108),Z5375,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3136 121),(R (R Z6906 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4204,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1529,(R Z4817 u8 8),Z1529,Z1529⟩,⟨Z2414,Z5493,Z2414,Z2414⟩,⟨Z3283,Z7204,Z3283,Z3283⟩⟩,⟨⟨Z909,Z4362,Z909,Z909⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5057,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2645 u116 116),Z5772,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z941 27),Z4426,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1801,Z5088,Z1801,Z1801⟩,⟨(R u37 (R u21 Z2719 21) 37),Z5862,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z178,Z3864,Z178,Z178⟩,⟨(R u24 Z1202 24),Z4586,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2112,Z5240,Z2112,Z2112⟩,⟨(R u121 Z2942 121),(R (R Z6720 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨(R u91 Z1422 91),(R Z4751 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),Z5410,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3187,(R (R Z6953 u6 6) u70 70),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z728 16),Z4252,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1549,(R Z4865 u8 8),Z1549,Z1549⟩,⟨(R u104 Z2463 104),Z5552,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 (R u24 Z1002 24) 52),Z4464,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5120,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u120 Z2781 120),(R (R Z6040 u6 6) u70 70),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z3976 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4620,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2155 108),Z5317,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2975 121),Z6761,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4134,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1495 u85 85),(R Z4778 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2345,Z5445,Z2345,Z2345⟩,⟨Z3207,(R (R Z6999 u6 6) u70 70),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z778 16),Z4290,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1585 91),(R Z4892 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2532 121),Z5606,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3747,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4506,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z5152,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2834 120),(R (R Z6091 u6 6) u70 70),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4010 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,Z4656,Z1356,Z1356⟩,⟨(R u108 Z2203 108),Z5341,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3052,(R (R Z6885 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z643 u5 5),Z4172,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1512,(R Z4799 u8 8),Z1512,Z1512⟩,⟨Z2382,Z5472,Z2382,Z2382⟩,⟨Z3260,(R (R Z7036 u6 6) u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4328,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1636,Z4945,Z1636,Z1636⟩,⟨(R Z2589 u116 116),Z5736,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4550,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1999 101),Z5184,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2917 57),Z6254,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z491,(R Z4048 u8 8),Z491,Z491⟩,⟨(R u91 Z1389 91),Z4700,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),Z5380,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3143 121),(R (R Z6912 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z678,Z4214,Z678,Z678⟩,⟨Z1533,(R Z4824 u8 8),Z1533,Z1533⟩,⟨Z2421,Z5507,Z2421,Z2421⟩,⟨(R u120 Z3292 120),Z7238,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z914,Z4378,Z914,Z914⟩,⟨(R Z1734 u38 38),Z5066,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2651 52),Z5778,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z967 91),Z4434,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,Z5093,Z1817,Z1817⟩,⟨(R u101 Z2734 101),(R (R Z5955 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z185,Z3874,Z185,Z185⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4592,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2135,Z5262,Z2135,Z2135⟩,⟨Z2946,(R (R Z6726 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z534,Z4104,Z534,Z534⟩,⟨(R u91 Z1426 91),(R Z4757 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),Z5417,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3195,(R (R Z6958 u6 6) u70 70),Z3195,Z3195⟩⟩,⟨⟨Z761,Z4262,Z761,Z761⟩,⟨(R u27 Z1554 27),(R Z4870 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2469 104),Z5569,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3337,Z7533,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,Z4472,Z1018,Z1018⟩,⟨(R u37 Z1879 37),Z5135,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2790 120),(R (R Z6061 u6 6) u70 70),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z326 u5 5),(R Z3984 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1329,Z4628,Z1329,Z1329⟩,⟨(R u108 Z2159 108),Z5321,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2979 121),Z6776,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4144,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1500,(R Z4784 u8 8),Z1500,Z1500⟩,⟨(R Z2353 u38 38),Z5453,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3219,(R (R Z7006 u6 6) u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u16 Z784 16),Z4302,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1592 91),(R Z4903 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2553 52),Z5633,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3754,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4520,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u37 Z1971 37),Z5159,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2840 120),(R (R Z6095 u6 6) u70 70),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4020 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1372 27),Z4668,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2251 108),Z5362,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3097 108),(R (R Z6892 u6 6) u70 70),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z657,Z4184,Z657,Z657⟩,⟨Z1516,(R Z4804 u8 8),Z1516,Z1516⟩,⟨Z2392,Z5479,Z2392,Z2392⟩,⟨Z3267,Z7089,Z3267,Z3267⟩⟩,⟨⟨Z883,Z4342,Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z4960,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2593 u116 116),Z5752,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3472⟩⟩,⟨⟨⟨Z161,Z3821,Z161,Z161⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4558,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5193,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2930 121),Z6516,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z498,Z4058,Z498,Z498⟩,⟨(R u91 Z1393 91),Z4708,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),Z5388,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3155,(R (R Z6918 u6 6) u70 70),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z687 16),Z4222,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1537,(R Z4842 u8 8),Z1537,Z1537⟩,⟨Z2430,Z5515,Z2430,Z2430⟩,⟨(R u120 Z3298 120),Z7262,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z922,Z4390,Z922,Z922⟩,⟨(R Z1759 u102 102),Z5073,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u52 Z2661 52),Z5788,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z4444,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1828 52),Z5099,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2753,Z5974,Z2753,Z2753⟩⟩,⟨⟨Z189,Z3880,Z189,Z189⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4600,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R Z2141 u44 44),Z5295,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2950 57),Z6731,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4116,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),(R Z4762 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),Z5428,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3199,(R (R Z6987 u6 6) u70 70),Z3199,Z3199⟩⟩,⟨⟨Z768,Z4272,Z768,Z768⟩,⟨(R u27 Z1564 27),(R Z4877 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z5574,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3352,Z7691,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4482,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1894 101),Z5141,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2804 u102 102),(R (R Z6066 u6 6) u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z348,(R Z3992 u8 8),Z348,Z348⟩,⟨Z1345,Z4640,Z1345,Z1345⟩,⟨Z2181,Z5326,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6845,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4152,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1504,(R Z4789 u8 8),Z1504,Z1504⟩,⟨Z2368,Z5461,Z2368,Z2368⟩,⟨Z3237,(R (R Z7024 u6 6) u70 70),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z793 16),Z4310,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1606,Z4910,Z1606,Z1606⟩,⟨Z2573,Z5671,Z2573,Z2573⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1104 21),Z4530,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5171,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2852,Z6114,Z2852,Z2852⟩⟩,⟨⟨Z471,(R Z4028 u8 8),Z471,Z471⟩,⟨(R u91 Z1380 91),Z4676,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),Z5368,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3110 57),(R (R Z6899 u6 6) u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z668,Z4194,Z668,Z668⟩,⟨Z1520,(R Z4808 u8 8),Z1520,Z1520⟩,⟨Z2403,Z5487,Z2403,Z2403⟩,⟨Z3274,Z7174,Z3274,Z3274⟩⟩,⟨⟨Z901,Z4350,Z901,Z901⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5039,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,Z5767,Z2639,Z2639⟩,Z3495⟩⟩,⟨⟨⟨Z165,Z3833,Z165,Z165⟩,⟨Z1193,Z4566,Z1193,Z1193⟩,⟨(R u104 (R Z2059 u102 102) 104),Z5213,(R u104 (R Z2059 u102 102) 104),(R u104 (R Z2059 u102 102) 104)⟩,⟨(R u121 Z2934 121),Z6598,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z504,Z4078,Z504,Z504⟩,⟨(R u27 Z1397 27),Z4728,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),Z5400,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3173,(R (R Z6926 u6 6) u70 70),Z3173,Z3173⟩⟩,⟨⟨Z707,Z4230,Z707,Z707⟩,⟨Z1541,(R Z4850 u8 8),Z1541,Z1541⟩,⟨Z2434,Z5536,Z2434,Z2434⟩,⟨Z3303,Z7314,Z3303,Z3303⟩⟩,⟨⟨Z929,Z4400,Z929,Z929⟩,⟨(R Z1763 u102 102),Z5077,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u52 Z2668 52) u56 56),Z5814,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,Z4414,Z934,Z934⟩,⟨Z1788,Z5083,Z1788,Z1788⟩,⟨(R u37 Z2703 37),Z5851,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z175,Z3859,Z175,Z175⟩,⟨(R (R Z1198 u85 85) u88 88),Z4580,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z5221,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),(R (R Z6714 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z509,Z4088,Z509,Z509⟩,⟨(R u27 Z1403 27),(R Z4737 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2276,Z5406,Z2276,Z2276⟩,⟨Z3182,(R (R Z6948 u6 6) u70 70),Z3182,Z3182⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4244,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1546,(R Z4858 u8 8),Z1546,Z1546⟩,⟨(R u16 Z2451 16),Z5548,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u120 Z3308 120),Z7383,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z999 52),Z4458,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5112,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2778 u38 38),(R (R Z6032 u6 6) u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3887,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4614,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2148,Z5302,Z2148,Z2148⟩,⟨(R u57 Z2956 57),Z6755,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z560,Z4126,Z560,Z560⟩,⟨Z1470,(R Z4770 u8 8),Z1470,Z1470⟩,⟨Z2335,Z5441,Z2335,Z2335⟩,⟨Z3204,(R (R Z6995 u6 6) u70 70),Z3204,Z3204⟩⟩,⟨⟨(R Z774 u80 80),Z4282,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1572 27),(R Z4887 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),Z5580,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3382,Z7767,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1046 21),Z4494,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1899 101),Z5148,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2830 u56 56),(R (R Z6084 u6 6) u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4004 u8 8),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1353,Z4650,Z1353,Z1353⟩,⟨(R u108 Z2197 108),Z5337,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6875,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4166,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1509,(R Z4796 u8 8),Z1509,Z1509⟩,⟨(R Z2379 u102 102),Z5467,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3257,(R (R Z7030 u6 6) u70 70),Z3257,Z3257⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4322,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1622 16),Z4938,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2586,Z5732,Z2586,Z2586⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4544,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z5180,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6166,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z481,(R Z4042 u8 8),Z481,Z481⟩,⟨(R u91 Z1385 91),Z4690,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2260 108),Z5376,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3137 121),(R (R Z6907 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4206,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1530,(R Z4819 u8 8),Z1530,Z1530⟩,⟨Z2415,Z5496,Z2415,Z2415⟩,⟨(R Z3288 u56 56),Z7205,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z910,Z4363,Z910,Z910⟩,⟨Z1712,Z5062,Z1712,Z1712⟩,⟨Z2646,Z5773,Z2646,Z2646⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),Z4428,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1812,Z5090,Z1812,Z1812⟩,⟨(R u37 (R u21 Z2720 21) 37),Z5872,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z181,Z3866,Z181,Z181⟩,⟨(R u24 Z1203 24),Z4587,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2117,Z5258,Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R (R Z6721 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4098,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),(R Z4752 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),Z5411,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,(R (R Z6954 u6 6) u70 70),Z3192,Z3192⟩⟩,⟨⟨(R u16 Z731 16),Z4254,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1550,(R Z4866 u8 8),Z1550,Z1550⟩,⟨Z2464,Z5559,Z2464,Z2464⟩,⟨Z3326,Z7525,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z1005 52),Z4466,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u104 Z1857 104),Z5125,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2783 120),(R (R Z6046 u6 6) u70 70),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z3978 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1307,Z4622,Z1307,Z1307⟩,⟨(R u108 Z2156 108),Z5318,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2976 121),Z6763,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4138,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1496,(R Z4781 u8 8),Z1496,Z1496⟩,⟨Z2348,Z5448,Z2348,Z2348⟩,⟨Z3208,(R (R Z7000 u6 6) u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z780 16),Z4292,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1586 91),(R Z4893 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,Z5610,Z2537,Z2537⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4514,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5154,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u120 Z2836 120),(R (R Z6092 u6 6) u70 70),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z429,(R Z4012 u8 8),Z429,Z429⟩,⟨Z1357,Z4662,Z1357,Z1357⟩,⟨(R u108 Z2205 108),Z5345,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3075 u44 44),(R (R Z6887 u6 6) u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z645,Z4178,Z645,Z645⟩,⟨Z1513,(R Z4801 u8 8),Z1513,Z1513⟩,⟨Z2385,Z5473,Z2385,Z2385⟩,⟨Z3262,Z7037,Z3262,Z3262⟩⟩,⟨⟨(R u65 Z859 65),Z4330,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z4946,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2590 u116 116),Z5737,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4552,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z2000 101),Z5185,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2924 57),Z6276,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z492,Z4050,Z492,Z492⟩,⟨(R u91 Z1390 91),Z4702,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),Z5381,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3144 121),(R (R Z6914 u6 6) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z681,Z4216,Z681,Z681⟩,⟨Z1534,(R Z4825 u8 8),Z1534,Z1534⟩,⟨Z2424,Z5508,Z2424,Z2424⟩,⟨Z3293,Z7248,Z3293,Z3293⟩⟩,⟨⟨Z918,Z4382,Z918,Z918⟩,⟨(R Z1735 u38 38),Z5067,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2655 52),Z5780,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z4438,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,Z5095,Z1818,Z1818⟩,⟨(R u101 Z2738 101),(R (R Z5956 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z186,Z3875,Z186,Z186⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4594,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z2138 u44 44),Z5272,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2947 57),(R (R Z6728 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4110,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),(R Z4758 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),Z5421,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3196,(R (R Z6982 u6 6) u70 70),Z3196,Z3196⟩⟩,⟨⟨Z764,Z4264,Z764,Z764⟩,⟨(R u27 Z1558 27),(R Z4874 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z5570,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3339,Z7555,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨Z1029,Z4474,Z1029,Z1029⟩,⟨(R u37 Z1880 37),Z5136,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2792 120),(R (R Z6062 u6 6) u70 70),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z331,(R Z3986 u8 8),Z331,Z331⟩,⟨Z1330,Z4630,Z1330,Z1330⟩,⟨Z2162,Z5322,Z2162,Z2162⟩,⟨(R u121 Z2980 121),Z6795,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4146,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1501,(R Z4785 u8 8),Z1501,Z1501⟩,⟨(R Z2355 u38 38),Z5454,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3232,(R (R Z7007 u6 6) u70 70),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z787 16),Z4304,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1596 91),Z4904,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2554 52),Z5637,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4522,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u37 Z1972 37),Z5162,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2841 120),(R (R Z6096 u6 6) u70 70),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4022 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z4670,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),Z5363,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3100 u116 116),(R (R Z6895 u6 6) u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z660,Z4186,Z660,Z660⟩,⟨Z1517,(R Z4805 u8 8),Z1517,Z1517⟩,⟨Z2394,Z5480,Z2394,Z2394⟩,⟨Z3268,Z7118,Z3268,Z3268⟩⟩,⟨⟨Z894,Z4344,Z894,Z894⟩,⟨(R (R Z1657 u80 80) u88 88),Z4964,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2594,Z5754,Z2594,Z2594⟩,Z3475⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3823,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1155 24),Z4560,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z2055 104),Z5197,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z2931 121),Z6526,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z499,Z4060,Z499,Z499⟩,⟨Z1394,Z4722,Z1394,Z1394⟩,⟨(R u108 Z2268 108),Z5391,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3158,(R (R Z6921 u6 6) u70 70),Z3158,Z3158⟩⟩,⟨⟨Z690,Z4224,Z690,Z690⟩,⟨Z1538,(R Z4846 u8 8),Z1538,Z1538⟩,⟨Z2431,Z5516,Z2431,Z2431⟩,⟨(R u120 Z3299 120),Z7263,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z924,Z4394,Z924,Z924⟩,⟨(R Z1760 u102 102),Z5074,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2662 52),Z5796,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z4446,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1834 52),Z5100,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2771,Z6018,Z2771,Z2771⟩⟩,⟨⟨Z190,Z3881,Z190,Z190⟩,⟨Z1254,Z4602,Z1254,Z1254⟩,⟨(R Z2143 u44 44),Z5296,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2951 57),Z6739,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4118,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,(R Z4763 u8 8),Z1446,Z1446⟩,⟨(R u101 Z2322 101),Z5431,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3200,(R (R Z6989 u6 6) u70 70),Z3200,Z3200⟩⟩,⟨⟨Z770,Z4274,Z770,Z770⟩,⟨(R u27 Z1565 27),(R Z4882 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z5575,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3353,Z7695,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1039 u116 116),Z4486,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1895 101),Z5142,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2806,(R (R Z6068 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z349,(R Z3994 u8 8),Z349,Z349⟩,⟨Z1347,Z4642,Z1347,Z1347⟩,⟨Z2188,Z5329,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6847,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4154,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1505,(R Z4790 u8 8),Z1505,Z1505⟩,⟨Z2371,Z5462,Z2371,Z2371⟩,⟨Z3240,(R (R Z7025 u6 6) u70 70),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z796 16),Z4312,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z4914,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2574,Z5710,Z2574,Z2574⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1106 24),Z4532,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5172,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2858,Z6130,Z2858,Z2858⟩⟩,⟨⟨Z472,(R Z4030 u8 8),Z472,Z472⟩,⟨(R u91 Z1381 91),Z4682,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),Z5370,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),(R (R Z6900 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z669,Z4198,Z669,Z669⟩,⟨Z1524,(R Z4810 u8 8),Z1524,Z1524⟩,⟨Z2404,Z5488,Z2404,Z2404⟩,⟨Z3276,Z7178,Z3276,Z3276⟩⟩,⟨⟨Z905,Z4352,Z905,Z905⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5040,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2641 u116 116),Z5768,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3496⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3835,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1194,Z4568,Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z5214,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),Z6702,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z505,Z4080,Z505,Z505⟩,⟨(R u27 Z1398 27),Z4730,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),Z5401,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3174,(R (R Z6927 u6 6) u70 70),Z3174,Z3174⟩⟩,⟨⟨Z716,Z4232,Z716,Z716⟩,⟨Z1542,(R Z4852 u8 8),Z1542,Z1542⟩,⟨Z2435,Z5537,Z2435,Z2435⟩,⟨(R u120 Z3304 120),Z7343,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z930,Z4402,Z930,Z930⟩,⟨Z1765,Z5078,Z1765,Z1765⟩,⟨(R (R u52 Z2669 52) u56 56),Z5841,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z4416,Z935,Z935⟩,⟨Z1799,Z5085,Z1799,Z1799⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5852,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z176,Z3860,Z176,Z176⟩,⟨(R Z1199 u88 88),Z4582,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2106 121),Z5225,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R (R Z6715 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z510,Z4090,Z510,Z510⟩,⟨(R u27 Z1404 27),(R Z4740 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2278 37),Z5407,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3183,(R (R Z6949 u6 6) u70 70),Z3183,Z3183⟩⟩,⟨⟨Z724,Z4246,Z724,Z724⟩,⟨Z1547,(R Z4861 u8 8),Z1547,Z1547⟩,⟨(R (R Z2456 u40 40) u44 44),Z5549,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨(R u120 Z3310 120),Z7387,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1000 24),Z4460,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 Z1851 104),Z5115,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6036 u6 6) u70 70),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3891,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4616,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2150,Z5315,Z2150,Z2150⟩,⟨(R u121 Z2973 121),Z6758,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,⟨Z1483,(R Z4776 u8 8),Z1483,Z1483⟩,⟨Z2341,Z5443,Z2341,Z2341⟩,⟨Z3205,(R (R Z6996 u6 6) u70 70),Z3205,Z3205⟩⟩,⟨⟨(R Z775 u80 80),Z4286,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1580 91),(R Z4888 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z5587,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3743,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4502,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1901 101),Z5150,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2831 u56 56),(R (R Z6089 u6 6) u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z406,(R Z4006 u8 8),Z406,Z406⟩,⟨Z1354,Z4652,Z1354,Z1354⟩,⟨(R u108 Z2198 108),Z5338,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6882,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4168,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1510,(R Z4797 u8 8),Z1510,Z1510⟩,⟨(R Z2380 u102 102),Z5470,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3258,(R (R Z7034 u6 6) u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4324,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z4940,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2587,Z5733,Z2587,Z2587⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4546,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1997 101),Z5181,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z6194,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨Z486,(R Z4044 u8 8),Z486,Z486⟩,⟨(R u91 Z1387 91),Z4692,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),Z5377,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3138 121),(R (R Z6908 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4210,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1531,(R Z4821 u8 8),Z1531,Z1531⟩,⟨Z2418,Z5498,Z2418,Z2418⟩,⟨(R Z3289 u56 56),Z7209,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z911,Z4366,Z911,Z911⟩,⟨Z1726,Z5063,Z1726,Z1726⟩,⟨(R u52 Z2649 52),Z5774,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z954 27),Z4430,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,Z5091,Z1813,Z1813⟩,⟨(R u101 Z2729 101),(R (R Z5953 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z182,Z3868,Z182,Z182⟩,⟨(R u24 Z1206 24),Z4588,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2122,Z5259,Z2122,Z2122⟩,⟨(R u121 Z2944 121),(R (R Z6722 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),(R Z4753 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),Z5415,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3193,(R (R Z6956 u6 6) u70 70),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z733 16),Z4256,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1551,(R Z4867 u8 8),Z1551,Z1551⟩,⟨(R u108 (R u104 Z2466 104) 108),Z5566,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3331,Z7528,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 (R u24 Z1007 24) 52),Z4468,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u108 Z1859 108),Z5127,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2784,(R (R Z6048 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z3980 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1319,Z4624,Z1319,Z1319⟩,⟨(R u108 Z2157 108),Z5319,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2977 121),Z6769,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4140,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1498 u85 85),(R Z4782 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2350 u38 38),Z5451,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3210,(R (R Z7003 u6 6) u70 70),Z3210,Z3210⟩⟩,⟨⟨(R u16 Z781 16),Z4294,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1590 91),(R Z4901 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z5616,Z2541,Z2541⟩,Z3390⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4516,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z5155,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2837 120),(R (R Z6093 u6 6) u70 70),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4016 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z4664,Z1358,Z1358⟩,⟨Z2222,Z5353,Z2222,Z2222⟩,⟨(R u108 Z3090 108),(R (R Z6890 u6 6) u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z647,Z4180,Z647,Z647⟩,⟨Z1514,(R Z4802 u8 8),Z1514,Z1514⟩,⟨Z2388,Z5474,Z2388,Z2388⟩,⟨Z3264,Z7039,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z866 65),Z4332,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1654 u88 88),Z4949,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2591 u116 116),Z5750,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3470⟩⟩,⟨⟨⟨Z139,Z3818,Z139,Z139⟩,⟨Z1148,Z4554,Z1148,Z1148⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5190,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u57 Z2925 57),Z6362,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,⟨(R u91 Z1391 91),Z4704,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2265 108),Z5383,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3149 121),(R (R Z6915 u6 6) u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4218,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1535,(R Z4831 u8 8),Z1535,Z1535⟩,⟨Z2427,Z5511,Z2427,Z2427⟩,⟨Z3294,Z7251,Z3294,Z3294⟩⟩,⟨⟨Z920,Z4384,Z920,Z920⟩,⟨(R Z1737 u38 38),Z5070,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2656 52),Z5782,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),Z4442,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1821 52),Z5096,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2740 101),Z5958,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z187,Z3876,Z187,Z187⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4596,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R Z2139 u44 44),Z5276,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z6729 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4112,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R Z4759 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),Z5424,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3197,(R (R Z6983 u6 6) u70 70),Z3197,Z3197⟩⟩,⟨⟨Z765,Z4266,Z765,Z765⟩,⟨(R u27 Z1559 27),(R Z4875 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2473 108),Z5571,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3341,Z7565,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1036 u88 88),Z4476,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1885 37),Z5138,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2794 120),(R (R Z6063 u6 6) u70 70),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z334,(R Z3988 u8 8),Z334,Z334⟩,⟨Z1331,Z4632,Z1331,Z1331⟩,⟨Z2168,Z5324,Z2168,Z2168⟩,⟨(R u121 Z2981 121),Z6796,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,Z4148,Z605,Z605⟩,⟨Z1502,(R Z4787 u8 8),Z1502,Z1502⟩,⟨Z2361,Z5457,Z2361,Z2361⟩,⟨Z3233,(R (R Z7008 u6 6) u70 70),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z789 16),Z4306,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1597 91),Z4905,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2557 52),Z5661,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3757,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4526,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u37 Z1973 37),Z5164,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2845,(R (R Z6098 u6 6) u70 70),Z2845,Z2845⟩⟩,⟨⟨Z455,(R Z4024 u8 8),Z455,Z455⟩,⟨(R u91 Z1378 91),Z4672,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),Z5366,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3105,(R (R Z6896 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨Z665,Z4188,Z665,Z665⟩,⟨Z1518,(R Z4806 u8 8),Z1518,Z1518⟩,⟨Z2398,Z5481,Z2398,Z2398⟩,⟨Z3270,Z7127,Z3270,Z3270⟩⟩,⟨⟨Z896,Z4346,Z896,Z896⟩,⟨(R (R Z1658 u80 80) u88 88),Z5005,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u52 Z2600 52),Z5759,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3489⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3824,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 Z1158 24),Z4562,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u120 (R u104 Z2056 104) 120),Z5198,(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,⟨(R u121 Z2932 121),Z6534,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z501,Z4062,Z501,Z501⟩,⟨(R u27 Z1395 27),Z4724,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),Z5397,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3161,(R (R Z6922 u6 6) u70 70),Z3161,Z3161⟩⟩,⟨⟨Z703,Z4226,Z703,Z703⟩,⟨Z1539,(R Z4847 u8 8),Z1539,Z1539⟩,⟨Z2432,Z5532,Z2432,Z2432⟩,⟨Z3300,Z7278,Z3300,Z3300⟩⟩,⟨⟨Z925,Z4396,Z925,Z925⟩,⟨(R Z1761 u102 102),Z5075,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2663 52),Z5797,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z982 91),Z4448,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1845 104),Z5101,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6022,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z191,Z3882,Z191,Z191⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4604,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2144 108),Z5297,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),Z6748,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4120,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R Z4765 u8 8),Z1447,Z1447⟩,⟨Z2325,Z5432,Z2325,Z2325⟩,⟨Z3201,(R (R Z6990 u6 6) u70 70),Z3201,Z3201⟩⟩,⟨⟨(R Z771 u80 80),Z4276,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1566 27),(R Z4883 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2493 57),Z5576,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3355,Z7696,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4488,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1896 101),Z5145,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,(R (R Z6078 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z350,(R Z3996 u8 8),Z350,Z350⟩,⟨Z1350,Z4644,Z1350,Z1350⟩,⟨(R Z2193 u44 44),Z5330,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6851,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4156,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1506,(R Z4792 u8 8),Z1506,Z1506⟩,⟨Z2374,Z5463,Z2374,Z2374⟩,⟨Z3245,(R (R Z7026 u6 6) u70 70),Z3245,Z3245⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4314,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1616 16),Z4926,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2577,Z5714,Z2577,Z2577⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1108 24),Z4534,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5175,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2887 120),Z6134,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z475,(R Z4032 u8 8),Z475,Z475⟩,⟨(R u91 Z1382 91),Z4684,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2257 108),Z5371,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),(R (R Z6901 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z670,Z4199,Z670,Z670⟩,⟨Z1527,(R Z4811 u8 8),Z1527,Z1527⟩,⟨Z2406,Z5491,Z2406,Z2406⟩,⟨Z3277,Z7182,Z3277,Z3277⟩⟩,⟨⟨Z906,Z4358,Z906,Z906⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5041,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2642 u116 116),Z5769,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3517⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3841,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4570,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5215,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),Z6704,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z506,Z4082,Z506,Z506⟩,⟨(R u27 Z1399 27),Z4732,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),Z5402,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3178,(R (R Z6929 u6 6) u70 70),Z3178,Z3178⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4234,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1543,(R Z4854 u8 8),Z1543,Z1543⟩,⟨Z2438,Z5544,Z2438,Z2438⟩,⟨(R u120 Z3305 120),Z7348,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z931,Z4404,Z931,Z931⟩,⟨Z1773,Z5079,Z1773,Z1773⟩,⟨(R (R u52 Z2670 52) u56 56),Z5845,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z936,Z4424,Z936,Z936⟩,⟨Z1800,Z5086,Z1800,Z1800⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5854,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z177,Z3861,Z177,Z177⟩,⟨(R Z1200 u85 85),Z4584,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2109 121),Z5228,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2941 121),(R (R Z6717 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z511,Z4094,Z511,Z511⟩,⟨(R u91 Z1421 91),(R Z4748 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2285 37),Z5409,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3184,(R (R Z6950 u6 6) u70 70),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z726 16),Z4250,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1548,(R Z4863 u8 8),Z1548,Z1548⟩,⟨(R u108 Z2462 108),Z5550,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3313,Z7512,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1001 24),Z4462,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u108 Z1853 108),Z5116,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2780 120),(R (R Z6038 u6 6) u70 70),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z300,(R Z3974 u8 8),Z300,Z300⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4618,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2154 108),Z5316,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2974 121),Z6759,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z566 16),Z4130,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1494 u85 85),(R Z4777 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2342,Z5444,Z2342,Z2342⟩,⟨Z3206,(R (R Z6998 u6 6) u70 70),Z3206,Z3206⟩⟩,⟨⟨Z776,Z4288,Z776,Z776⟩,⟨(R u91 Z1584 91),(R Z4889 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),Z5596,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4504,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1902 101),Z5151,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2833 120),(R (R Z6090 u6 6) u70 70),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4008 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z4654,Z1355,Z1355⟩,⟨(R u108 Z2201 108),Z5339,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6884 u6 6) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4170,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1511,(R Z4798 u8 8),Z1511,Z1511⟩,⟨(R Z2381 u102 102),Z5471,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3259,(R (R Z7035 u6 6) u70 70),Z3259,Z3259⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4326,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z4941,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R Z2588 u116 116),Z5735,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4548,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1998 101),Z5182,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2915 57),Z6196,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z488,(R Z4046 u8 8),Z488,Z488⟩,⟨(R u91 Z1388 91),Z4698,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),Z5379,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3142 121),(R (R Z6911 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z677,Z4212,Z677,Z677⟩,⟨Z1532,(R Z4823 u8 8),Z1532,Z1532⟩,⟨Z2420,Z5506,Z2420,Z2420⟩,⟨Z3291,Z7210,Z3291,Z3291⟩⟩,⟨⟨Z913,Z4372,Z913,Z913⟩,⟨(R Z1733 u38 38),Z5065,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2650 52),Z5776,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z964 91),Z4432,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,Z5092,Z1814,Z1814⟩,⟨(R u101 Z2732 101),(R (R Z5954 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z184,Z3873,Z184,Z184⟩,⟨(R u24 Z1212 24),Z4590,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2134,Z5261,Z2134,Z2134⟩,⟨(R u121 Z2945 121),(R (R Z6725 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4102,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),(R Z4754 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),Z5416,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3194,(R (R Z6957 u6 6) u70 70),Z3194,Z3194⟩⟩,⟨⟨Z739,Z4258,Z739,Z739⟩,⟨Z1552,(R Z4869 u8 8),Z1552,Z1552⟩,⟨(R u108 Z2467 108),Z5567,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3333,Z7530,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),Z4470,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5133,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2788,(R (R Z6058 u6 6) u70 70),Z2788,Z2788⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z3982 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1328,Z4626,Z1328,Z1328⟩,⟨(R u108 Z2158 108),Z5320,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2978 121),Z6773,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4142,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1499 u85 85),(R Z4783 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2351 u38 38),Z5452,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3211,(R (R Z7004 u6 6) u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z783 16),Z4296,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1591 91),(R Z4902 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2544 52),Z5632,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3752,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z4518,Z1095,Z1095⟩,⟨(R u37 Z1970 37),Z5156,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2839 120),(R (R Z6094 u6 6) u70 70),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4018 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1365 27),Z4666,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2250 108),Z5361,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3094 108),(R (R Z6891 u6 6) u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z648,Z4182,Z648,Z648⟩,⟨Z1515,(R Z4803 u8 8),Z1515,Z1515⟩,⟨Z2389,Z5478,Z2389,Z2389⟩,⟨Z3265,Z7066,Z3265,Z3265⟩⟩,⟨⟨(R Z878 u85 85),Z4334,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1655 u80 80),Z4950,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2592,Z5751,Z2592,Z2592⟩,Z3471⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4556,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u120 (R u104 Z2047 104) 120),Z5191,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u57 Z2929 57),Z6364,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z497,Z4054,Z497,Z497⟩,⟨(R u91 Z1392 91),Z4706,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2266 108),Z5385,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3150 121),(R (R Z6916 u6 6) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4220,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1536,(R Z4840 u8 8),Z1536,Z1536⟩,⟨Z2429,Z5514,Z2429,Z2429⟩,⟨(R u120 Z3295 120),Z7254,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z921,Z4388,Z921,Z921⟩,⟨Z1752,Z5072,Z1752,Z1752⟩,⟨(R u52 Z2657 52),Z5787,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z4443,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1822,Z5097,Z1822,Z1822⟩,⟨(R Z2748 u85 85),Z5963,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z188,Z3879,Z188,Z188⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4598,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R Z2140 u44 44),Z5292,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2949 57),(R (R Z6730 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4114,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),(R Z4761 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),Z5426,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3198,(R (R Z6986 u6 6) u70 70),Z3198,Z3198⟩⟩,⟨⟨Z766,Z4270,Z766,Z766⟩,⟨(R u27 Z1560 27),(R Z4876 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u104 Z2475 104),Z5572,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3351,Z7688,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4480,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5139,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2797,(R (R Z6064 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z347,(R Z3990 u8 8),Z347,Z347⟩,⟨Z1344,Z4638,Z1344,Z1344⟩,⟨Z2170,Z5325,Z2170,Z2170⟩,⟨(R u121 Z2982 121),Z6800,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4150,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1503,(R Z4788 u8 8),Z1503,Z1503⟩,⟨Z2367,Z5458,Z2367,Z2367⟩,⟨Z3234,(R (R Z7022 u6 6) u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z790 16),Z4308,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1598 91),Z4906,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,Z5667,Z2560,Z2560⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1102 21),Z4528,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1974 37),Z5165,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2847,(R (R Z6100 u6 6) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z459,(R Z4026 u8 8),Z459,Z459⟩,⟨(R u91 Z1379 91),Z4674,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),Z5367,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3106 57),(R (R Z6898 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z666,Z4190,Z666,Z666⟩,⟨Z1519,(R Z4807 u8 8),Z1519,Z1519⟩,⟨Z2401,Z5485,Z2401,Z2401⟩,⟨Z3271,Z7144,Z3271,Z3271⟩⟩,⟨⟨Z898,Z4348,Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5020,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2632,Z5760,Z2632,Z2632⟩,Z3491⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3825,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1164 21),Z4564,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u120 (R u104 Z2057 104) 120),Z5201,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u121 Z2933 121),Z6590,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z503,Z4070,Z503,Z503⟩,⟨(R u27 Z1396 27),Z4726,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2270 108),Z5398,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3172,(R (R Z6923 u6 6) u70 70),Z3172,Z3172⟩⟩,⟨⟨Z704,Z4228,Z704,Z704⟩,⟨Z1540,(R Z4849 u8 8),Z1540,Z1540⟩,⟨Z2433,Z5535,Z2433,Z2433⟩,⟨(R u120 Z3301 120),Z7284,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z927,Z4398,Z927,Z927⟩,⟨Z1762,Z5076,Z1762,Z1762⟩,⟨(R u52 Z2667 52),Z5805,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z4450,Z985,Z985⟩,⟨(R u108 Z1846 108),Z5105,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6026,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z192,Z3883,Z192,Z192⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4610,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2145 108),Z5300,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),Z6750,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4122,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),(R Z4766 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2329,Z5436,Z2329,Z2329⟩,⟨Z3202,(R (R Z6991 u6 6) u70 70),Z3202,Z3202⟩⟩,⟨⟨(R Z772 u80 80),Z4278,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1570 27),(R Z4884 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),Z5578,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3357,Z7739,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4490,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z1897 101),Z5146,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2827 u56 56),(R (R Z6080 u6 6) u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z352,(R Z4000 u8 8),Z352,Z352⟩,⟨Z1351,Z4646,Z1351,Z1351⟩,⟨(R Z2194 u44 44),Z5333,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6854,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,⟨Z1507,(R Z4793 u8 8),Z1507,Z1507⟩,⟨(R Z2376 u102 102),Z5465,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3247,(R (R Z7028 u6 6) u70 70),Z3247,Z3247⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4318,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z4930,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2584,Z5715,Z2584,Z2584⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1110 24),Z4536,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5176,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6158,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z478,(R Z4038 u8 8),Z478,Z478⟩,⟨(R u91 Z1383 91),Z4686,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2258 108),Z5372,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3132 121),(R (R Z6903 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,Z4202,Z671,Z671⟩,⟨Z1528,(R Z4812 u8 8),Z1528,Z1528⟩,⟨Z2411,Z5492,Z2411,Z2411⟩,⟨Z3280,Z7185,Z3280,Z3280⟩⟩,⟨⟨Z908,Z4360,Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5044,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2644 u116 116),Z5771,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3519⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,⟨(R (R Z1196 u85 85) u88 88),Z4572,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5216,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),Z6710,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z507,Z4084,Z507,Z507⟩,⟨(R u27 Z1400 27),(R Z4735 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),Z5403,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3180,(R (R Z6930 u6 6) u70 70),Z3180,Z3180⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4236,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1544,(R Z4856 u8 8),Z1544,Z1544⟩,⟨(R u16 Z2439 16),Z5545,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3306,Z7352,Z3306,Z3306⟩⟩,⟨⟨Z932,Z4410,Z932,Z932⟩,⟨Z1786,Z5081,Z1786,Z1786⟩,⟨(R (R u52 Z2672 52) u56 56),Z5846,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32267 ok32267)
