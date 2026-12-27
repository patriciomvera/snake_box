import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s34639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 1117018065000661092) (lf 12953329823) (lf 12953329823)) (node (lf 11953940565910645915652) (lf 8855274923874838855732) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175112393) (lf 6936669404126758780942) (lf 16175112393) (lf 16175112393))) (node (node (lf 10268778629) (lf 3318163) (lf 10268778629) (lf 10268778629)) (node (lf 101716168319113) (lf 8265006119719660945432) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747535) (lf 1071955126732570632) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 846758102396534804) (lf 2056437) (lf 2056437))) (node (node (lf 6641530511650192507012) (lf 878294296783290396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 8855301932278463594524) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150809) (lf 936836691409895456) (lf 14430150809) (lf 14430150809)) (node (lf 2072701) (lf 882793496485330976) (lf 2072701) (lf 2072701))) (node (node (lf 4093911069) (lf 1080959575597277230) (lf 4093911069) (lf 4093911069)) (node (lf 103916399665325) (lf 8265006128515753967656) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612319) (lf 5682263782215928414216) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211529) (lf 1071978765695696990) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3195197) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 6420169582758764707864) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 9150593969139103825978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 7231862345302922264590) (lf 16846282987) (lf 16846282987))) (node (node (lf 1216014783430770703) (lf 3260781) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3154436111) (lf 8264852999531353325596) (lf 3154436111) (lf 3154436111)) (node (lf 16040714383) (lf 936847138313863182) (lf 16040714383) (lf 16040714383)) (node (lf 8389566565) (lf 6051252716781923729434) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 878294296917508126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 1008900885134966814) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 936838890433151012) (lf 16711753881) (lf 16711753881)) (node (lf 70927023595583) (lf 7305793448880598712356) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 18144022454287) (lf 900827140340645946) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808193998979228) (lf 1116988376643207214) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510223393) (lf 8191047997842755108872) (lf 6510223393) (lf 6510223393)) (lf 3326229))) (node (node (node (lf 1351813) (lf 3408201) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 9297870665461944008728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646791) (lf 8265096218100487585864) (lf 1646791) (lf 1646791)) (node (lf 140203907735787) (lf 882783600880680974) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 167130062766120) (lf 810742501396086812) (lf 167130062766120) (lf 167130062766120)) (node (lf 5839167571) (lf 936847138716516372) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 846761400931418138) (lf 991351) (lf 991351))) (node (node (lf 10268893321) (lf 878307491728326696) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 8412553054010376405022) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 135802303545404) (lf 14698569883) (lf 14698569883)) (node (lf 70927023808625) (lf 7674728343549600366652) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 87421577519247) (lf 954873085252239432) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 1117015864433901664) (lf 17114325179) (lf 17114325179)) (node (lf 7852564549) (lf 738665114269679624) (lf 7852564549) (lf 7852564549)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 11745419427) (lf 9297942723055982067736) (lf 11745419427) (lf 11745419427)) (node (lf 1679555) (lf 693629112828510216) (lf 1679555) (lf 1679555)) (node (lf 925807) (lf 7231844334202947633172) (lf 925807) (lf 925807))) (node (node (lf 29138736029701) (lf 878287699444989976) (lf 29138736029701) (lf 29138736029701)) (node (lf 93091568025198314593337380) (lf 8412526031313100505116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295802005) (lf 936833392875012122) (lf 14295802005) (lf 14295802005)) (node (lf 8523849851) (lf 7231862355198526914592) (lf 8523849851) (lf 8523849851))) (node (node (lf 10404369013426501156891) (lf 116561320181844) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004372998078618) (lf 9298275992726942973982) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 1071971072536854608) (lf 1826911) (lf 1826911)) (node (lf 116061638510497148659695680) (lf 891820486949388356) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 35736342749209) (lf 1144030866671910996) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624304800) (lf 9298113871936450363438) (lf 106115624304800) (lf 106115624304800)) (node (lf 13208400242012120989734) (lf 8781587002582412951560) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3326245)))) (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 123705863938201) (lf 1117019164512288870) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412634141899923931268) (lf 8265006135112823734324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369576617) (lf 8191048001141289992206) (lf 15369576617) (lf 15369576617))) (node (node (lf 7379454317793297612932) (lf 3539297) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 828755251310133384) (lf 8486529178191163850776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181903) (lf 806229005224329230) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 8781532965983954173972) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957683957892) (lf 878304192388087836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 9298122869240100470812) (lf 1515671) (lf 1515671)) (node (lf 16711868617) (lf 1112511164489383968) (lf 16711868617) (lf 16711868617)) (node (lf 8658067517) (lf 891800695740088352) (lf 8658067517) (lf 8658067517))) (node (node (lf 10805813403) (lf 1144021519413788718) (lf 10805813403) (lf 10805813403)) (node (lf 139101174472885) (lf 9150593959243499175976) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194654) (lf 7231790284410349322248) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326217))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 7379400274593406222360) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 9298185936127558189114) (lf 44535120453701) (lf 44535120453701)) (node (lf 24428544100) (lf 8781388847497343172622) (lf 24428544100) (lf 24428544100))) (node (node (lf 11745353871) (lf 3211631) (lf 11745353871) (lf 11745353871)) (node (lf 61027123585039) (lf 9297870667660967264284) (lf 61027123585039) (lf 61027123585039)) (node (lf 1513262256791076936) (lf 1112519959374577678) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852433461) (lf 8191075029336124031002) (lf 7852433461) (lf 7852433461))) (node (node (lf 31338296188949) (lf 900827138461597726) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543145) (lf 7379481342685233922078) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 882808893070671932) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 115457101795695841518534718) (lf 882795695508586532) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 34636831121423) (lf 1135014320964337722) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523358271) (lf 1135006073687605300) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 6936696422425988169736) (lf 15101321425) (lf 15101321425)) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 8264898033328603856920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 8855446078252865290324) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735759) (lf 891790800135438350) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 167133284139048) (lf 1008900885000749084) (lf 167133284139048) (lf 167133284139048)) (node (lf 14698586323) (lf 999880489123430420) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 882790197950447642) (lf 2040055) (lf 2040055))) (node (node (lf 101715094446217) (lf 1008913530189774888) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 9298023791147809767454) (lf 1531963) (lf 1531963)) (node (lf 8389353557) (lf 999906875724562483) (lf 8389353557) (lf 8389353557)) (node (lf 70927023743041) (lf 7674737350748855124028) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 122608365592731) (lf 1035937878545055816) (lf 122608365592731) (lf 122608365592731)) (node (lf 1581121) (lf 8855247898978539700270) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 8191201120230085984264) (lf 15369789637) (lf 15369789637)) (lf 3522847))) (node (node (node (lf 13355901063) (lf 3473751) (lf 13355901063) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 7896017195049270280216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794255) (lf 806234502379896840) (lf 1794255) (lf 1794255)) (node (lf 8657969233) (lf 8781370836397368541204) (lf 8657969233) (lf 8657969233))) (node (node (lf 83418980732527781374738436) (lf 878304192119652376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 7084387479601361141788) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 806234503990509600) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833403) (lf 8781388857392947822624) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983952629915) (lf 131954482970736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311931) (lf 7084333443002902364200) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 130853897240686) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162371) (lf 8781650085962545086532) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777241) (lf 1117010368419266646) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 9298167915131978907694) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1071931486695702536) (lf 16040911015) (lf 16040911015)) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3506487) (lf 548899) (lf 548899)) (node (lf 12953329817) (lf 1135039060579942512) (lf 12953329817) (lf 12953329817)) (node (lf 56630687899719) (lf 9150620987438333214772) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711753897) (lf 6936696425724523053070) (lf 16711753897) (lf 16711753897))) (node (node (lf 1679517) (lf 3408231) (lf 1679517) (lf 1679517)) (node (lf 19998916642) (lf 9298194924635115274264) (lf 19998916642) (lf 19998916642)) (node (lf 14027448519) (lf 1112477078420455438) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 8781541973183208931348) (lf 1859763) (lf 1859763))) (node (node (lf 5838725143) (lf 963877533110681628) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 9298194926834138529820) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 87969520574496) (lf 16711950549) (lf 16711950549)) (node (lf 16980590836) (lf 8781650066171335786528) (lf 16980590836) (lf 16980590836))) (node (node (lf 12684861595) (lf 954870335466537012) (lf 12684861595) (lf 12684861595)) (node (lf 103915996946589) (lf 9150620980841263448104) (lf 103915996946589) (lf 103915996946589)) (node (lf 1843297) (lf 8781316786604770230280) (lf 1843297) (lf 1843297)) (lf 3260687))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 8486204919017992585240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477224663142154248) (lf 8265042170506912530496) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1957999) (lf 7674692289463813898254) (lf 1957999) (lf 1957999))) (node (node (lf 1319055) (lf 3482023) (lf 1319055) (lf 1319055)) (node (lf 130854635823270) (lf 6862945485923151052828) (lf 130854635823270) (lf 130854635823270)) (node (lf 16174948559) (lf 806229005626982420) (lf 16174948559) (lf 16174948559)) (node (lf 16712114357) (lf 7305649328194964455450) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330428900450345598996) (lf 1026927928028200990) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639529) (lf 8264952079822667284510) (lf 8120639529) (lf 8120639529)) (node (lf 778331) (lf 936852084572684348) (lf 778331) (lf 778331)) (node (lf 1148555360443678910) (lf 891802894763343908) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 86441664369572614550798358) (lf 963877535526600768) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 1080969475228827712) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 8191075019440519381000) (lf 6913040483) (lf 6913040483)) (lf 3162395))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 783720903363379224) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 9150666047623862812768) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762366017710) (lf 8781650056275731136526) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 6641611578635998052380) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 806232304564568090) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 891797397205205018) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 1116999921246863400) (lf 12416458905) (lf 12416458905)) (node (lf 4228341787) (lf 8486511167091189219358) (lf 4228341787) (lf 4228341787)) (node (lf 6510256157) (lf 936857586157355078) (lf 6510256157) (lf 6510256157)) (node (lf 70926889590849) (lf 8781587031169715273788) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8191075032088930599054) (lf 1144024269602144328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8657575997) (lf 7379562416274619760686) (lf 8657575997) (lf 8657575997)) (node (lf 16443547813) (lf 8191237149027105013768) (lf 16443547813) (lf 16443547813)) (lf 3277089))) (node (node (node (lf 40134926082057) (lf 3195229) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541157) (lf 7822257240352062128152) (lf 3825541157) (lf 3825541157)) (node (lf 1925339) (lf 891787497708085256) (lf 1925339) (lf 1925339)) (node (lf 16175194321) (lf 7674584206371291693076) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980840616371656237060) (lf 1008913529116033048) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 8264979100320919928860) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134471) (lf 882793492458659872) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 7674692299359418548256) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888236565) (lf 878300895061114926) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738221977629) (lf 9371729708147047514152) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 6051171642093026263048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293443) (lf 8781587036667273412678) (lf 3293443) (lf 3293443))) (node (node (lf 10625756967207516225564) (lf 1035951072684589152) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1614019) (lf 9150666020136072118318) (lf 1614019) (lf 1614019)) (node (lf 16175128805) (lf 7231790287708884205582) (lf 16175128805) (lf 16175128805)) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773784) (lf 1144052856904466556) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117019166727536808) (lf 8191075022739054264334) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 43433863667727) (lf 3539303) (lf 43433863667727) (lf 43433863667727)) (node (lf 385063) (lf 6641539521041959993372) (lf 385063) (lf 385063)) (node (lf 16040714439) (lf 882803942785318926) (lf 16040714439) (lf 16040714439)) (node (lf 8389599349) (lf 936830094944108564) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893319) (lf 1080971123422527516) (lf 10268893319) (lf 10268893319)) (node (lf 2023591) (lf 8486258965512056012830) (lf 2023591) (lf 2023591)) (node (lf 16711852185) (lf 891811143516471332) (lf 16711852185) (lf 16711852185)) (node (lf 16980541628) (lf 7674692301558441803812) (lf 16980541628) (lf 16980541628))) (node (node (lf 12684861589) (lf 1116999922052169780) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401697964) (lf 864786797510000686) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 6936669400828223897608) (lf 70925010329681) (lf 70925010329681)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 6862900447727854010392) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 9298167925027583557696) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584177088541540398) (lf 7305793436785970806798) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1712265) (lf 3506547) (lf 1712265) (lf 1712265)) (node (lf 4362461225) (lf 8486258964412544385052) (lf 4362461225) (lf 4362461225)) (node (lf 15101206729) (lf 882803943187972116) (lf 15101206729) (lf 15101206729)) (node (lf 16443547861) (lf 738675009874329626) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954929301) (lf 1144021518340046878) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622745) (lf 9297969747952281223198) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 1071960077420576828) (lf 6376087579) (lf 6376087579)) (node (lf 70927023841401) (lf 8781650068370359042084) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 105014166282395) (lf 1080971125838446656) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575583) (lf 1135023665873649748) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 7305649318299359805448) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293467))) (node (node (node (lf 4764852231) (lf 3293521) (lf 4764852231) (lf 4764852231)) (node (lf 11342766243) (lf 7084333434206809341976) (lf 11342766243) (lf 11342766243)) (node (lf 745551) (lf 9298276032309361573990) (lf 745551) (lf 745551)) (node (lf 9372022478413690945710) (lf 7674539170375017906196) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466531) (lf 8486285986010308657180) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 882803943590625306) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693423836756623416) (lf 8781650062872800903194) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 32437673631771) (lf 107214464712756) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393243) (lf 8486529181489698734110) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567305452923551772) (lf 999913472794427443) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 70926621089889) (lf 1071960073998024764) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1318945) (lf 1035944475614822484) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 8855337970971087274030) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 8191246156226359771144) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 9740205152083657170950) (lf 3342685) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10920724715757726105608) (lf 8486340027006813945880) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679557) (lf 936847137911209992) (lf 1679557) (lf 1679557)) (node (lf 958547) (lf 7231970434992514236436) (lf 958547) (lf 958547))) (node (node (lf 99516071190661) (lf 1135014318682636312) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 9297996768450533867548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 891811143248035872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816699) (lf 7305793446681575456800) (lf 17114816699) (lf 17114816699))) (node (node (lf 1946378261) (lf 963877534318641198) (lf 1946378261) (lf 1946378261)) (node (lf 11658900736126696718364) (lf 9150395800859894513704) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 123710025162911) (lf 7674485120582419595272) (lf 123710025162911) (lf 123710025162911)) (node (lf 3514795) (lf 1071965571556163654) (lf 3514795) (lf 3514795))) (node (node (lf 10805829789) (lf 1135030264486920288) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 7896044232040197341236) (lf 1613893) (lf 1613893)) (node (lf 16175128777) (lf 8781316789903305113614) (lf 16175128777) (lf 16175128777)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 1135032463510175844) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 9150422829054728552500) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175112361) (lf 7231817309306648477710) (lf 16175112361) (lf 16175112361))) (node (node (lf 13490004101) (lf 3342687) (lf 13490004101) (lf 13490004101)) (node (lf 12416524453) (lf 9298023787849274884120) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 1112519958971924488) (lf 5436465167) (lf 5436465167)) (node (lf 2007267) (lf 7305793440084505690132) (lf 2007267) (lf 2007267))) (node (node (lf 7822122132367603810436) (lf 783712101566103580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 9298023790048298139676) (lf 1515699) (lf 1515699)) (node (lf 15101255881) (lf 1112503467907874848) (lf 15101255881) (lf 15101255881)) (node (lf 1024123) (lf 7674737335355692335136) (lf 1024123) (lf 1024123))) (node (node (lf 4093878293) (lf 1080971124630487086) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021037) (lf 8855337967672552390696) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 5903624711100845686792) (lf 140202699579551) (lf 140202699579551)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 6641530511643681980440) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 9298167921729048674362) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 137454927306978) (lf 7305649321597894688782) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 9961593105864873598982) (lf 3309933) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7449468943) (lf 8412426952121298173980) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 1112503466699915278) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 7231844337501482516506) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 878297595452440606) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 1026915283644481566) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227720) (lf 1112503468176310308) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 69827243532351) (lf 7674728330355460833316) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 52229017165851) (lf 1008913531397734458) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564735) (lf 1135002775152721966) (lf 1564735) (lf 1564735)) (node (lf 8657838113) (lf 8781343808202534502408) (lf 8657838113) (lf 8657838113)) (lf 3162391))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (node (lf 125906229436549) (lf 774711505085333528) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 8855392028460266979400) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735783) (lf 7674737325460087685134) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (node (lf 167133283991592) (lf 864785696924631068) (lf 167133283991592) (lf 167133283991592)) (node (lf 6107603027) (lf 936830094340128788) (lf 6107603027) (lf 6107603027)) (node (lf 1040503) (lf 7305793443383040573466) (lf 1040503) (lf 1040503))) (node (node (lf 88520954912905) (lf 900827139132686376) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416524441) (lf 8486340030305348829214) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 891820490371940420) (lf 16846119067) (lf 16846119067)) (node (lf 70927023808609) (lf 8191237177614407335996) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122606218076311) (lf 963880284506996808) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 1135030262943416416) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 7231970428395444469768) (lf 7852564517) (lf 7852564517)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 15503515811) (lf 9371729699350954491928) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 806229004821676040) (lf 1794253) (lf 1794253)) (node (lf 70926084202577) (lf 7305631310497920057364) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 46732801155093) (lf 94568201084952) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 8486313007608072929308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 1112503467505221658) (lf 16443416725) (lf 16443416725)) (node (lf 8389615707) (lf 7305649331493499338784) (lf 8389615707) (lf 8389615707))) (node (node (lf 10404369013426366930962) (lf 123158389948512) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1548349) (lf 1008900885806055464) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 114361222824016) (lf 69825498701911) (lf 69825498701911)) (node (lf 116061638510497148122693696) (lf 8191291225207982391364) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 53328528793625) (lf 1008923977362178134) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115624272032) (lf 8412724199592309817390) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911075) (lf 936823497874341896) (lf 16040911075) (lf 16040911075)) (lf 3375401)))) (node (node (node (node (lf 548871) (lf 3408183) (lf 548871) (lf 548871)) (node (lf 12953329821) (lf 1135033563021803622) (lf 12953329821) (lf 12953329821)) (node (lf 8412670172895966150788) (lf 9298122882434240004148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081609) (lf 8781343811501069385742) (lf 16712081609) (lf 16712081609))) (node (node (lf 1286277) (lf 3391845) (lf 1286277) (lf 1286277)) (node (lf 3959808035) (lf 9150611964845915668504) (lf 3959808035) (lf 3959808035)) (node (lf 7449862223) (lf 720654009127665678) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 882786899415564308) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 878307490923020316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 8486529180390187106332) (lf 1564851) (lf 1564851)) (node (lf 14430052505) (lf 1071944679626792992) (lf 14430052505) (lf 14430052505)) (node (lf 8658067517) (lf 8191291205416773091360) (lf 8658067517) (lf 8658067517))) (node (node (lf 103914654638235) (lf 878304193998700596) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557073053) (lf 9298167911833444024360) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161129118) (lf 7305577260705321746440) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 7895909108658213191704) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 9150620990736868098106) (lf 40136939708425) (lf 40136939708425)) (node (lf 24428642416) (lf 738668412804562958) (lf 24428642416) (lf 24428642416))) (node (node (lf 13892837519) (lf 3285391) (lf 13892837519) (lf 13892837519)) (node (lf 131403384938639) (lf 774711505353768988) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884099144) (lf 78073915924494) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16980582645) (lf 8781370839695903424538) (lf 16980582645) (lf 16980582645))) (node (node (lf 31338296188937) (lf 954870333990141982) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543129) (lf 7895990176750040891422) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 891816092325429308) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140204578824415) (lf 7674737337554715590692) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52229017165839) (lf 1144021520219095098) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341807) (lf 864793394579767354) (lf 4228341807) (lf 4228341807)) (node (lf 15101321377) (lf 7231844327605877866504) (lf 15101321377) (lf 15101321377)) (lf 3473689))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 8412471985918548705304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455598217) (lf 9150621006130030886998) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735727) (lf 8191291195521168441358) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1080958479038808092) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1071955127537877012) (lf 14295916691) (lf 14295916691)) (node (lf 2089207) (lf 7674737332057157451802) (lf 2089207) (lf 2089207))) (node (node (lf 10268876937) (lf 1026927928699289640) (lf 10268876937) (lf 10268876937)) (node (lf 4228358203) (lf 8265105202209998159902) (lf 4228358203) (lf 4228358203)) (node (lf 6107602973) (lf 999906881429028932) (lf 6107602973) (lf 6107602973)) (node (lf 70927023611969) (lf 8191246184813662093372) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122606218043535) (lf 1080973874818842696) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592289) (lf 7084387489496965791790) (lf 4362592289) (lf 4362592289)) (node (lf 15369789605) (lf 846751505326768136) (lf 15369789605) (lf 15369789605)) (lf 3178785))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 8412526029114077249560) (lf 1384489) (lf 1384489)) (node (lf 1925327) (lf 1112479277041090568) (lf 1925327) (lf 1925327)) (node (lf 1056881) (lf 720657312829931540) (lf 1056881) (lf 1056881))) (node (node (lf 83418980840616371656237074) (lf 878307490654584856) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101716973625493) (lf 7379535384781250838556) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 738678307805233184) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8255135803) (lf 738678308409212960) (lf 8255135803) (lf 8255135803))) (node (node (lf 981886983818403986) (lf 136352529481848) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504349) (lf 8264925063722461151272) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451359) (lf 5460875831733246869512) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195139) (lf 999906878006476868) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293657) (lf 1135024766928781398) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 8486529190285791756334) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 5682263785514463297550) (lf 15503777959) (lf 15503777959)) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15100813465) (lf 1144046259834699888) (lf 15100813465) (lf 15100813465)) (node (lf 56630687883271) (lf 8265006138411358617658) (lf 56630687883271) (lf 56630687883271)) (node (lf 1117024664420122824) (lf 7231844330904412749838) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1679533) (lf 3424615) (lf 1679533) (lf 1679533)) (node (lf 12684992677) (lf 6198817663272125448220) (lf 12684992677) (lf 12684992677)) (node (lf 14966989007) (lf 806234502782550030) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 891794098670321684) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 1008913529384468508) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564823) (lf 774711505487986718) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 98417029152800) (lf 15101239449) (lf 15101239449)) (node (lf 139105000128700) (lf 999887086797176864) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10805813397) (lf 1008913530995081268) (lf 10805813397) (lf 10805813397)) (node (lf 139100905971885) (lf 9298275998224501112872) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338129) (lf 666607520231620616) (lf 6510338129) (lf 6510338129)) (lf 3293455))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 9150287705672744402968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614661) (lf 9298059838636526469184) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574823) (lf 8191201123528620867598) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1712271) (lf 3391859) (lf 1712271) (lf 1712271)) (node (lf 130853629116558) (lf 7084306414808068325404) (lf 130853629116558) (lf 130853629116558)) (node (lf 132506252353741) (lf 806232304161914900) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980549861) (lf 7674584209669826576410) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 1080971123556745246) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 8412526032412612132894) (lf 8120639513) (lf 8120639513)) (node (lf 745555) (lf 1112503469786923068) (lf 745555) (lf 745555)) (node (lf 1148555360443547838) (lf 8191291207615796346916) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 86441664369572614550765582) (lf 1008913531800387648) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 1135012670757371968) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 8781370829800298774536) (lf 15504023779) (lf 15504023779)) (lf 3195163))) (node (node (node (lf 4764803079) (lf 3211601) (lf 4764803079) (lf 4764803079)) (node (lf 3154452519) (lf 864785696656195608) (lf 3154452519) (lf 3154452519)) (node (lf 1712329) (lf 9298240000213807661152) (lf 1712329) (lf 1712329)) (node (lf 8855513644349823500462) (lf 999877191192526862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417811) (lf 6862972507520915324956) (lf 417811) (lf 417811)) (node (lf 5704933445) (lf 1112477079225761818) (lf 5704933445) (lf 5704933445)) (node (lf 1693423836756623476) (lf 8191291202118238208026) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12416393353) (lf 1135014319756378152) (lf 12416393353) (lf 12416393353)) (node (lf 8254873627) (lf 8855446048566051340318) (lf 8254873627) (lf 8254873627)) (node (lf 8389402653) (lf 1112503470458011718) (lf 8389402653) (lf 8389402653)) (node (lf 70926889525345) (lf 936852085176664124) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 8191210140627843104918) (lf 963886881576763476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362543137) (lf 8412580084404233699374) (lf 4362543137) (lf 4362543137)) (node (lf 15369543845) (lf 8781532959386884407304) (lf 15369543845) (lf 15369543845)) (lf 3293473))) (node (node (node (lf 9740061028098481635332) (lf 3244381) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751766537) (lf 7896044216647034552344) (lf 2751766537) (lf 2751766537)) (node (lf 1053962173398220994) (lf 891811141637423112) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16175186128) (lf 8191093040436098662420) (lf 16175186128) (lf 16175186128))) (node (node (lf 117108257235091) (lf 1026927927625547800) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 8412553052910864777244) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038151) (lf 882803943993278496) (lf 14967038151) (lf 14967038151)) (node (lf 16980598971) (lf 8191201133424225517600) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477275) (lf 878307492130979886) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 6862999535715749363752) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195735) (lf 6936615357632695353352) (lf 123710025195735) (lf 123710025195735)) (node (lf 3318163) (lf 936857582734803014) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225560) (lf 1080987063388209219) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630403) (lf 9372026949020989390894) (lf 1630403) (lf 1630403)) (node (lf 16711999717) (lf 7305577264003856629774) (lf 16711999717) (lf 16711999717)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 5829873772398985314328) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 9150548933142830039098) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664419893416) (lf 8781370833098833657870) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1215997190170861574) (lf 3178861) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516143) (lf 6862900449926877265948) (lf 516143) (lf 516143)) (node (lf 13893165199) (lf 882783600276701198) (lf 13893165199) (lf 13893165199)) (node (lf 8121131109) (lf 8781650059574266019860) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 9150341752166807830558) (lf 2023575) (lf 2023575)) (node (lf 16711950537) (lf 1112497970618089508) (lf 16711950537) (lf 16711950537)) (node (lf 2089087) (lf 8191201135623248773156) (lf 2089087) (lf 2089087))) (node (node (lf 846764701413228692) (lf 1135014320561684532) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9298023808194401697948) (lf 954858790057574446) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 7231817306008113594376) (lf 53332689952801) (lf 53332689952801)) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 7822131139562495524888) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 9298239982621621616704) (lf 14027399367) (lf 14027399367)) (node (lf 13503521126143398363182) (lf 7674728318260832927758) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1712289) (lf 3539315) (lf 1712289) (lf 1712289)) (node (lf 7583686697) (lf 9150341751067296202780) (lf 7583686697) (lf 7583686697)) (node (lf 16174948553) (lf 891811142442729492) (lf 16174948553) (lf 16174948553)) (node (lf 16443547829) (lf 7231970438291049119770) (lf 16443547829) (lf 16443547829))) (node (node (lf 84122774184073) (lf 107213927809064) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 7084387480700872769566) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 103362683437107) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841393) (lf 999889285820432420) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 122606352326811) (lf 1116999922857476160) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114341567) (lf 1008923975818674262) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069)) (lf 3326235))) (node (node (node (lf 9597689991) (lf 3342673) (lf 9597689991) (lf 9597689991)) (node (lf 11745435815) (lf 8264925054926368129048) (lf 11745435815) (lf 11745435815)) (node (lf 745539) (lf 806222407751811080) (lf 745539) (lf 745539)) (node (lf 1974385) (lf 8191048004439824875540) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 3211649) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466515) (lf 6862999529118679597084) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 891811142845382682) (lf 14295916741) (lf 14295916741)) (node (lf 2040053) (lf 999883788262293530) (lf 2040053) (lf 2040053))) (node (node (lf 50029859676187) (lf 107214867365946) (lf 50029859676187) (lf 50029859676187)) (node (lf 855787295844221082) (lf 9150611968144450551838) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1567320846489042972) (lf 999913478498795600) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 70926621089857) (lf 7674737355146901635140) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 18144022470681) (lf 1080980471888609364) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194305118368) (lf 9371846805035894243374) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400242012121219142) (lf 8781541966586139164680) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227941))) (node (node (node (lf 9740205152083657170948) (lf 3162463) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 92919941079177) (lf 9150422813661565763608) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 1112503466297262088) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 7305757411287486660628) (lf 1007699) (lf 1007699))) (node (node (lf 117108257235077) (lf 1144021517937393688) (lf 117108257235077) (lf 117108257235077)) (node (lf 466967) (lf 7379562406379015110684) (lf 466967) (lf 466967)) (node (lf 15101255893) (lf 1112497970349654048) (lf 15101255893) (lf 15101255893)) (node (lf 16846250171) (lf 7674728328156437577760) (lf 16846250171) (lf 16846250171))) (node (node (lf 4093878299) (lf 1008901980485607470) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187765) (lf 8412553059507934543912) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862863) (lf 8190993954647226564616) (lf 140202833862863) (lf 140202833862863)) (node (lf 3547567) (lf 8781650092559614853200) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910173) (lf 1144037463741677664) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 8264979113515059462196) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128745) (lf 666610818766503950) (lf 16175128745) (lf 16175128745)) (lf 3326257))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 1144039662764933220) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167502018) (lf 9297996781644673400884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711983305) (lf 7305604285601620901902) (lf 16711983305) (lf 16711983305))) (node (node (lf 11342651529) (lf 3490145) (lf 11342651529) (lf 11342651529)) (node (lf 11342749833) (lf 9298122867041077215256) (lf 11342749833) (lf 11342749833)) (node (lf 6375989319) (lf 98415418540040) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 7674728321559367811092) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309074) (lf 878297595318222876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 8855337961075482624028) (lf 1564857) (lf 1564857)) (node (lf 16711950551) (lf 999887084515123232) (lf 16711950551) (lf 16711950551)) (node (lf 8389615677) (lf 8191246169420499304480) (lf 8389615677) (lf 8389615677))) (node (node (lf 10478020867438799962132) (lf 1116999921649516590) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115557138605) (lf 8486511172588747358248) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194702) (lf 6051198663690790535176) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3309885) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 6862891440528599253016) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 8486529196882861523002) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533797) (lf 7674584203072756809742) (lf 8389533797) (lf 8389533797))) (node (node (lf 10671480967) (lf 3342701) (lf 10671480967) (lf 10671480967)) (node (lf 3154436111) (lf 8486213928416270598172) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412361) (lf 999897533097164814) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564565) (lf 7305631313796454940698) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143619768329) (lf 878304192522305566) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639449) (lf 1080958479173025822) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 1071955128611618852) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 115457138711704186634747966) (lf 8191237164420267802660) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 18144022421519) (lf 1080971125435793466) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592315) (lf 837768498280611892) (lf 4362592315) (lf 4362592315)) (node (lf 70925010214945) (lf 693629117995892744) (lf 70925010214945) (lf 70925010214945)) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 6641584554839210524696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512009) (lf 8486511190180933402696) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058063) (lf 8191246159524894654478) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 167133284139054) (lf 900814493943660572) (lf 167133284139054) (lf 167133284139054)) (node (lf 102157552558725185994768402) (lf 1112503467102568468) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974951) (lf 7674728324857902694426) (lf 974951) (lf 974951))) (node (node (lf 101715631349909) (lf 954870334661230632) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622825) (lf 9150422816960100646942) (lf 16711622825) (lf 16711622825)) (node (lf 6510305365) (lf 936856486645727300) (lf 6510305365) (lf 6510305365)) (node (lf 70927023808577) (lf 8781532987974186729532) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 1144037462198173792) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 7305757404690416893960) (lf 6778560549) (lf 6778560549)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 11745419399) (lf 6862999526919656341528) (lf 11745419399) (lf 11745419399)) (node (lf 1925325) (lf 806232303356608520) (lf 1925325) (lf 1925325)) (node (lf 8657969263) (lf 7674566191972782178324) (lf 8657969263) (lf 8657969263))) (node (node (lf 46732801187861) (lf 878297595049787416) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568007182266614972436) (lf 9150395794262824747036) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098995421161226388) (lf 1112519960179884058) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615675) (lf 7674584212968361459744) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402579759250) (lf 125357413204068) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026805) (lf 6641611585233067819048) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 122057804218462) (lf 53332690001951) (lf 53332690001951)) (node (lf 116061638510494949099438144) (lf 8781587035567761784900) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 53330676293663) (lf 1026938375871692886) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115490054304) (lf 8855446057362144362542) (lf 106115490054304) (lf 106115490054304)) (node (lf 15504007367) (lf 8781650052977196253192) (lf 15504007367) (lf 15504007367)) (lf 3457321)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 1144040762276560998) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 8855446060660679245876) (lf 1630279) (lf 1630279)) (node (lf 16712081577) (lf 693632416530776078) (lf 16712081577) (lf 16712081577))) (node (node (lf 1417349) (lf 3457381) (lf 1417349) (lf 1417349)) (node (lf 19998818338) (lf 9298185917435860516888) (lf 19998818338) (lf 19998818338)) (node (lf 6375989263) (lf 806232303759261710) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 7674737328758622568468) (lf 2056403) (lf 2056403))) (node (node (lf 2080579607) (lf 900827138327379996) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 9298185919634883772444) (lf 1466535) (lf 1466535)) (node (lf 16711868569) (lf 1071955128343183392) (lf 16711868569) (lf 16711868569)) (node (lf 1024117) (lf 8781587015776552484896) (lf 1024117) (lf 1024117))) (node (node (lf 10537361557) (lf 878307492533633076) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472877) (lf 9371954888128416448552) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918370892693662) (lf 7674512142180183867400) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3211535))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 8264843990133075312664) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453641) (lf 9298194943326812946490) (lf 44535120453641) (lf 44535120453641)) (node (lf 24428642404) (lf 7231970431693979353102) (lf 24428642404) (lf 24428642404))) (node (node (lf 927837191354310790) (lf 3309935) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131404458745999) (lf 6420223628153316507676) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756686) (lf 98415821193230) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712114405) (lf 720660611364814874) (lf 16712114405) (lf 16712114405))) (node (node (lf 84626873552489231146975240) (lf 963877533244899358) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120705081) (lf 6862999530218191224862) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 936852081955274803) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 140203773386943) (lf 8191246171619522560036) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52228882915343) (lf 900827140743299136) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 1135009372222488634) (lf 4228341791) (lf 4228341791)) (node (lf 15101206689) (lf 7305631303900850290696) (lf 15101206689) (lf 15101206689)) (lf 3490073))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 8486258962213521129496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646789) (lf 8855464099248444571744) (lf 1646789) (lf 1646789)) (node (lf 140203773452463) (lf 8781587005880947834894) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 1116987276057837596) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 1112519959777230868) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 8191246166121964421146) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 1035935127954047016) (lf 12416393365) (lf 12416393365)) (node (lf 4094124059) (lf 9298122870339612098590) (lf 4094124059) (lf 4094124059)) (node (lf 8389353501) (lf 1071964475467087940) (lf 8389353501) (lf 8389353501)) (node (lf 70926889590897) (lf 891816088902877244) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 122608365592719) (lf 1117002671837872200) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575999) (lf 8412553062806469427246) (lf 8657575999) (lf 8657575999)) (node (lf 125909316706469) (lf 7305793433487435923464) (lf 125909316706469) (lf 125909316706469)) (lf 3211553))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 8486313005409049673752) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794243) (lf 846775145363636232) (lf 1794243) (lf 1794243)) (node (lf 925777) (lf 7231862348601457147924) (lf 925777) (lf 925777))) (node (node (lf 83418980840614172431630340) (lf 900827138058944536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 7822257242551085383708) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248573974) (lf 846764694902824992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114833147) (lf 7231970441589584003104) (lf 17114833147) (lf 17114833147))) (node (node (lf 981886983952621714) (lf 138551552737404) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 8855220874082240544808) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 5682236760618164142088) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227907) (lf 1071964472044535876) (lf 3227907) (lf 3227907))) (node (node (lf 10625612834976808796184) (lf 1144031966183538774) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 680003) (lf 9150620984139798331438) (lf 680003) (lf 680003)) (node (lf 131407143297191) (lf 5903624714399380570126) (lf 131407143297191) (lf 131407143297191)) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 1135043458626453624) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217821735768226848834) (lf 8412616119798322495546) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664420122792) (lf 7305631307199385174030) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 112161730035844) (lf 3457383) (lf 112161730035844) (lf 112161730035844)) (node (lf 12617883812) (lf 774706007795548188) (lf 12617883812) (lf 12617883812)) (node (lf 16040730831) (lf 1112479277443743758) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 8191291198819703324692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893331) (lf 1026927927893983260) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 6641584558137745408030) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 87969521131552) (lf 16711852233) (lf 16711852233)) (node (lf 16980590780) (lf 1071944680835235872) (lf 16980590780) (lf 16980590780))) (node (node (lf 103914654638229) (lf 1026927929504596020) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905971869) (lf 9372080988917983051816) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838175) (lf 5903651732698609958920) (lf 8657838175) (lf 8657838175)) (lf 3326223))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927599102173188) (lf 9297861658262689251352) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13490512069) (lf 9298113881832055013440) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 8781496933888400261134) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805698697) (lf 3424627) (lf 10805698697) (lf 10805698697)) (node (lf 130854635823246) (lf 8264898035527627112476) (lf 130854635823246) (lf 130854635823246)) (node (lf 16174948557) (lf 806234503185203220) (lf 16174948557) (lf 16174948557)) (node (lf 16980549845) (lf 8191093043734633545754) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330428900450345598984) (lf 1116999920575774750) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526453) (lf 8486313008707584557086) (lf 12953526453) (lf 12953526453)) (node (lf 1007707) (lf 999902483382517820) (lf 1007707) (lf 1007707)) (node (lf 1148553160883421374) (lf 8781587017975575740452) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521357615255) (lf 1026927930309902400) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575611) (lf 1008922876307046484) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 720650715760164872) (lf 15772459235) (lf 15772459235)) (lf 3244315))) (node (node (node (lf 1543626759) (lf 3244369) (lf 1543626759) (lf 1543626759)) (node (lf 6912548903) (lf 1008900884732313624) (lf 6912548903) (lf 6912548903)) (node (lf 1646729) (lf 9372026976508780085344) (lf 1646729) (lf 1646729)) (node (lf 9372026984762365821102) (lf 1071934785230585870) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 7084333436405832597532) (lf 1482931) (lf 1482931)) (node (lf 7852433477) (lf 806234503587856410) (lf 7852433477) (lf 7852433477)) (node (lf 13872528070710259515448) (lf 8781587012478017601562) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6789122479188201341064) (lf 1144021519011135528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 9150593953745941037086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389304349) (lf 1112519963132674118) (lf 8389304349) (lf 8389304349)) (node (lf 70926889525313) (lf 8781650081564498575420) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8191210140627843104910) (lf 1008922877850550356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8657575969) (lf 9298023799943902789678) (lf 8657575969) (lf 8657575969)) (node (lf 134705543946405) (lf 882780302345797640) (lf 134705543946405) (lf 134705543946405)) (lf 3326241))) (node (node (node (lf 9740205143286557491204) (lf 3277149) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31338833158153) (lf 8264979098121896673304) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027432133) (lf 891787500996575240) (lf 14027432133) (lf 14027432133)) (node (lf 1007733) (lf 8781388850795878055956) (lf 1007733) (lf 1007733))) (node (node (lf 99516339658901) (lf 1080971123154092056) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 8486340029205837201436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 882793495881351200) (lf 14967038103) (lf 14967038103)) (node (lf 17114816747) (lf 8781496943784004911136) (lf 17114816747) (lf 17114816747))) (node (node (lf 2214830107) (lf 900827139535339566) (lf 2214830107) (lf 2214830107)) (node (lf 68723570810909) (lf 7084360464600666636328) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862875) (lf 7231763262812585050120) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326211) (lf 8781650087062056714310) (lf 3326211) (lf 3326211))) (node (node (lf 10625756967207516209176) (lf 1080987068958376032) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1728707) (lf 7379535397975390371892) (lf 1728707) (lf 1728707)) (node (lf 15504023721) (lf 7674512145478718750734) (lf 15504023721) (lf 15504023721)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 6198808653873847435288) (lf 303139) (lf 303139)) (node (lf 8486466157489772093634) (lf 8486511182484352008250) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664285675688) (lf 720654014295048206) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1216014782356905990) (lf 3195245) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 385039) (lf 7084261378811794538524) (lf 385039) (lf 385039)) (node (lf 16040845519) (lf 891811142040076302) (lf 16040845519) (lf 16040845519)) (node (lf 8121131093) (lf 999880489727410196) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 1135014318951071772) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 783720903766032414) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 936838887815667748) (lf 15101141145) (lf 15101141145)) (node (lf 70927023726687) (lf 8781496945983028166692) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1302559) (lf 1144021519816441908) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401632412) (lf 1008901985586118702) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 7305604282303086018568) (lf 70925010329633) (lf 70925010329633)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 8264852997332330070040) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 9298276011418640646208) (lf 14027399367) (lf 14027399367)) (node (lf 13503584177088541343790) (lf 8191237152325639897102) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14027071625) (lf 3252619) (lf 14027071625) (lf 14027071625)) (node (lf 7583834159) (lf 9297915703657241051164) (lf 7583834159) (lf 7583834159)) (node (lf 16175079633) (lf 1112497969544347668) (lf 16175079633) (lf 16175079633)) (node (lf 16443416757) (lf 7305757414586021543962) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893333) (lf 878297596123529256) (lf 10268893333) (lf 10268893333)) (node (lf 12953526441) (lf 7379535385880762466334) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 103366106546236) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841377) (lf 1071946879858491428) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606352326799) (lf 1135014321366990912) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 1144031964640034902) (lf 12819325103) (lf 12819325103)) (node (lf 6778806341) (lf 8191093033839028895752) (lf 6778806341) (lf 6778806341)) (lf 3375389))) (node (node (node (lf 10134560903) (lf 3162451) (lf 10134560903) (lf 10134560903)) (node (lf 11342766215) (lf 8412499007516312977432) (lf 11342766215) (lf 11342766215)) (node (lf 181425459019842) (lf 806225706286743560) (lf 181425459019842) (lf 181425459019842)) (node (lf 8657969263) (lf 8781343814799604269076) (lf 8657969263) (lf 8657969263))) (node (node (lf 29139004497941) (lf 3277185) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 936833390257528858) (lf 14295916693) (lf 14295916693)) (node (lf 2039993) (lf 1071941382300352538) (lf 2039993) (lf 2039993))) (node (node (lf 50031738724379) (lf 107215270019136) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 9150620975343705309214) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1567320846086340636) (lf 999913474472263760) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 70926620958785) (lf 8191246189211708604484) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 35736342749213) (lf 1117009268907638868) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624304824) (lf 8265096203806836424750) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012121219110) (lf 891787501600555016) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260709))) (node (node (node (lf 10268778631) (lf 3211615) (lf 10268778631) (lf 10268778631)) (node (lf 11342766245) (lf 9297996766251510611992) (lf 11342766245) (lf 11342766245)) (node (lf 5436465223) (lf 999873890375589896) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7674692292762348781588) (lf 811091) (lf 811091))) (node (node (lf 117110136316053) (lf 711654507528044572) (lf 117110136316053) (lf 117110136316053)) (node (lf 417831) (lf 7822284264148849655836) (lf 417831) (lf 417831)) (node (lf 14430150857) (lf 936836688792412192) (lf 14430150857) (lf 14430150857)) (node (lf 16846119099) (lf 8191237162221244547104) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477269) (lf 1008913530592428078) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187757) (lf 8486340035802906968104) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862815) (lf 8781289765007005958152) (lf 140202833862815) (lf 140202833862815)) (node (lf 3383707) (lf 999913475076243536) (lf 3383707) (lf 3383707))) (node (node (lf 10805829785) (lf 1035953271707844708) (lf 10805829785) (lf 10805829785)) (node (lf 11953868501719538221060) (lf 8412553066105004310580) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16711999657) (lf 5903651735997144842254) (lf 16711999657) (lf 16711999657)) (lf 3375413))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 1080990367493259366) (lf 10805813401) (lf 10805813401)) (node (lf 7822338331541218279556) (lf 7822284277342989189172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983273) (lf 7674539167076483022862) (lf 16711983273) (lf 16711983273))) (node (node (lf 13490135177) (lf 3514795) (lf 13490135177) (lf 13490135177)) (node (lf 12416524425) (lf 8412724187497681911832) (lf 12416524425) (lf 12416524425)) (node (lf 7449731143) (lf 806225706689396750) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 8191237155624174780436) (lf 2056439) (lf 2056439))) (node (node (lf 7822230218758660702340) (lf 878300893853155356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 8486466129995403804700) (lf 1515687) (lf 1515687)) (node (lf 15101255833) (lf 999897534305124384) (lf 15101255833) (lf 15101255833)) (node (lf 1056893) (lf 8781541979780278698016) (lf 1056893) (lf 1056893))) (node (node (lf 88521223397525) (lf 1135014320159031342) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557138589) (lf 8855446054063609479208) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265145767599913156766) (lf 6936642379230459625480) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293449))) (node (node (node (lf 1597603) (lf 3326269) (lf 1597603) (lf 1597603)) (node (lf 1017911383462019235) (lf 7084252369413516525592) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646665) (lf 9150611983537613340730) (lf 1646665) (lf 1646665)) (node (lf 200119438671972) (lf 8191093037137563779086) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 11745222791) (lf 3162479) (lf 11745222791) (lf 11745222791)) (node (lf 7449468943) (lf 9150296715071022415900) (lf 7449468943) (lf 7449468943)) (node (lf 12396716473473078771784) (lf 1071955127135223822) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852564533) (lf 7674566195271317061658) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143619751945) (lf 878307491057238046) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639541) (lf 1144008873956327454) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 98417297588260) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 115457138711704186634616894) (lf 8781532974780047196196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52229017165847) (lf 1116999922454822970) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592287) (lf 864790096044884020) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450596896) (lf 6051252706886319079432) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 6862945483724127797272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399365) (lf 9298239987019668127816) (lf 14027399365) (lf 14027399365)) (node (lf 132507192058031) (lf 8781541969884674048014) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570256915) (lf 3473785) (lf 5570256915) (lf 5570256915)) (node (lf 1369155863667130408) (lf 954857689472204828) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14430150867) (lf 999880487445356564) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 8781532969282489057306) (lf 974935) (lf 974935))) (node (node (lf 10805780629) (lf 963877533915988008) (lf 10805780629) (lf 10805780629)) (node (lf 16711622809) (lf 9297996769550045495326) (lf 16711622809) (lf 16711622809)) (node (lf 8389402715) (lf 1112503470323793988) (lf 8389402715) (lf 8389402715)) (node (lf 70927023743073) (lf 882808889648119868) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 122606218076303) (lf 1026930679290298440) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 8486313017503677579310) (lf 17114325151) (lf 17114325151)) (node (lf 13134604253569890156580) (lf 7674692286165279014920) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 15503581351) (lf 7084360455804573614104) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 1112477078017802248) (lf 1695939) (lf 1695939)) (node (lf 7584211025) (lf 8191075026037589147668) (lf 7584211025) (lf 7584211025))) (node (node (lf 83417800140907063963435012) (lf 878300893584719896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 9297969746852769595420) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 738678303241830432) (lf 1761367) (lf 1761367)) (node (lf 8523833435) (lf 8191093047033168429088) (lf 8523833435) (lf 8523833435))) (node (node (lf 981871590655615122) (lf 131952938975299) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026781) (lf 6862972514117985091624) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701903) (lf 135804585246814) (lf 69825498701903) (lf 69825498701903)) (node (lf 116061638501487749844697152) (lf 936856483223175236) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 35736342732825) (lf 1080981571400237142) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 9150593962542034059310) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 999873892657643528) (lf 16040911047) (lf 16040911047)) (lf 3162411)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 1117024662070427760) (lf 123708011454621) (lf 123708011454621)) (node (lf 43435608825863) (lf 9298167918430513791028) (lf 43435608825863) (lf 43435608825863)) (node (lf 16174882985) (lf 6051252710184853962766) (lf 16174882985) (lf 16174882985))) (node (node (lf 1417373) (lf 3359079) (lf 1417373) (lf 1417373)) (node (lf 19998916654) (lf 9150620972045170425880) (lf 19998916654) (lf 19998916654)) (node (lf 7449731087) (lf 720654013691068430) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 8191246162823429537812) (lf 2056371) (lf 2056371))) (node (node (lf 5838675991) (lf 954870333855924252) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 9150620974244193681436) (lf 1466519) (lf 1466519)) (node (lf 15101239497) (lf 1071944680231256096) (lf 15101239497) (lf 15101239497)) (node (lf 1024061) (lf 936836692013875232) (lf 1024061) (lf 1024061))) (node (node (lf 103914386186389) (lf 900827139937992756) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 8486529186987256873000) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371950412022486253726) (lf 8191020976244990836744) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 8412417942723020161048) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535120437257) (lf 9298276008120105762874) (lf 44535120437257) (lf 44535120437257)) (node (lf 200119438671972) (lf 7305757407988951777294) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 1171593) (lf 3342703) (lf 1171593) (lf 1171593)) (node (lf 104465350049934) (lf 6641584557038233780252) (lf 104465350049934) (lf 104465350049934)) (node (lf 1513271053890756680) (lf 135799216537614) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16712114389) (lf 7231862351899992031258) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330320810210796666888) (lf 1008913529518686238) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825541145) (lf 7084360459103108497438) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 936852088599216188) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678942) (lf 8781541981979301953572) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86440483642843358226989070) (lf 954870336271843392) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341883) (lf 954868685662224448) (lf 8523341883) (lf 8523341883)) (node (lf 123709957996704) (lf 7674566185375712411656) (lf 123709957996704) (lf 123709957996704)) (lf 3522841))) (node (node (node (lf 1543577607) (lf 3342667) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113757855876) (lf 9150341748868272947224) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490495625) (lf 9150621011627589025888) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762366017742) (lf 936826796409225230) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 1135001674567352348) (lf 483379) (lf 483379)) (node (lf 8043744303020015894674) (lf 720660606197432346) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 8781541976481743814682) (lf 2023639) (lf 2023639))) (node (node (lf 10805780617) (lf 1080971124227833896) (lf 10805780617) (lf 10805780617)) (node (lf 8254890043) (lf 8412724190796216795166) (lf 8254890043) (lf 8254890043)) (node (lf 8389402709) (lf 107764153057348) (lf 8389402709) (lf 8389402709)) (node (lf 70926889590881) (lf 8191291220809935880252) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 7010483411371519295630) (lf 1135017070347386952) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362575905) (lf 9150422825756193669166) (lf 4362575905) (lf 4362575905)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845)) (lf 3244321))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 9150395792063801491480) (lf 2751782921) (lf 2751782921)) (node (lf 1925315) (lf 882803942382665736) (lf 1925315) (lf 1925315)) (node (lf 8657969233) (lf 7305649324896429572116) (lf 8657969233) (lf 8657969233))) (node (node (lf 83418980840616371454885892) (lf 954870333587488792) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 7896044218846057807900) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038163) (lf 846775146974248992) (lf 14967038163) (lf 14967038163)) (node (lf 16980599019) (lf 7305757417884556427296) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 139651064365182) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 9150368779262130241576) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 5903597689503081414664) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3260675) (lf 8191291226307494019142) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164884652056) (lf 1026943873429831776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 811075) (lf 9298194936729743179822) (lf 811075) (lf 811075)) (node (lf 9076870067985174806694) (lf 6051198666989325418510) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 1144050657881211000) (lf 15101075617) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 8486403096093294919738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080990369708572840) (lf 7674566188674247294990) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1171471) (lf 3506535) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 6420178592157042720796) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 846775145766289422) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 8781587009179482718228) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 1035935127148740636) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 6862945487022662680606) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 882803944261713956) (lf 14295834777) (lf 14295834777)) (node (lf 139105000128700) (lf 7305757420083579682852) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12684894365) (lf 1080971125033140276) (lf 12684894365) (lf 12684894365)) (node (lf 139100905906333) (lf 810743601981456430) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510338081) (lf 6051225685288554807304) (lf 6510338081) (lf 6510338081)) (lf 3178773))) (node (node (node (lf 1122437) (lf 3260741) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 6198817661073102192664) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 9298122889031309770816) (lf 13490512069) (lf 13490512069)) (node (lf 13503584177088541540430) (lf 846754803861651470) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1319049) (lf 3473779) (lf 1319049) (lf 1319049)) (node (lf 1071961176664227982) (lf 8412471988117571960860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353737) (lf 846775146168942612) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980549813) (lf 8781388854094412939290) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345582600) (lf 1135014319085289502) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416622761) (lf 9150395795362336374814) (lf 12416622761) (lf 12416622761)) (node (lf 745499) (lf 1112511166368432188) (lf 745499) (lf 745499)) (node (lf 9408965512754617893054) (lf 936838891037130788) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521357615247) (lf 1035935129564659776) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575599) (lf 1080980470345105492) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 7231862342004387381256) (lf 15504007331) (lf 15504007331)) (lf 3277083))) (node (node (node (lf 2617368583) (lf 3260753) (lf 2617368583) (lf 2617368583)) (node (lf 6912598055) (lf 6862972505321892069400) (lf 6912598055) (lf 6912598055)) (node (lf 647235) (lf 9150621013826612281444) (lf 647235) (lf 647235)) (node (lf 9372026984762097385646) (lf 7231817312605183361044) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 29138736029715) (lf 3408255) (lf 29138736029715) (lf 29138736029715)) (node (lf 1532083) (lf 7895990175650529263644) (lf 1532083) (lf 1532083)) (node (lf 5704818709) (lf 846761400327438362) (lf 5704818709) (lf 5704818709)) (node (lf 1693419988264583224) (lf 936833393478991898) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1269787) (lf 107214062059566) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 9298167906335885885470) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846489043028) (lf 135802974634054) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 70926889394241) (lf 999902479959965756) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8191210140627843072142) (lf 1026937276360065108) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268288241696) (lf 8265042160611307880494) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1099004218327990436) (lf 7674737322161552801800) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178789))) (node (node (node (lf 9740205152082650513412) (lf 3293533) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825541129) (lf 8412553050711841521688) (lf 3825541129) (lf 3825541129)) (node (lf 1712333) (lf 1112497968739041288) (lf 1712333) (lf 1712333)) (node (lf 958563) (lf 738671711339446292) (lf 958563) (lf 958563))) (node (node (lf 117108525703317) (lf 1116999920173121560) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 9150422815860589019164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430036119) (lf 891800691847618592) (lf 14430036119) (lf 14430036119)) (node (lf 17114816731) (lf 846764699466301472) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537051025429) (lf 954870335063883822) (lf 33537051025429) (lf 33537051025429)) (node (lf 11658900736126696767516) (lf 8486313014205142695976) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 140202833862871) (lf 7305550239107557474312) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 999907977518104646) (lf 3416479) (lf 3416479))) (node (node (lf 88521357631641) (lf 1117015865977405536) (lf 88521357631641) (lf 88521357631641)) (node (lf 1859779) (lf 7822257255745224917044) (lf 1859779) (lf 1859779)) (node (lf 16712081639) (lf 8191020979543525720078) (lf 16712081639) (lf 16712081639)) (lf 3260721)))) (node (node (node (node (lf 1335431) (lf 3178813) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 774704908015468568) (lf 6644080675) (lf 6644080675)) (node (lf 7896134315035445444742) (lf 8855446063959214129210) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 6936714440123032567822) (lf 16040943843) (lf 16040943843))) (node (node (lf 1216014783430647814) (lf 3244397) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 909359) (lf 7895918118056491204636) (lf 909359) (lf 909359)) (node (lf 14966972559) (lf 1112497969141694478) (lf 14966972559) (lf 14966972559)) (node (lf 8121131061) (lf 1071938083765469204) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 1144021518205829148) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 963864888861179934) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 936847139790258212) (lf 16711950489) (lf 16711950489)) (node (lf 70927023726655) (lf 846766898489557028) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 18144022454295) (lf 878307492936286266) (lf 18144022454295) (lf 18144022454295)) (node (lf 9298010295745849426076) (lf 1080959579624177710) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838161) (lf 7674539163777948139528) (lf 8657838161) (lf 8657838161)) (lf 3293461))) (node (node (node (lf 1220741) (lf 3227975) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 8412426949922274918424) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 9372081002112122585152) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538181550126) (lf 8781532962685419290638) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 114359947870344) (lf 3375481) (lf 114359947870344) (lf 114359947870344)) (node (lf 7583834153) (lf 783720903631814684) (lf 7583834153) (lf 7583834153)) (node (lf 8855446076609906966728) (lf 936830091722645524) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9298276040562678857908) (lf 7674692296060883664922) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10805780631) (lf 878300894658461736) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 8264979101420431556638) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 103362683920444) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841345) (lf 7305793462074738245692) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122608365609119) (lf 1144021520621748288) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 1026943871886327904) (lf 12819325087) (lf 12819325087)) (node (lf 6778806309) (lf 8781388844198808289288) (lf 6778806309) (lf 6778806309)) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 15503532199) (lf 9150368770466037219352) (lf 15503532199) (lf 15503532199)) (node (lf 1695949) (lf 1112470480947937288) (lf 1695949) (lf 1695949)) (node (lf 7584211025) (lf 693635715065659412) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190542357) (lf 3309953) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661720085) (lf 7896017197248293535772) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416773) (lf 936847139119169562) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 6936714450018637217824) (lf 2056315) (lf 2056315))) (node (node (lf 10404368998033204142098) (lf 109964250415176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126003273486450842) (lf 9298194927933650157598) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1567320846488993820) (lf 1112511167710609488) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 70926084087873) (lf 8781541999571487998020) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 53328528793629) (lf 1135023667417153620) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194305118368) (lf 8855392014166615818286) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400238163494748198) (lf 8191291192222633558024) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309861))) (node (node (node (lf 13490004103) (lf 3277151) (lf 13490004103) (lf 13490004103)) (node (lf 11342766217) (lf 7822284261949826400280) (lf 11342766217) (lf 11342766217)) (node (lf 6376005711) (lf 999897532694511624) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 8191201126827155750932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136348821) (lf 878288799225069596) (lf 117110136348821) (lf 117110136348821)) (node (lf 319511) (lf 8265006121918684200988) (lf 319511) (lf 319511)) (node (lf 16711868629) (lf 936847139521822752) (lf 16711868629) (lf 16711868629)) (node (lf 9372081034554964132026) (lf 8781532972581023940640) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214830101) (lf 1035935128356700206) (lf 2214830101) (lf 2214830101)) (node (lf 106115557187741) (lf 9150422822457658785832) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612375) (lf 639585922467348488) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 1071971069114302544) (lf 3178761) (lf 3178761))) (node (node (lf 106113677910169) (lf 1080989267981631588) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953940559313576148996) (lf 8486340042399976734772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712081637) (lf 6051225688587089690638) (lf 16712081637) (lf 16712081637)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p34639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6de24188db036e38bc315889b119a1ec4241847f1c8a30dc70a81bb1c0a05ec241847f1c8a06ec702819d08b242020dbc8db033a11fc0f981bd036e3d2c3158ecd113623343d8845921470d340bd816083e7236c0ce847f03e63d2c77781c70c563af444e88cf0f9a05d47a685a507aa07c20f9c1f308fe42947824c37914222ac43a90a283e7236c0ce81c7214e30dc1e790ad02e63b4431585a5113a233c3e687f310a607cc1648071095d42b61e790a91da218ac2d288a103e21f4645587d0a107420c31550a791b606740e390a7215a05cc85450ad815e3672854d0a90c5542ae3f388cd0fe142a622c9083a106226a853c0af1b5942164678870986f236c0ce84590c56421444d817b2105236e24188db186e3922851c459214530de46d8f4d016230dc852c4590c56228445588752147168461a50a191423ef42ad4c3791b63c22541c34d051d236e3158483150638bc1e888db1aee30dc05b8e14986f2284455887508b230da46dc48308fe391445088ab10ea227446788db10a61164037909f0b561c542cf8557095e1d9c61c84d1084e1b44108852ca13f128c05f4a838c5622844558875150602bc6e280b108b202bc6d68c378b4a30d60c0855a950702c4315889d119e214c3f98a831dde16941ea84af0592109c21782731e7e3c5c5a4c3f108f2010c84f4a8387c218ac44e88cf10a6236c3f9847f07a20b2413b87151692167c2578767187201c454185130a0e30d48178c36a13f174c204509d8196426e29f8166a133023c5d950978ff2216284ac6cf0d96163a849c46308be424636786cb0b09423e230845f08863f12846c2dd0495422e14b828ea113167c72450878182040a842c1bd038e3a923dbc8ab0f6d420e46687b121030d340b0507f89e6161283ec2af0cb141ee2708102a0f313840658047020541de2ae90758c5641ce4518876a0e31184837c2db05b200a2836c5e7086e1082835c59f1ed51fe644087f8a0d3216c43c84a908b21562833c28702920222832c2551f05418e2d084ae91472204451458d88f202522c4c58d08d21622830c46b08e2161a7f8c6490c8211ca399c6cb07823fc21adc6cb0e650bd616b838105ee0bd41ad8045046e032c014505f85aa03d419c82f6a0b30b5c82c505d8f1623343bf42698bd209a2427c84f08b9416e4198852a0b30efc1ad5057868240623c1c8bd0f0541561c783e0a0a71e34828c8cf1139413e306852aa09b141c2c7504b87760d041f15049850a09121aac2cf02b20d52823c2cf06a9234e46a88d2a08b14e40d6815e86270c4c1f15043841e0f82820c20b07c140fe061815ea07b1e34419c8cf106540ee33884bea0730e24080503787d6122402c8419013a40d641f88bd0f1d20064628800a067038c171481591aa205236cc6c10db140c61e182aea05f04447e0502d8b1e16ba815c1d505c540a606e90279ffa0b8a812c2cd2009201e16783ad02b2201a802c69f2009201e3608333021a201a811c4f30b0d40861dc83e2a00b1b041939004a03f0f14329501d8d661c4a80dc33d20330eec1ee5011855e194a7e0c6c10d3a3e3436b8863a022218a7cfc3011f3e1f8a403c1b106023f043e247778d821dda3bdc77b100d0b8e16682e2a02f05e47515015a01a04ca809c20f070e0f823d6c2d507120cd435b82f68ef31b043d6877911921b5a808c8d5117d202636090108fcb22c43f2477d860220243be9011917e1b5a415c82b11872314461500f826a40367f088c8a017192c1594fff85ae3ffa804c7e51162231a803c2d5066a0bda3bbc7ff0eee230436b50058dae0b840eacff3118107460e8831303a9400e46787cc905b1dec416500187760f8a3d4c8c50f513ffe1da835a90d321a444ac8b111293ff67fa81309ff723443d34ff98f4a04c27fbcfd10f493fd63d38ff391a21ffa7f8c6f90e653fbe3be88090601223e46a888e9fdb0c047cf87a48f571f9445887aa9fd708547d44fe98d760be27f3c455029e02227f2c42918e53f8e12285d69fc31de43d64fdf9b7610a46db4f8985ae3e227eec2d70d961be434a4fdb85aa0bd217cc2d505f13f6637687109faf052c0444f898df23e227eac4111b993f4e44788d50f493f4646a8862856b1bb439842b385660c4415a4fcf8f3a03a27e6c22304d11e7641b871991561e72343c1b9036a05ac16b835d0d0e0c7238ac7190d021c527e5c2d70de60d7a5bac32d064e2dd27e4c2d706b50f9635a871687c30f9418283e09f8f0eec3994fc589e6107a7e1c89f106b22f441a44ed8d8e13b27c2c0431f093f06462880c88430fcc2104fbf919a1f9a7dec8ab10e91fb61f485c5006a0ffa3b9c7730fd9050e0a181009f7720e43efc8810fbd3ee629d86948fd3233c3f44fb78546027a7dacf950fad3ece04f8f8f9f1e1fa27d8c53f08e53ebe01a827308563eb602980769f570a7c1464fa9867e0f8a432c4e90cfe21947d3c8d1116520f6466883c9f4b233c3c04fa38cc218a27d0c3010ffa3e7e46a88089f3b009c00f85e708413e6e09381ee9f33016404f4f97878e1bb47c54f95919a1e2a7c9c8cd0f613e463d98f8f919e1e323edc8bd0fb5221644388849f1b13042744f8b8d9615f43994f8987820d827c3c4a101593e1623c840884cf099c2f74c4b8d8a1b1c6254f838b621772369c6c10da529be190832b14dd) (ReplayFast.packedGroup 6 0x12142438f7a8f631ec446687cb03e10a1e143831ca2131dcc3dc4813860220bc40950f7816206dc87b847d22120f3c387911183020f8438a90e28f67233c3d9510f82f60604753510d8046041a86dc55b200707d4438d00310e121d686d8874a21719ac7bf51098cd63c3a87bc66b0cda3dca580c3f108ea101a0dbcb01036e121424490f71c6607cc05d85a91c2238dc38a83e107aa168c3838c38a20f0f543838c3aa20b16a425f510387e2012420451018e0e3d1a87fc9b3137e1d0c4dd50fb8066116422b84d70aba0ff45cac875115620da580c1f301762c025c9c6f706b52e2e5c98b8b0e862e52580c1f3036e121c2448b0121f602cc1f087150302387438790fd87a219c461d50fb8166060470d50f9927625744abc2b912ad2c06580871507c20f3c84ec70f21c52c0687b81f3213a06dc24483e11c3a0f44580508388b2420a87bc0b303e52c063388b00a1eb168c2ad50f3860e0ac2877c7b101d223343cb509d83e606dc243848908b202cc70d870f0c56228445588750ab6168c72a50838e1e42823ffc3cf058907ce0db847d03e61ffc2448823816238c20f9c7ff036e1224242847d21de392c0f981bb1c0e05ec23e8489090a392c0dd8e07033a116484141f3836e122423e90ef090a392c0f9816f02f6060c703909d1be907ce0db848908fa43bc2428e4b0ffe1c3c31588a11156208c0f981890a7e05a41a48e4f07a20dda0f9c47d0912381c72783d103e5420e3879082913b233c44e90f18e1e18aa877c0b10ffd224e46288928ff720a43fd50ed898e1a523ffc1b708fa12243ff8e311de212147a790ed02de05d40bf8ebf21a639f2876c1b708fa1ffc778845921da11f485150a1a14218aa876c62b114222ac43a855b21d3168c7a950a38e0e3d4a459c8b30cfd1ffe0db8489090a11f423d84592146392c785870f03020f3c315889d1142233c45587cd0fe6208c43a837906ee157416e84d121d206743ff90eb21da3a523ffc48508fa12243ff8e4aa1d313441e780af1bbe0d3416282c91da60a5c135827321d602b47998e95002a007c12584d70ba63d8a5d8c4591761438e84c8b02a1af058c0068290a14706dc244847d08b2428c1e790e3033a43a438781810c56227445088cf11561f34411887506f20ddc2ae82dd09a2435c8758df521db038c0f650eb807e06340658108a1af122423e90d6a1d3060487181c7033a1164387862b113a228446788ab0f9a1fcc41188750aba1ffe1e783790d520ddc23e82c5059207b407180af0ffe07cc6cf47ff86460eac12982cd024a09cc17287ff11a2202c180834d19c1438e244847d08b20604871870f0c56228445588750ab6168c72750e3a1c614fc1e7847b0e1e18ac44e88a1119e22ac3f98823058a0ddc873c297069202b4872c01d02d9438e1e7847d08b21c3c31588a11156208c43a83770ab6168c870c34d1dad437e00f8248a14706dc244847d08b2385c387862b1136228446688ab0f62208c86f819d038e428c75350df836e11f487090df06ee0d241a68ea70a7e05a41f08715213143860b7817b03063a9c84e8e64a1bf06dc23e90dd87a23c3a3e3c8870f8d435e1a68e0697630ddc0b08f93103d2c065d8808f160143462dd8628836f06dc86890d6a1b722ac3c250d9804211ca86bc7071e9943562ac908510a5434e0e3909c8f332274467885280f7233c3cc407980f6000403c50d18e1e06da3cdc8bd0f35433e0618162a19b1ec4466883090cf2314433435d85ae0d72865c1ed21931ec446687ca8fab20a43ea4ffb88e63e96310861f0d293dd65d5808f15d13af61e781f09cf709bc03b48db87e200f4227840890bf1f9c7b8848b1edd1f9e240847f1ee91e2e7fd885e836f06dc3f38f490f1602ec777478b836e1f9c7a488db1c5e1e2c05c8dc48f1701342468f4b08b218ac44d88a1119a22ac3c588751f4a156c0b7817f02ea39ec75e853f0196059c0ce9081853a026a7d2c5a31e991f9e84080bb0fcd2a0e7d2889c8fcf06dc315889b119a1f9c3c588db1c86420405b8dd7009a2a0a863c02508e542fe09181029507390c2468f6f217e2a0c147809b1d960d240ce8189218b14fc0b450c38e5a162a341c6830d161c5a853c8ff0402242a840d0a703024202860c6f306b942c61fb8694a14f420446d81b7214e0f3c85850a78c5622844558875053a42fc23b847b08b20a7c723867108a6429c25f50bf853a390a840c8db1c2a18ac44e88cf0fe6420485ec29d058942ee857862a9043233c41050b98b2a156a85bc2dd046942be7df889a91b702c446d50ad88c6059a854c459207d429e2c8855a91b706dc85781b711b6060485348db836e42a485688db033a02cc1e78f6f0c56227446787cd0b2e07c246dd0ad079e06dc05988daa1630b143f988cf113a18aa46dd0b108f618ac44e88a111b6233c4558ecb0fe6208c16282c906f20ddc14b826b04e60b741a480ad1e56007400a801f02ca023c12250b5852e0a32854c1b7215e42a40c090aca15342a40db90af81663d22854c1b7215e06740e390a901663b2a857d0ad079e06dc23d90af0c56227445088cf11561fcc41182c506ee0a5c1a480ad0166007476590b38a7e05b2858c0af0166375a857c8db0c5542b60db90a781663c0a852c2c521030f447844c379156208a46dc8a11156208c0f9c34d06ed)) (q (ReplayFast.packedGroup 6 0x46f67ca91a4a37713248dcc53d0d2946de26b80e8a36b411475f51b389ae0ff28d8c44d1f0946be2138408a35b0f1439851ab888222c28d4c8951015102e270840aa34f113420451a5891e44c28d1c7b708b9463689483fca2fb136c26f8694a2ef14dc0b1503f8a6215623bac03d09c2460a04cc77508f602dc0588dc71c6201342478489091a3d447a48f4f013240fc7a085e7223245dc44f917ca2ef00bc1f98783106a45dc1fe80751e32134426b8123008239f40818441003a22c288cc42722e140fe021858d09123d2414a8457808611e421b85d3081102663ba845902de064c73e80991e8245f44508fbd231902663ba80b11c6212247a49119016e371c22c84571e3246241398629113622947c987fb207e02641614457816e371c0c98e7d0056062475f80c30eea02c471891190116023c0268457053a45f444d88a50ed21fec10d82c304d6174c124518fa31e208a8d0c03f021145660199158a31b135c8c6519f809a42028cec0050519466e45187709047030c0bc815e8eeb1dd441151999f2a02728cbc7b70f22027246ac84f0fde20443c6829d11a940fe0b7818903263afc81f8e7c8eeb1dd48cb80b722e6371a8cbc5370a623afc0dd8f4ea32b028c7c7828ca3271ae427251918e0e19ac317518fa19a45128c6d0a30ab9462e10e828ca2ef1274139802f1f5e01dc7a4842709e644b62f3841c8eeb02dc6e3882322ee44b4017804d07d205bc0c481931d7e39f429b80c31022213c3c687bb0eea433c145809ea2ef45dc41151898b7610dc7c2518785ba43aa8bbcf4122ee02dc6e3912d809a44b27d8c49d1f6144b68b78fb30a5e14dc1a4912ca30b13448c1c44f080d46060308028a2ef45dc6e38189008611e414e918100220fac1468f491f7e10e488c889b21a210228c0cebf0a6e45fe406889b22fb3d4c8bdc70722f319ac315517783123afc8bac53722e701348b7517189e610728b7c29d22da1e3404f516d8fd20a74408916b80220a328b4c21d0eea213a8b3d12907fd3ece14e8fb3211d459609180e8a2c710ac1fe5161901a226a8afcfe1026945768aa828ca2b721bc2ac51598c523f0c8a251578f4222928aac7ef109d454e41488d88b9708942e55151914e22428a7c187226d4536153828ca29714c442751498936019c14b80aca28f088c01450c38a6e05822eac187218517362e685d50d29451626b8400905b20b433f4405889a10128a1c00d046145062ec8612828b01140a2513f915a18ea89ccf930a6e44e40af513d8a62204289dcf930a6e058c89cc00f1019433e29b90cea26f032c0b35135809a0272899c499083d172e2e585e30b7144c60268fb6a25f013404f512d82d23afa88ec49b00ce02b2861c0cb0205430614e80a0a11f0a74147506d850a0222833c6f907820d72832c2a31f313f16003809c9f1b0a8c31e4f838882108246fc5e708412376033882e91ab0a3400480a291a33e5404f48cf9f2a233614e8f98918b3e5445ec04d11770a7404f48b988fa4472403c1db100d22de01c9066916b127486148b38d8a4192458c4971f8922ae3628f828bbf1b142ef45e18d8a17822edc6c50bb5177636285dc87fb0fa41fe440187d210021ffc3e907fd13a636384e8910f1b1c7c646d58d821b5236bc6c10dad13ae36384ea8e4f1b0c39347298d861ca2392c6c30e4910561f5841488370fac20d441987d61062170c2cd05c10b9616682e4882f0fac20b485f85ae43023f3c7e710bd2126030908e8fcf11f43f3482f893241b240ec82f10391f2641787c88f5f20bc3d74829918a21223d1c8c50f451dd64148774904f20a441347ef90521fba3f0c8290fc11eee41487ba8f4320a43d0479590521e52408c8cf10211dae467876a8fb3233c3ec486b910e21aa430c88710c11efe44387be911b22c444648439162210a453c8d11165222e468888a902f234440b47c191aa1f02440c88111bd2096440882490f722ac46e476d917a1db241fc8bd107d131646684c4901b23344064113919a044a3b4c8cd0ed1217646688a6909b233443d467f917619fa425c8b90cfd212645a867e908f22dc33f44c590ba131222ec84b08b92116424845c9023211c22e480f909a1172406c84508b90c0640883009017203c18047a3901a0c023b7c80b0601044e3d1811280271dbc009476b8ed6004a3bac77500251dc63b880128edb1db400947698ed2004a7ccc4891f3144ae01e8408856b1b2c15a4fc78d963f1a5bac33116e910961f98424883b0fcc20e472f8d961cba537c32d14dd0d8616b836086bf0b5c1af47378d961cda398c6cb0e61133e1fa84ce880f0fc420347358d961cd2069c2db01a50bde16a82f684cf1b3413345ef8d9a17ba211c3f30845107e1f9841e8b730fdc2dc440587e21012205c3f1081510261f88408844f0b641134f9d89323e7227cc6cf09f1312e3608c4a9f0b0fc47c2487f915621fa0a2c31d028a0bac080512990661e02893c49908e5449624b9022915b220445651238b92173c34a51218e3a18f202fc05d00be0c7288fcfc30c511e264148788a23b10b4255511b88b243de387855a849f114c29541b7836e43dc12791198cd63d4a88bc2bf03e93e9e180867f1f4e202a127c66d036d091e141831c8033093c00c8246a22b0f6c19a833f020107060e0831ca2270024039485f90be) (ReplayFast.packedGroup 6 0x3d2424480590a6e026477881a107d2478404e525d87fa0ffc20b841909aa16c4432525b8802134490852598f1a14e41f48810a4af026405f52558f1a494e29b8810848309047ed522f8336481601f91ff889a47fa2b7c4e1245d066e0cd80af0add44ce2b884e7083d08ae2989240833738c490284270ade066c7a08e7d01323bc41158f4900c2494c7a7848d0356135c81f85970a6221bc7ca884d014215c415184e722663d427fdc4991ff5494e1158f49249e15ba115ce311cfa066c7a084d700b223343c687e904560034928c29d051947a60b591e902cd08ae2b780371cfa066c7a0803307d201ec419876b01de100410d82dd045616ec78c82850495492692483fca40b48147a4856f1cfa066c7a080991de249347a7924f80c20fcc22188b084ff018413f5243801a0a32902c56f24864812926c4d7043e49265ca903ea48f1c1c2d1855ea1471644851855ea48b0c9c36a524383363d0473e821f119e20c2902c0af1c6143a610e876a8adf066c7a08e7d09ae43a404c8ef11b8e049c8c28f4907e6126c0339243084e107c27388b111be3d3c7a885310b2e40fc245886f109a48142b7524389ae00cc10f923b906e20ec38c8789235746ac07451858066014c8c251b38882237a8d5c00700e944c6033911987e646aa88bc0c3240d22160b4858f07831be41e087309097221442550e9a3663d246e38e31009a02647788e7d024e066c7a091f51e9e125c54191190bce46cc7a480991de2371c718804d1cfa049c8fa8f4f03363d0454184972232445c04c90e91de1445e7a8848f0bb2066c7a080991de239f40268127006644c415187930f1e1e4445687830fa218ec88b8072950701340198a82a4170efc0b551b39b8e38c402680991de239f40cd8f41006646162158a83a3ca1e0413ac833043f00cc8d9419b843e02bc54184790086087c13a8439080e3e1435c80611c620fc404c8ef11a5e34cc24c841f0842131c2d98fa50d2a22c427d84731e9e150c0d58597033607445504a83843e09d47188f5108f2010c21c8061230a0fc404c8ef111623d3c298848f247a40fc005924084eb39f410f844f04e928b626d8fa484eb11e402184071f0a1ae404c8ef11c623d2402c848924763afc8c283f11a5e34cc26d82751f4a491213ace311e923d441518f990f1a4144136cf850b763e8a10fca83043e019c24d80991de239f46e38127008611e41f8826d080e107c458850109f63d3c2cb8a2d011e2952136c4351505087e54180991de239f46e38127008611e41f88d2f1a6638c402691f51e9e125c9058ebf0a7e11cc21a8f85080e16d49218e311ea239f46e38a83086a3e1423c8043080e134404c8ef1024e01348fa8f4f24163afc29f85bb005634b469885d31e324724039826d001a0044015812701d21c64247821f08b909b67a88f8508f2010c203849707e211cc2da8dc7009a123c24b847907e211cc6978d3322fa13cc37a858f033a0a9c8ca421f8a6a14cc1368275091e0134093802b01d21e7c3cb88a31f2a1da404f9135043e0aa40d2862d0ede1c34453520b81323bc4015804308f2030c29b81a12462057c21387b5080e1e6c90551f58356165c8fa4a839b8e010c23c8f49089a3e1420384d101323bc473e8127005611e46978d3315063d44924924d1e9e40fc02988730f06491a926c3f11f621884925c61f22f9492602980991de239f4093802b1d7e030c07487190f0a491e03982730ba63c62541c5bb00a6026477881270056174c78c866104e601cc5418628a48b3ec491e8f4ea48718848be52419f7a117291fd0511f4548f681f84ef0f2a21e28a6d14d1f1e3e6291dc0c3232d48e60d0848f014248de31d9235915a1e4a919c04d23dd48c6015804d23ca1e043bf87b31f2a47ba917c435080d16de3db801284c701cc16e826b0489089e13185b7044d0a1e2e28fa284ff111446f415384fe0a1a0a0c15302820c72916c537240e165c915cf9322b548a6245880ca44f0ce417b52258f4221e2911c0ad0a860ef41ae522187f626d290fc02904363eaa90ec6730c39486e268903f8b2e40fa90cc0cb02d5485e239816b0df60d7290ac1ed033a02b2909c407081217248be52118182003408482dd0465483e11c8028a41b14dc04c8ef10b2e068c903882303de030485f8e7ca417026477884d109c239f409391eca413411c40e867ea40f068c29c815ea40b1c747a9520380c6019418e41c1838a070242fc16b038a217a900c6b10dba3f6a8ffc4e1080d465e29b81a1232e057a8fec6550be219628fdc14d027a0c728fcc12b102621b28fbc19d013947d627791f383de1f443c84fd780723f5a8f8c06b063913be24684eea3df0684854809ca3db030c07444ef83560272267c4ef099d47ae15380a0a3d30efc42f51e7809a01d28f2c12700e9478e8d291e190221e3246fc49911bd477e2ca8556a3bb0a748c5435386a20d4c7d351db843a08bc06b876ca3b3179c30b51d78bd6108a8eac499092e3d447a782a323a712340d680a0a3a3040435e8102a39f0edc1ee514d843a453285bc4d107f642dc08251cd902221f28e5c26b00ed47263bf8f951f6d41ee023907aa0bb469482e8072a38f033426751c5804609227dbc48f1f6d40d6467877e8217106481a8f98820b042c00b8104a387150434a51c1877a217a8dfd1371d7d))) (q (q (ReplayFast.packedGroup 6 0xa32697c3f31ff521f66968dc7088601840cd816f01323bc46978d3322aa21f422f846302ea3afc065913702d60efc22288b7083e108408f8b298bd60c7243ed1551a5a371c221806107e600dc0578e3110fa032c8ea844511be00a48608f5104361e343f48faa90fb3afc8aa8d2d1b8e02bc718887d053a110c03080991de2111446f8f510566198491c8b290bb2074424b84209cfb00740444443888639f47a48faf1c62122402c8f4ea39b14fc0eb51bf8886428c73e51678b7642327d7cd2d1f5d3d3e0cd816f237e3afc0658fb322de0d24297816a9a5b34b40cd816f01323bc40bf8e7d08c605d475f9137019605ac1a4819d239a34b423c8f4122ce10ac7a4819b02de0264778817f1cfa118c0ba8ebf226e06741f4845f1e9d47368ff8e30a2cf34b40cd816f01323bc40bf8e7d08c605d475f9137019605ac8b38349033a11e47a083e908be47fc7188f4fa1a6019c7a785970a6247328ffc04d236b423c14e87730f26026a8b3cd2d1e92014c04c8ef1033605d475f846302de05fc73e80cb02d60d2401f84791e823c6471890d3036e48547a74f1989123eca696d1671e8234b42158f4907e6109c8ff806711623d3c46f8f510916126c21085d922aa0a7c01f83f30cc246fc31d8ebf1152032c3f4921e9a5b47fc911849b00ce0fcc0cd816f22aa459c7a091bf1d7e032c8da81c5242e14bc92b8d2d1e31495e8b38f41237e3afc0cd816f24460fcc8ff849b22aa032c01f809500ce00a410d802f046e43ac08084d10a020ff421288390bce3d443b98faaa4473d2402991ff033605bc8aa803f22ce3d0404c8ef102ea3afc06590d31e9e121490ac53107d220444068781106242fa8ffc06f24ad46fe0cd809902ea3bc281ec02f091210ac89a903d07fd46d6065913724460592120c6bb0481459e02191ff22ab39f4221c19b013205fc778419b8886066c7d7c0af1b8d34b610e83e90882446446f8f4f1ea2122c8aa8faa8337110c696849b00ce0fcc8da8f4107d20264778921508c63ebc935842711623d3c2cb91cd22ce066c04c8ef1033a068c8df526ba42a34b48b3844101262b1290ad1b51e82110c696849b00ce0fa490a8427083e108427985d90bce3d3c7a88661091649b414f913fa27e203a921c00900ed48562219167033600fc04a91b51e8234b424d806707e600bc04c8ef1052a490c75f80cb0052086c11b81090202134409183fd107220dc41d87730fa21e241468079052e0ae490a5243a4da46d47a084431a5a019c1f480991de2110488c88df1e9e3d4424581a32485422e84580ac9f5f118c8b38443033614dc2988ebf24d63d3a696cf49088606dc6964d31885600bc7d74d2d81323bc48da8f410856014c01783e922ce066c01f8d2d1a6249b4422884f0f0620d441f87bb00ee01d41ff90bf07fa105c13b826f024a16f42e080c10196130475f835302c549b693685311e9d49b629791670886066c29b8ebf24d7071c89b526586ba1bec239516781323bc40cd818d1d7e14dc9358f4107d2110c8b3849b00ce49947a781a30b2e473622088df083e3d44273848b239a15c2921c29f248549ae0cd803f08f215bc8b352698b763e12933d161050d490e42787bb0fde490a932c4432262459a931cfbb046149862438810a2ff1e2403b5167888646d47a0819b07d2063475f8537036e45fa7d7cfaf0b8a459a92ec7b30fd2490e921815ea36b066c851c03f08f247fa54ad1610c51212629e84728887066c01f80991de238c48518a950f1a1ecc842926108863d3c81f84d10296040c06080cb2369110e9308a950f1a20cc851844308f23d0423184610336212475f80cb226e05ac1df81c3029600fc6978d3302060404268919f1e320bac02f91470639467e01a85c50801212654a878d214638c422184791e820fa429b88491e9212244084a95888611e47a083e908c638c40cd803f01323bc454a8ebf031a032c89b816b077e467c7a781d7091a14c408b810309a2490481f520d80b2483254ac19b1c6221f4221809902ae49848cf81d101262a52906c4890139467e90684432146066c718887d013a12248cf520d8886428c7188059233f21247a450a3888611e47a0846308be38c40cd803f0132371c026919f0f1a1e3c41990850f06483475f818d019644dc0b583bf217e109c2158f492146075c08e922f89ee107a851c4630336032c0c6816b226e0efc0e190a2a17f00bc1fe90bf00e9428e0cd803f1a5e34cc2799119088201ac18e814d0dba040c29584d12145486e29a8533005e10ac20b8075021e4972906d19f0f221f443c690850f6638c404c8ef10336110c01f853724c248bc7a7921b241949860488442a45f11e47a083e908be204424784891ea23d2427984412259467e6e38e310336467c43ec0991de2068443e8ebe888738c40cd803f01323bc49178f4124ae110c75f818d019621f48ea90c10f1a1e4484287d124c23d3c2cb903f03de42fe26890bea4c3066c2218ebf23aa43043c6818d019614fc0b5834924bf1fa484751d5819606342478489091a3d447a48f4f07e614fc7d8913702d618840e4835ca183430443ec18d01323bc40ce81ab226e14fc7a7444387d2497c7a7848d0a72478404c8ef10342497c7a785970a721234277804b000e01649038f490f6621f4221857109ce475420f525fa49e) (ReplayFast.packedGroup 6 0x18a29b5c6e5208d4da61e28734a6cf1cfc3708726a6cb0e4c38a4dc78062371a9b1cff305c14d867df828ea6bf123c98f535d90b212b2415c69910554d6e19b86bb047e0be29acc43d11bd4d3e9a7815ea6af015402b87a2a6ab0ee41ef53539fda04d29a8c33b05ed4d3e22c809ca69b1af407f9006a6131e6431547e391a61f8a422c8351089220e4418570a21314dc1a69309221249fa9a5c38b07c14d26050934782ba0b129a2c5910b154d0e161832905894d0613e85eb1f994cfe13982c2a67b0b8c35486a30ab9449e062810d02bd013e0279126a677019c0145331a34a0a8c998533991764b067ca92c0a66f12f461c5335853a4cce45d933182ba0b0a995c04126554cbe2d084aca65b11bc32c532b85260252994c64b0ce54c9e0bf8f9aa61b0f44986532586860a22991c053085a4c8a18bc31705114c8e98888b8a643125c8b8531fa62e027a89dc34d22754c762378028a63701540d2809ca0bf1ac482f4f519ea201d298cc3bb093e1cd286fc01521bd4c5e3c988ad0c794c5631d87ef115d4c4e248843f00c21082441c8830f2a0272988c44300ed4c3e29b81a102c14c363858376a617116c0079309069a1ee43b98290a6130d340bd8162a60f033c0da8166a60b060475e530385da0912980c06711bd4bfe2dd8018a5fb164c97dc47f09594be6240847f1ed14bde19382e4a5eb0b3c1d68812a5e70954978c5b10bbd4bbe1c68714a5db06ac5d452eb8902197c25650c78a860d648634e9189123a42881c47522054ba646c87268f6f0d3422e880f0f6e1dcc86b52e7879e0b22972c53702ea057a8c1c03708f2460a87bc1810b2e14c487b52e38cda12b496cc7990c5144ce017842f07f93a6e298884d1f2a165c27781ab009644ca748c83d1f2a016494c809d09ce4a8a666d2151155332e029841880d34b6474b80691d2212240598df891630ff45ca855688f720e4451862680d301a474d848d1bf24b640598e96849f11d4219840680d30fcc96c8e9708f6332c666924f09e616a421d88b1083a01a41a392e3049e12fa971d2d908ee3a5a127d2d91d2e11dc96c8e9708f617dc1278e9f0e0e02ec73481550b460f5419f8c390dde2eaa1a3c43b07e622c403484f3083a16a49278c070a4a0d1c8f88155037e161c23185f7097d4b861f9843511614b7e03392dd87e622c296cc47d1d22120c6fc8067094611fc88c92d8a5b710dc88152d99d2a120474d526f864a49ba09bc111110d04be09b82fb025d475e03591d6a3e301a48f852d788f2101a96ac08506860552969c491092613e2968c1c702d93ebe7d78074980f10ec60352cf80a610ac03a512780a23fba886c045221a0932603c4f30a452b7640182e490af215c2544a6795ba299c06f80dd180d299e5338a2694ff0fcc8934a6794ce039453f52cd80ce126c20f512d893244b285ec7f92179431e863816aa597120433384aaa593011408392bf8046092a7c1c19d024e07b25d9c4e715fb122494c4add944e2b740718afc97571ad438840fb8afa0f1c39a40f381f603cc0144ba9809a3d4403b4ba780ce3e0a5d2cba517662ea41b28bac974b2e945d5836d174d2e961b4837317494016166836b2009046607e92be822b046408a8028a58f10bc0178074a58b120c04f51a185aa0b6c8d052c3805e00b468b52c190a212aa7ddc3ff1f7608d295fc6bd05f1026e026809aa57b016424480a2961b2c34570836d15e54aee255803325154ae634f9244a56f11f425552b588e211a436686cb0c9d4ace0268076a56301a421052af808a0402956c0c902014aae5548a9906da2a6a822d1d31f224112954c05f01114a9e240880ca54b19b425652a3833a161a950d293085209d613a8852a53f14dc2ad529d8a6211fc408529b80b21062918c17124614a6602c8416a52f433c077836d0ab9208e29b8822a52b2e542ae5293885221f2948c14905d30ba4080528f80a6105a946c3e91de14a2e82d83fca467049c0b880c301d21e5c7ca8f9324654a261728ff502654a1e12a82788da71a6c36952858aee3f1a33cc10f064a04c43d287a71fa23fcc274867905c50986014906f04c20c72941c10d03c604d2377c6ef0de211ca392c1fd0152075a1d9c3b30e494a0600a801f049949fe14f828ea4fb10a4254527b8d3e1b5a93cc6e9208d49de107838707bd49d61e2864b05690f5e39f83a907ad49ce3218734a25711d48955271821a49be071813090571d4419686d510560f5a936c66d117149ae24184ab10b6027a92bc6ed06b542e629890b88337066c45c5239901a488e44d862aa43f177433e84e8a43711ac8308585078e1cc290ac22104ae0a32905c783217d47968a888b2a3ab014c298921a90071f9440151bfa41644da8ccc54507f9455601591e4a18314fc7fdc18d226d3ebe22184a8827f054409f831c9ea346643bf4f4f9f7a155a7a0c187037644da42dc79510b53bc629b8e31901a21426e3c0c30a6e45a2696c1a1013921f62d084a88fc30774375c7e11149110e3c4885a83bb0874118419b907e21520aecf950fe102666968dc7033602bc718829d237e3d0443e84270886018420680991de2237c7a8848f0cc23d2444d87f10c520b0c16285bd03ba0f2c05087930f1a22b43b9916d0c76423c37582550bbe0574823881d11313d2614e8f951f7e3afe7db8d338012)) (q (ReplayFast.packedGroup 6 0x32c0b65397a1be02b29aac33526a944862459120a4c700d4931538988764e2289dc17b22754a261929288a427113490951ef82e247ba8cbc175232d463e019918e8caf1a7c32b52ed891a4bb2949c47d252549c619292709e33016478c522d82ea48b27c6c6611f194a66244929883ab0c9c0ea530f82ea4c3a985c01126154d9e34d86d6980f16a46035233805648ca948c039252149de19a92768e4b0f0c39244c587da13128a2c03322894bde1d49366a537122494d527b8d3e4bda93cc32724f514ee1d79278899f14ec267456f808e15ba867c179219d447e88f83fea727127c0e683c501594d361c3934ca6db0e249b652d780864b5a202c4790809046619c81188b97187c2e5538d859e0b44148531fa63e12aa9c5c7690efe01da9c3c42725954c7e82d83fea607045c0eb524d87aa0b12914c6610c7547862988570a3571db43c742e9829a0ba280fd01f0c9d45c60229302a257167c2565117890619b4858ce37265d42a626b919e8b1b010c2c640e7824e039a840c44b225541a623c88daa077014c963427584ea21f27acc47d085a332a7abc17f24993bde0dd853f0316059a0a0c1410111372e0b890a891a3124420f4347868e372c05c88d101313b0621487ec9c6f21447ca88530fd20a7469988ba91a30d1c6e58ec11c6e02dc77b848311a2214c336932e91a30d1c6e580b71dee16843f484830cda0a74256828d10a200244684f47a53a214a760c347015e372a264c7db0fd50d1e1a38ef7273613247a38ec11ea702647a6c42f27212116422821e9d830d1c05d8ef69d0311fc9d04d4189e611048964d3f80ce46ca69ec47f2719149602684ee89530fd48584347868e3a042548f530a4a1dfc7ca8d3c9a77125481d452589923d1c69d84a91ea600bc0598e37009a34fc3c6878f106620fc6a08f4d0856122403a83fd2532048c26884e708a614926a0cd3f0f2622b43c684a91ea634ec0598e3709923d1c23b83e9092210ec25f865b0ce23d6424782a3102218ec29885d922e23d5a69fc4a91ea60d1c7408d3d816638dc02684ef1eae4e5c8404d3b89523d4c2648f4707d216a47ab85311a7638dc026848d23c213ba69dc4a901663d4a1a3c4a91ea613247a383470b2216a47ab84d702fe40fc43c87d5264e06ac834434789523d4c2648f471a7e10ac7a68491084e34ec06a84771a8234f425f865b0ce202cc7ac83471c6e123c8d282a31eae013498f879103564e2c2b187d1264d34fe2548f5309923d1c0598a831c6d34ee2548f5309923d1c01784d11a763b0491990689a7734ec26884a91ea613247a3817f043e34fc834c0b31c6d34fe2548f5309923d1c2158f4d0922109c23b804d247a3d5c29f92290b5213cc7ac84bf0b0a0a8c247865b0e364c7a69dc4d1024e12a47a984c91e8e00bc418883710763e5438c8fbd0f1205fc8d5903f1eae48a40599386945b05c488b44a989923d1c2d087a11d0200fc2648f47085e0fa469d8d3f0952214c4288855106620f43c18a2d101a14c429b91d51eae3b047a69119031a032c02590be9e3f063406590be895312a4516c48308fe11f471b8f5722623d323d0c5a1085e00bc26b812702fe41a43c487a12355132602184790992026478f8427085a3e147a685bb0ade3a049c98ef7145a05fc9d98f59105e4c04896804b1c6e13cc8fa8f56a76716849cac65f25b24baa9c9c4c9013202c471b8483009a4e540c48ec120f314dc8b74f1f9e3e4e4c77b4f1fa76e4ecc76090790992026433684ab10aa1e0c03c82731e3e4eee2268b48a773063486950798246049c740818d20f14ede2648099090611fc23e8e371eae4e8c7a653b3899202649d98ef701624e4471b53b38a6e4ecc42990850992026423c85a102ea15642688405276b16ec97151ed82e247b29d9c4c9013219b425553b1a5b222e29d7c66d275b09cc99153ab888e3e129d4d0510c5128b623c8043024e15bc74044c9945a11248818f851e3e16ec016827309924e947ac53a780e6002411853a5853e077416187db0fe91326021844925ae13447c285c90b9e350469e8495017602cc2644a2d8086350469e86611eb212542248f8525ae02ec05985cf0b921344264cef71c6e013451684c90d2a14f42a18f571d8205d491e4a2d88f20fc46a08d3d145a11ca9d1c06725c14e862c984a8a20711248815387a70e38da881c5d322054e7e27d841ca73b0fac29884851019102e023840a9e8314fc7a051bda37a214242bc55908fe3ef442b5393a7264e6e0588e369d37123474d5399824e28729cbc19d034243047605263a4c60ffa9cac0b71b9602ec04c81d92726109c2178f47008616345a48294a7273bdc9c880bb1ea54e4614e84830cda12ac935885300121fa4146538f843e04c29c6c59b09514e2e0268882a53310ac94c4883835612342cb853111054e262d491710be212fa9c3d1a51eb14dbe2798524a48b120c43e5229884e10ac7a684f3225947763c087e923b945fe8bf883aa38314c491448638706470232bc10f248a218c27646518cae11ac32841d5a6de075495c5385819605928a3c3f300d6451a9c1c4f50b0d4e0635382e2a6ff1af407e9226a6fb1a6c19886d4a6f714640805379821e04c29bbc8150ff94dd61de82aea6e71f7c3b853718d460b8a9b7c69f05c14db619a8fdb8d6e3f6a8cdc21d2336) (q (ReplayFast.packedGroup 6 0x2b3a2cecf03024e167252ac66b1ee5167678193451ede3c0c7b9859d0b5e29529a2c293011e02641e7817d07c2289a8adc539043a4f548ad526787d2499a99ed39d10de43da8adc7d722ba0aec0ee51398a622a52846d39d0a62165c0bf84d722b53f360e080a91f99067e076842f0852500405793df0556067a138c537265e072e9538850833f36743368c7518e2072c6dc8035233e171410e94051136227c4508fbf0fb61f447de918b05220774119829905360d3413882b90b4214dc0ba84d703e24cf40cf8fa08397367433683e9211a0a5c0e5804b0b4214dc0ba9345052644e4a038d8b05da066494086031595501e29b83e90066030c26b855910de3e4c3b4828b219d44e600f91392456362a9a2c1f305ce3712915c29322e144e61f484d7228a15642dd886f21be203414981b68397127c0e580aca11b19b42d0853702ea423443b855b0e0e3772846c7f928160b120e5c2291b3a19b40ce81cd0396091c89c8d8b0b4205d484681b721060a4c17681991582006456590250bfe2b3289ccd9d02e2030c2d0853709ae48ac972424784fa091a846d32f22722142155c66d085210bc24f81c705564fac6ed842f085214fc7fd8d8b006619b414f921d281236e42dd83fb008205fc5d7908d04d60b0c3fc9406975f214c45492eb268a18f2155cbaf052e0aac8858db8975f14fc0e38ffb1b16127c05690e5003a00840b38091011e06447d88dc520ce18841e7858f0b16135c1ae84fb076a2eba155c53f038e3fec6c5817f00820a5c15682ab2822226c4528fbf0ff60a3c1628349079e43140c88dc4a82300cc29f86290b760feca0582c50fe61fa4846828f05060d2418e940f819e05b2a05c3d51bb9423603d87e9051a003410d908d01dd4d1638d9344a81312043368fa325c6226c2c8885d0b161c6c31e510ba2165012a00c429085e03b405793df1bb219b497d885327e70fa494e40ed80ce4ffc057911901d94e961758244a43b0a7ca04510ba15e462a877c127145a05c406190ee9eeb068c29c85709b9714e48d18a2c979722bc1644b13a1ee1c3c83a48afa0a21fca173c1730f6d03b65898661084e4c0424d8067084217ac2ec841f09ce0fcc27b84f1164a377c785829f01da3b4c4578f3300822f2c04c829305ce226c4528fbf0ff63eac161821b04d600a48b880d297970f3c1a682c526c21fc2457c02f0cc209cc2e293a482270f3c1a68bca81db3c2c33080ed08b2044c05682b1076e0ef49c28e9502fe451426b85c51e6641dc380870f01320644149839c8227055c6ae8d591e1619840ce81c1063e0b9c14f889b114a3efc42e87fb1f5649fc31c82c5058600240068221074a1ba41e780710226411c40b876e85cf45ec7be40ed853e198431d88a9115e414403d87e90ff60a1c93f82c505863ccc1a483c904d6010407682e703812c9624586610bb20fa4a004b2382fe502a076d385005e18a431582c505860fec38083cf00e202640c88165073a0e6c060829305ba03b473842e78cc20a7c31d88a9115e41443f487fb0c523eac16285bb04360f3c12582e701312c4e21393010936019c21085eb083e13dc034d10b00d128ee065818d020501a66f0802f00d23cd42b3c27308bb17143f0940480d33c347bd8de108ba109c90e8ed5034601a405682b1076e0ef41e28f7501320a4c5938b250ace17c42fd8b2116462c4c28384fb07f601c451d40699ef63c3476a81a30082074c1df83b91eea02640ba93f3113622847c98fbd1b96481c81f806901821344176940d833204229f9d17b1efd3dd676a83cf02e64fcc7ba521d9bc23c3490e80ad05620c141de938500d20554093817f0b2e420c04c82930322287a90ec19d0382487445087d10b2e4c9c98280690132053417593a18196063c957521d85061b7431485bb243921fe14993a088bb0fa443f819d034602b476a82b1077a4e1474b853102fe11747de940b89ae40fa43fc4e70a62117443f85970ae150268c590af050d4e6e29f939aa7ff02bc9ff54058b8a18a29ffc42f084e019c98091190936019c21085d907d24ffca0284810cda126c03384210bb236c414f863b115a501e42c932ea80b12043369400a7ff19b46d993ff1bc9500e8288286a8030a7c298913ea7ff3d1c97d53fd853e18ea9e9c0410a62165c8a28d8d05da06649fe84d127a604240d180c125c94ff62008557000a1c041488349073d4e160c69384a7f70f541644ebd8302165c87b88711d794fe642e889aa7ef016c01d906ea41f090c90751c5802e47129fac2d505b209328e5c04b2396437a9f9c34d1da94fc67ab8f32a1cb071c8728f86a7df1b34367806708494fb629b85311b41433610f90cd10454fae240847d1bb54fa62c9859f1bcd4f9e23e847f1bb14f962cf8db4a7c7087c73153e1890211f478353df885e10a46d653dd80c6072c27a80c9027a04829edc5930b3e3c4a9ecc487251d217e065885f226d4f5e6c68d9f145a377a9eac53910194436176910d0032048c1358078a7a736349e08d9ea7a3156c9e7c5370a623b4a9e6c539034605829e5c2db05ae05aa9e4c48100d14f1e21484aaa56f10a495b53c58a5e1c6c0ce93c38b52162a9e0c0cb031e01141768108a387150c8e152fb8b364bea9dfc3fd20b7416c25753bd90a64bf29dbc42f09554ece00d802704894e861738018a737) (ReplayFast.packedGroup 6 0x42b463d842b1aa542b6217842918ed1f8624d93ee858300cc2e280699ab220e48a240638fc218a2009c427002620e44518063015e01a463c842b1aa24c041f980671ac241bc14380411a3d01a60578063002620dc7de8831107201a416087df1fbe10ac2628f2a9fbf36ec6aec0351ab317145e5c8a3033e18a2160c8a305812c960ba802f024e030c8db4b2385260262155c5610452375c1558de085830b04591842b22f63dca591cdaf0c72367c29b87e702ea18b43ebc3fb0ab918e60e3853f0fba3fec6c687e70fad0b062ce842b1e060b047b790f7164602647e68e8c8b3b375c9ce8dde80d302bc0318013106220e43b988ad0ff2228c03444c5805e09cc2ce40698936109c03384210bd64c0420f911909ee176427380691ef635646ae86611f4649fc14f8fab0c560fec2e085bd0dca18e431d82c5001a116497b84c522a501a65928068949714c42cb85568fc736ec1438de08b3b17140ee42ab890e073633088ad0ff2228c14f862b0c7a18ec16182c526864bdc3f19286833f1dcc3ef81dd0576462a031c013106a215441b8fbd1072228c03180af27fe10bc21493df0cda4bec6ec842f08524f7c1558d9d0cda18a41fd85a101db14dc2ce401387f2004c1878303061a1a14348806319fe02bc63c842b1aa20fcc033906f008200fc68f85d7051233040aa82730b8a049c5254063884e10bc21480af18ca31cc336930107e6019c88c8c8120de31fc02092fb18d2500c429401381da067c05783e900c6004c2158f03215a3b2c29b81c50856073479582730b8a07947b9479783ba1bac31641e58cd60f545e59190839b10ac24f804103ca134426b8e8d27ba0664176932b020a0424231801d004648ac1239393039a163c283858a83cb05d429b802f0856127c20090c3052605d40f28e8d03323f7c56441e58b7605d429b8127018603a43cf87970f361fe47c98873104615742ac819d03ca189416482c504d60a5c9cb50c38b2215647b988770cd60f5438387f9081e01c416450ad838e14fc7fd8e8d024e135c8a2817f233e16ec795806501320f3c387840f1fbf168c7b9440f83ea21c42af401380c60fe41f48dd71b5e004c7ef919f0fba367c29b840f03891dc643b88a32321103e26b8d8d007e1f746cf853709a20fe47ef81990b8a00d41f4821d0fce18b444d889f114620343ed840f24221dc2846c66b1bc51f760e3853f1ff6135c6c640139bae0fa43ee8d9f0a6e004c0e24b138cc248e2009c7dd1b3e05d411483630526004c6c68a5585da066456090251bc619ac1ea917b0e0e168c450887b0ecd004e02083e90066135c8a285bb018605d429b80130aba1f9e3838de2802721bc4398fbd101a1e6c20780ef00260b7410d824c8fbb071c29f8ffb1b1a135c8a285bb00ca026438787d782fe1f5c2af8877114645ec6f147d78b46378a032c53f03220a4c862816706ae033c12391c480c70fe41f4806300ca1f5c2158fdf1bbe367c01a85c5090a14e48ad8a948faf375c795802f04e617140ee87db113e2954a0242358f064e9a032c3f907d201942158fdf1bbe00d48cf85c5090a134426b8d8d21d60b74298821d101a1f5c11940659e06375c7b78f2b005e09cc8cf85c509a2165c26b8e8d007e032c0c690eb02060b7409182350fae1f743ef87db1f7e1f443c3889f00e6002414694050c5a0af42aa81f480c70fa403187e7162601942158daf1bbe367c0d18539101a213c43787bb27ae165c0ba90f727a2430c04c870106920e6614982ed03320e7a032c7e707d23c0c6eb8f6f1d96068c29c8065102220344278e8d0f9a21bc3dd859702ea43dc9e890c303e20264380834907920a4c176839896272c4c2158daf1bbe3784330908d215a3632589cf031ede3dc43308b131d1a42b69a28fcd831a032c02082ed26560404231814d1ff602948564b1387d214c42cb84d702fe15648e0886e80c70fa403182c1085636bc6ef8d9f090a14e49ea880f109e071443787730f760a4c9e983fb0b2e16760ba855885830fa47818dd71ede3b2c29c80651d1a071414981990b2e05d42d78ac8838b02640db82e680cb00bc26b90ee80c70fa40e28063085636bc6ef84850a624e74846880f109e21bc6c687730f7643dc04c829305da4f4c2dd928080c70194031801d0b9612847818f6f058216740a6831d03820ab49c28ffb06ae419c23880990caa196c589459d831a01048e892af02060bac26e81c10d2a150c7fd42c19bae018c00f80411d1a16740aa82830672092c115c5bb228907160e2842b1b5e377c11582c11b1a06340a690ad26564cf404c422b8b9601041608d8d019606348e892af02060bac26e90ad0d2a02542a1823b04563fea160cddf211a36ba115c1c10bd23f320e2c3e91e06375c7b781c5058206340a690ad265608aa856c0cb0082118423180291ff6217e11181c08583048c7818dd7005e128442f826b04fa0a0c0aa81c1019e02b414b911305820f3c04c8191215a4caa889c7f30fea1fa43c191130519217e7468dd7005e3c0c250885f0526026452a8b12845702640db822b21ed4d16589809890bf010426b8123080216ec00c824905ba0ce410d8223038202b414b828d0fd61e6c0bf80f0838b3c0c2e580410b3a3a34065818d23a24abc08182ed05d6137404c86950a8606043878ffb02d6217c48e81c505ea))))) (q (q (q (ReplayFast.packedGroup 6 0x36344348a559b764ee46cf81751a7e06dc1b18a548fbb1f74663cde10916121c6ef91311bad1f763ee88699a7e377c2428dd68f4336bc43487ed1992377c0198d8d1b7631ec63c83e90a62331c4068d9f10de3f343d04cc9806636349dc8d9f198f05d40198d8d1b760fa4173809914ab0a4c52a48878e1e2c4a434d08d10d11f763f68dbb07fe34fc1fe84d10b760fa43ee8d9f043e14dc6c69413038921a63f68dbb07fe0ff426885bb1b5e21a46ef821f1b1a504c9a2486987d21f746cf87e70a6e48e23d0d0f701311db61dd87348ecf01d403b812304d64b22066c4dd01991d9633585a30ecd1c8e3f48811199a14d48a840d9815e004c06c43d78cbe454a1e6c5931e8e129a0e6c6fb06bd036606c81cd0f420f3441683e90cda33ac673802f1dd24b2c429883307fe16f48998859115a214482887e90ff212042e083d6879b20b41e68d3f1dc50f36318882d19ce33ac336802f24da11f4991885310b2214442a827704de20cc440883d0f0644cc1ff928f199640ec2e085bd0982043c4598891112e226444788a710d6204c45f84e90e461b5c7758599079a1d9206cc7a1039a0364434866d095611fc96580671a7e1db2434c1cd0f42036403388531a7e21a44199419226521a6240847f0edb446478840d98cda036493684af0e0b167c78440d98cda00bc429885910a241443f488330ff222b489983ff09a216ec06c93e10e0a1db49f1941321e23bba3b6c02f07fe16f42e09133107a1db2382d3e1005e214c41983ff0b7644cc2688705043e504c73440d9805e214c41983ff0b7644cc26890510cda0fa431880d927c6504c664862a81b300bc429883307fe44cc42a878310a220f4336847d26464a3c665903b04ee1b1c08788b3112e3f8406c81308edb19b41f4928f0d8e4e341eb4705805e214c41983ff0b7a17048998851107a41443368d0f1a163c1c77a9323251e332c31584c111661c148a840d981b2014c017885310660ffc42a83e90eda0b44a0340cd819a133a3d0c1cd198e19b43d09063105a00bc429885910aa20cc3fc88ad0f0644cc1ff86a50b7a485403383e9253a446488647a18cda418c0e68cc70f4200bc429883307fe16f489986a510aa1e0c42c88ad0ff24854429882d07d221a494e8f2c90d3214c33683e9253a21a23d0c02f10a620cc1ff85bd22661a9442a878310b222b43fc92150f411d9e1ea87070ecd1e862b0885320a24214416866d10d216843d090f11cde3c5c0cc90d31d6214dc0ba855b0e0e3cc2434c02f10a620cc1ff913310aa1e0c428883d08fa4c8c81d928f199604944438869116544368d98f38998f0734663910ca79319b4973510d8cda418c336802f223e16f42e0885310b221543fc88ad0f06443490ac48124294436336802f223e16ec4298833226613443d093c92826414431583e9221a019c2a4881108fe1c3c88c8f54a79320cc899866d20a218ac1f493c9280550767e1862a998f07343369063198e34fc886c66d10a64144315883322660fa4664c1b72805331e14988550f0600bc429883307fe16ec8e5913309a24434318941d236600bc429883307fe0fa43d0929d198e3324a038e8ea83b214c017883307fe16ec42a8783226613448868d410cda214c828862b106644cc1f487a10e0e1524408847d1d254f96135824a95d30d340b98ae8839b0734336941d114621649f284aea83b45ec6da541b8b2636c20e6c1cd0cda20b4a0d885320a245ec6e0541b895e16946e04d9980ce13cc21242758bce10920e6c66d1b32073469e92cb283612aa0e6d41d10b2214c11483e9102209d494e8537039a37946d193b91b215076240847f28374fac8988de49b3319b48318d9908fe11f422c885310661fa482890850cda18a431585bb0e02087ca0e83fd000a0a3414882970692507c1cc941aa83f362c6c785a10ab244740ba81c71b015076268941d282606dc3878d411b9150766c58d411b1d506e69f81b69b33506c002803310a61fa4828866d07d20a34148862b10220a5c1a48701283a0e64387852f253a14dc6e490e51b315076297929d0a6e363c8728d80a82f505c125541b90a620cc1fe9419a0a219b41f488110a9218aaa09c0410526504aa0bc023021150561e7829f0589504e0cc82ed28230424a05c023049948660c69218a81317447d252c7a6fa2254463482d8cda456a1ebc29f24fe203431582c5268618f43728369098620b41eb4ba789362e9a90ac83322661fa4828866d07d20a7c9c6828d051e4ff4408862b26860b1490a80090dca0e9436284c3258e229c092876ea80f16f42e0802f0cda0fa4936847d2646214c42890511066204441e862b2266130c37191e51995500e2a48810a803223c40453ff9aba3cd29f7c66122b54f7e5e588388293356441c413b829204ea9eec70f12d935763f68d5d107141b601d845520d94f5629b92a6a7a73efc14653a786e60752804d00904f14e9616a82d904954e5e84b82c2a7271ecc972533d8cde493297bc8530fd2484610e8faa850317649fe427b850209ec18e51b78d464a221cec4551fad0bae1e4839c8283063c0b5413b85d64aba090c4550281032609d80c90241456e01a91538b8a447a8a4c53702f61eda173c53705cd2ca6594842085630ef4158511380760a049d250c3833a4522856c0230489004e00980af0fc2) (ReplayFast.packedGroup 6 0x461c1bc40c58fce3ccc062877f07d2031a062c199007e1f9c1f480c502c23acc06590bf1062031e8e0939d018d058601780750246068c0b18175106249247c984d1210e4b92063d3ff1a7e3caa028c04f0556019401780510132031c3c09085104220cc1fe84d121ee0f3c0c0870f06f20ddc16e834d21d63b4a063c2ab00ca013c0288099018e02641e7802f07d214c487b81810e1e492475e887710de13440ce88a30ee62094406862d06f206dc2dd82dd223a1d9c14b8d3282570f3c2cb90f70302400a063c3cf007e00bc1f481810e1e031c76980cb031a04ac0918103255e134416e83fd06f2209c41d412b831a032c01f80750096014c7b783f309361104014841f158a28a411b850121d5031e1e780c70e1e0604173834d06ee05845d840c780ea001c0298f6f1a7e44247bd4051807e00bc0cc863906964cac41c8831106e20ec004804b000e014c3b98f931f7a1e24838879d09a2014491680c71f9a1f846a940c78f3a134452587071dad01460cc932b007e41c422f8d5f1f9a3b4c972819d216a02b2027c2ab00ca014404c8225009e1e0484290f6809f08941e787e7005e031c65f8cc30b2e43dc0c0870f10ee21e492488250faa13541bc8377260a07d41d681a702560b943fe804f1cf63fba063cf57044901463f3805127e239c2062c0090096014c795849b1a7e110479a84210cc23eac14f848b0bb24c52028c3e9044a01440e280c50efe3d5c8e080c6818b064499584632796117c149802f1eae33140f785bb2396031413e82830382059c0568169019e0ef418e41ef87fe447c4188661018f4e7474b8d3f1d1903160c8932b08c64f2c1498041238a21fc124885f02cd0146112802f02ae068c02887810f0e1e1484287b310661fe43e88a2d25ca0ff41ff859702ea4f4465f8cc3018a031c26a85bd03de07c43818625114e04ac1e5826f0ede0a641614051844a068c0ab802f1eae165c0ba8cbf1986492426a84d306c204ac092826f00ee001c028839925c909be017822502ea492426984d51eae330c65f85970346055c137839925ca4f34006835307fe20e441b87730fa207c415c828c86a716f41a943998f6a3e4c41a87cb10de0ffc0f893d10b7a0f2c3818fa686c305d403a81ef000e4e4c3e642258f423a520a4c1a3219628b2032c0650556052403282ab044a39949dc8ea70a6e0fa48988f0300a60d2c04c81b7221e1eda1a5c02f0c7244a403b807504d6048c17742259a0233f424f8561005e025c10f84d7107220dc45187731f7a089475381c70a7e0d2c04c870f030615742af85350a6645ec31685a70b8216f4425434b832205a40b38349003a422a112c21f106e3ef438c88311f26135c0bc80c30a6e433486780e90ab2157489383ad0e0e06cc2d387c9111105260178ee502921fb20e2c7a11cb1058641281e310ee446a032c2ab0fce05840328eb327721e84738406582c215841558065019a4ee48988cdd19c200bc7658053038a20e4418883b11461dcc412883d0f1201d403b812302560494135826f05de02640db83cf0e1e060420c83770c560d2c31686611016225466641c59d96014c66e8ce1005e0fa41fe863907fe13542698099036e16ec2de870f038a1e043bf883d0832414431586610e4507160c0870f079e13440298cdd19c2337c671802f0ece106c16e85cb06f23b5461b8661114218aa032c2ab02c244c40e2883b0f121e8472c88390ee6228c0178e8d00a601dc032809921e219ac74c4065838e01940c885bb218a18a41a482bb051d0716898802f07fe16ec0328099079e01040db87a10e1e060472c81c70a7e07143c0882106f20ddc16e8349218a05b4047940a838b1e847468053198632fc0c0870f079e00bc1ff85c10fce01d403b812b024a09bc0e2881f06f20ddc172834b1f4107161f4883d23aa2032032c04105264fd43d08cc51cb2071c0324161855605840e2883911461f9c11241c58fce44c479580530f4239c401f853707d207140cc81630f02414411241638fce00bc1ff85bd07fa134c26a87a11ce214dc0ba8d211a3a01dc03a90bf04ee09bc09280c106a6058c3dc88a3044b45ec79b4161855608942678831106e20ec7de8789226205d47c98537093e0fa40e2853702ae0a4c0cc82ed0f3a4cac26884630ab215742c8870107320e841a483b502c20d840ce86f90b15133e898802f0c7214dc1f481c48837014c268802f0ece01d416e82f3024a0de434a881f0dbe20f43f1841685df0664176922b00464aba112c59d044a20e445182ee844b08943c0905105df45ec74c4225a2623a34029802f07fe16f42dd83fd09a6135426885371982330c65f8cc5008215841f4807700ea09ac13b826f024a0d4c0e282930032471412482ef099e086c112869505221b7c3f588470fc620fc44a93d91166106a3f3c02f0fda1714139883b24c61e2492147e389aa134c43247dd90d613a23d0c02f024e087c26b817f24751e761768199008204140848123004601e4135922a8c730ffc1fe85bb09a2504a2cec21f0f3a2c92155c7a110720aac66388691b5e3f7c1148a551b1a18e46cf81710fce43ea155c7a1107222b42ce82ab1bc2377c330829f2242378a155c8a30fc644c4155459d8f4220c43ee8d3f0b391f763d088311b5e0fa440686390a6e367a3d0cdaf0fda1e843ee8033198e)) (q (ReplayFast.packedGroup 6 0x4c8c1b940d7833248ea053c303061a0a2425191d900960c3c16b82db02aa029c05f8067014a059406b8273005a294465d8aff8cda4c8a528c17f2731035e6318c5d18e60fac23e8dc6814f023c03fc4a306d24764025858d15fe06440cc807f017e019c053830f0606055410e80d718ca33e46688cb3005609cc1f5842d01864e2a06bc5a101ae294462e8cbb04e600b423e842d262221f2528c031024e318c639853711c7030c1f5847d22d1035e181830d0512290c4718a5104e6300415d8c6308fa3bc4256407f86d216340cc819102de476402583f1061a0c2c187808300b601fc03e81cf055e4b5c26880d7043a33e46468cd119660fac46680c3006246aa06bc5a101ae32c464381a1053a2c7206bc21d05aa00c45978c8919b60a741f588cd14a22e5c3c680d70ed52cbe348868f0d0a1a4c29b80c30ab221bc7ca8f930ed247bc1f58f4695ff0da42c68199032205bc8ec8ce919aa32d42d0853715fe43ec2ac4aff809621bc4398f951f261e0c8f78c9300b6019c6348d19153b10b48aa4369a3b2128c1b48a9d0cda2bfc041805b03e642c464b4aff953a31b41b4866d08f2476425180bf00ce34ac9d8842d0b7644342058cb6953b344c1b483cf06160c0c1ed804323b2128c05f80a500ce06dc5d28295011e2a7491d866d079e0c0c16c830f05aa055457f8591095a21643fc92e704d64ed41254a9d85ae0b545978a9d06d62cea57fd24903c6076c57f52499502077c5134d1387e2344c14a807f1691344e185830307b62e96347868505ae0b5438b8ba499df32041398d24980331cc1398d1886d333bc8ec84a31a2633a4336924918ca0da41b9ccf900ce02fa1b4c66d00860b6416b82d5276249b42dd885310b23e1412590510ff209ac307862b05920dcc1b48c00a4930fc49fb8c8d010633e424188cd1f2a21442559243884e2d22915c5bb20d1344e677830b06060f6c689868f0d0a0b5c16a8717174a0b54047922b196648ee27091a0a4570b7c0c18ae69a271c2468952158b76236a8ecc3f1008641ba8e6c4e125ad08ce0188232810700dc04151cb90a24baa8d1c30b061e0b5c16d8165239a4f2a8c7c34d261d42ce16b82db033a06840d58cd92166352a8c3c09d1f2a214492251819fca31bc2168d429fcb10bc7f2517188fa4a82041c2d905b60fcc8c0407f80fe020c83751538186465a611c53f03224f2a609c2d705aa304c8a98c2306ca303a8a9c2d705aa0da41b98bfa98270b5c16a8c0918260db461c513b82060ce4084513780164a9a7d3cf931f4e44ea0a0c0cb06b205022afc1810abd44a635d8694a24f165c7be5121a7aa214288fc65f2761446e2dd91b0a21b014c45c844322a9442626892d6a1f7134422692d6a1ef162c27d858ea1eb071c056461580a610a4429885110aa20cc41e878307fe3d6403b85bb0bb209ac30a50e7843a462c8738290a1cb1b7c34a50d3869a3b12865c0cb028142d629b81750f95189e3838626a11b468c411508b8306157e387855ea10f2064823507391362082375c6eb0c5141c64ac822d12c908ce16f8232a0b71c6c2c24187806a061a1ebc03507ad372e2458dca91a30bb402288d0a04747340b550038722041a7e2c1a11f8a4b92468c3ff07fa16ec2689410887f018421f88d09fbf11f493e4fd39ca209fc722426584c2099418e4fcd8b3e364a7d3c34d1f4d3d462208f508d0f1a1c0b34fa788b2435a7a8c5ab26dd3d1e64e8c9f0d293c5e2408e509d7b16a424890229d0306849724e7b82961ee220fc445083d39be17691710046052c0804d5fa0b60ffa699c3bb0ca93486030839c8c730b6c31c4d1d831e44da687c35702d5342e13f8e2299d70f1c2c244cf85aa133a673c5d92641337666e8f730856378a66ec429085e37720c3c5c5231613240ee4145830e0512425c709109533266a8842b18f1331e2d388ad10b24b2a661c1bb224932fe383884a986f179c8d98499225a217c30d84f10ba21b747d2901f23e12b167de855c94ab01842114a4b837e161a453c68d0e21189e32e8626911301347a848698d9619420e5c1cb259507be33481ee828b032c0a248658b8a11ec3f6485f88824762425c65d0c5521168f892dc904f0d240b248258cbe18aa410c65f0c511f8638d87e090171b9c8a847e3a51612aa3f0c5d90c7d1f2e38390f48c6f1b0c36286368f93135c6c847b985da4e82179c6db05e6138c35f47b7869a4d823dac53f21c91dbe0a5906c8ecf139c293472387aa07d231cc2d5020d1896335924c8b4f120431d44cf866a0c7220dc6dd0a550e8629b918e87330d3493f4379832604021bbc53707d221120dec49f037a02b21b0c661043e3f0c878435389c60bcc083434ba0e618ba173c71b0b1109be10f8b9504dd0aae273819d23c109be29b84d702f21562009c0b1002508de36786cb0b11089614f821d22b9036603380d883df167c25741c5828e0654176810483830fa489e41a78e1e05ec2ad416391663f4c9c7416190da1ebc9c740d989e606f42d58589084a193405640c78a6238c4740404f9c6212aa009c013015e036402740c587920dda032c3ff1f8618b2027c065009e3c2c062889b22f63c3a062c3e923824e747868d3f1e050146387840e809f0aac032802f0fce013c0288f33018a02641e790f703021c3c75e88772492068c41284d11d66) (q (ReplayFast.packedGroup 6 0x3eb601682731f5910e601e843900c202227c7c74521650bce2e882f281b3125c06c4353808a0d4a7c6c02b21dd3d562d093da9ea70fac9304f4b891e3e327a1c0b30025344e06591be81931aa4689405d80ba0322392c1170e4933fe02d8cfe9e3700d485b4ef38dea11ca73fc4872379102e4668fb5081538ce0618179208913862489388808f011c0a384e10ba934d60a3803f0ba9042e32a864f052e17640854cb9891a3e54406800b09dd169e32f85a68e47122c91442818502336203cc0790e4602bc7194723a20e026439184810cce0a8c7a48e3711361fc49758825058a1d5c1a3472380f232e403c87231a6a3d0c6e4c451169134d68838099002638cc2418d349a6f214c7c788509a6b441c04c85a1254a004c71b8e328e473c6c03c8723197302dc77947239eaa01e413f8f4b220e026423e87231e8611e446d85bb0cda441c04c92d9265d1c8e883809900f2004c719848304fe3d2c760883510aa1c8c9e3456f805a09cc03b440b997209cc213926903b901e688380791e86004c7198dc900f23d4c7a140798ade3d546e49107013234dc69a8479008601e47198483009a19b42058427085a490c7c292d71e963c6c35c84db0932484c1398fa51a5e4ccc37b829723f9102e88380990cda37248f780798ade3d546e49107013201e4216922a80f3441c04c80b11de619b48319107013237240588ef30cda498c23c885310aa41443c18079024e39fc868840aa4c709cc93d456fa20e498c71980131e8615bc93dd3bb1e3515be9318e33220e004c7a180b11de6026432f8dc904e600b49918f4b08f2441c04c856f086a39fc7c292d719b24b3409385f509f614042d08a48a4c7441c04c865f1b9201349318f43234a0a8c3c6926b20a2109c13652639b92013488380990cbe10bc926c2a724d5492631092129ea7441c7a9523b9c6e12aa915cd3f1e9547d6451935ca3df32cc7194faf88fa10b47d75161a2c23e8a8f5d01f055d4796327901f1725441e8f28f550ce202ec77983470e2a0f843359106a3cb198405d8ef3068e1c541f0870707aa168c8ead337187546f61f591d5109d46ee1ea8346a35b1c1c1a351ab888e4b5a84bc047212d46862248d3aa32b10f469d518d891e47aa8b4d18d23cd43ee383870f068d4366388839aa1af192c8d643c387860ada859c7390e8630e2858c33d239d425e2239096a15705fc8fa4f91835a208c7c8920ca12f138458041418a860502824d0c51f8b0d2493f4f8f8f663e547e24f478cc243c2778c66d265e371e44e88529a870a748bd88af0c4934ae0c8932a9a5306849064d1981ba49ea68bc751274d200e170880304f1344e19280e305c933e636285b123c933ce02282ed04991c8e33483468af715ec2ba8472899b168c391411b899a046c0694ce98f761fbc86b419b83363d6266dc13f037e46ec8924cd980ce126c2104cd58f66057a65cc273197132ee25090d91f0d050e01c814298c714fc16b82db18c532e68ee92b2996f110465b437985aa0b6c01f8378996f179c30d4cb5885e46f49654cb38906013499c4c6585b20b6c1f9933a98bb0b5c16d8c5c98c706ec0b64c5d831605925d2d0ab0585290e14f8a4295d3425c99e4615805e1852521c29d194d01fe214882c80b701fc041805b015e290c6798cf901ae3232521c05b00fe290c0578083006e2ba45288c5d08fa2e946948c990cda0f3c14e90b32691317688b8c9c974b0b6416a847d01ae325c33693c710a6216482887f90c524f242dd93e4967723347ca88510cda4f1a574cd171a32324c06bc42900b2035a528c03705b20b541499048948701fc041805b148633cc6a1847d14a202bc64c4a51843a0a7485980592329290e25180130cda20b48858429053a32721b4c29d2215035e336829d24d50296217882c80ff016c25180bf00fe004c637407f8946016c03f80bf014a023c046836904e64b0c16a82db0026035c33691a102024c8c2808d430a2e4b321b4c0131a2d029625180a5017d035e187830302aa0c341448cf31a2e31bc65c80a784e62942052c303061a01fc144805b09460b6418782db002633cc68b8c6f0cda09cc016893b2646350c0338029007e055465c8127148501fe02d84a305b20b5402080a701ae41bc05f80a506d209342dd807e86d30c2c18183db05ae0b6c047801302ca33cc6948cd9079e2ba206bc0a700b6128c010836901ad18262418e3724d90da6236830b06060f6c04780bf2796004c6798cd91a5205cc1e7890a81af016c02082d905b600a41f9918105aa093412286030c1219b44e540a7808208a402d82d905aa0b6c1b18293049a091430186070c12029c01483f32302272c4c789cd0cde0752053c04105aa0b64149824d0b76016c03fc4a3017e019c0098cf31676350a02dc2d905aa010c1b4805b0526174c126405b86d2010c8ec830d06160c3c03f80a700b60abc62e81cf174a035c6748cb51926335414e81710342023c54b4ba585aa0b6c0cc807d0201035e0538ba501ad31760c891a2974b476402d808300962e9464e8483053a22ec600cf8f23152e9623c8b97a42a2cee23e8b2f8b424b8a06bd1d9014e016c041922b196633e46468031119a2f2c3c940a786d2476406b80a7094633a465a8c690cda02fc0338d1906e710b488640a786d2035c25191d9014e3194139802d0cda) (ReplayFast.packedGroup 6 0x30045b18c7f9a8246025b1c30d061e2d8a600c1b7061a0c3c6008b631931300632d8bb9890648ea5b1d1d91a8201b2122c245180211fc5dc859916c52ee66568bb9190930066528c7f09062ee671b93b696c72d8c2178b2296c72f6c62d4b23895e2b1e4298557a0a245ea122c30d061e09148ec806d086e4b5c5a48f8509a216ec31488a11f7a2b1c383859f0aad2b1e6938c8514a300b42d9c27300c5132e13982d989064cca122cc991a9e4ce46a541b78162016a089c6711ac6044c0098d4523b2019c6a883eb0e0e45ec44d88a1273a3ef46ad8245101a06dc6118cdf089a473496b8cc109a205e42ae424585ae0b6c297853725a2337a089c03b0ce231e46b1865b05b20b546508261009a044c04f93330f2609ac13987f91a3e0b1402083d116460912089c671194212242468d511a82356a01dc67109960b6401d82d5050a0914186830b06060c3c16b82db14a202bc1ee82af016e023c02d8cff158e328404c8cdf053a044a265c671015e09fc2d984ca8b9b1e6495245b3816e016a265cd511a3e3284263c29d18022332130c29d194109764178015086e44b42328621080e1024263912284870ec40868fee81f3167c2d18efa80fb0ce49a28389070e0e1407c807d0422055407e825c81a7168c2cf85951e1502062bf8b9280fb053c07c826101021aec9a28385070e0dec19c82d50b660bb4121808700fa0254230846307c6483c1dc80d302d2046c29140d3899617340694b2187ea0fc42724b1f964216122e6c315077205a427285430b9908e612182390d760b54907931d26fa08fa2d9c0810672052c7f4423f8dfe12a207cc08101f24d6c0a5808101f20ce411f821526e503e610a8081268a0e141c3833916c603e49a28385070e0ce458f85b2971b14fc86545b386724d141c38385010208545b1851d268a0bb407c82150a26020435d833907c60ee41dd8bb90b66175c2838b8c96c73fa4283815504862d8a5e1c3f10bad2c7e25e821507c6141c58f80949773098430d4b63817202541f18b1f977216ba344c3310dad19161f883f70bad133e5da80be84c34d141c283870712147c28c825c83ff1bdc7dc40818c8a14649a283850422191407e92d502320ce40aa80810492009c98784cf21be471403785130a0208a435e838706f60e242c68095017202bc272845f08c607fc344858f04c22c7c5b18f131e1638642cf8bda96c72f0c5b185a11ef92f0e38385a31785405e82690171cc141360ba817f1cad19169a28389070e0e1419c864501f20254108845f08c611dc12e932d07720eec8264bb988c6117c1dc83bb0b1d19169a28387070a0e245dc864504b94d2614e93488c8b147c19c821102aa4b549a28385070e0ce430c861d0422400404084bd265a19cc1dc8645209a118c04a41f58a9e07d25dcc51d268a0e141c3838904b92ed623b809484bb09745da8bb917852ed62aa855317692ee62a88bb8a6fb11b40144261876e09829b9cd1507c54dbe1db83e2a09b41342d7532d842a0f8a1aac3ad06a9402648680289783119c9964bbf8662094c13c4b63973a2d8c5e08bbf04a60cc4804937ca6c308541f0535d9a2a18729a2c21107c12e7e330829f173d4cf67a180bea677164c5ed53398b322f6a99bc36f26214c5622f84630b1507fe0ff9022a6231d3c1a3530f84460922880c45f084140b63859100a0470ee40e74b8d9602101c22f84632059133e36583bb099d073e56381ce959f1ce45c64ac7a0460592469c5550aa627521e1c3b506b90d0e33686611ec909765648acf0a9e2b1a12cc25d04b1096e12d80a907850c5e1a192d5010a0c5a1d9c6e911a60a7c1d95109884e4422973c21d26e60772839d3d520e54b960a992a8a5b305fc91e50b98e0e42e2951c5a91d213ebe7ca880d013a14bc951416188fa00bc21580531fbe3ebc429885110aa20cc41e878307fa4a3c03b84d3021e0cbc0b084e882170164244810a97b7120c71b92a497a32f445eb874b17b504fe09f841aa5931fa4408829f22d54a860d5918c977708ec5dd425984b200a2946c69b0da94a2e1b580dd270147d637a872e8aaf155c315845923e949f61f491c0a4f714c471852658d7a0932931cbc508e549861c78714a49300b403950af843a18b48578290958b2b1445052458d021a2c2eb522b8afa074a905c3f3092211ca83fc4111bb5345618883050511344605d8d11017236d2688c0bb1a223c4c29880b31a2a387273fc5311a2b12348b94d118176425c78080b91b6a11dc0598e1d009a0fa42498d151a2216a42298d3b097e3c5432d848f054646949af878d0f1e1e5438d883310221e0c41f8e7f0a5e41fc784440b805a102a674cce9114947be6748878a3cf14fc7fd9219039234ac93251cb890634dc9224a4b89064a3425546dd89e6125c0a385ab019a110488c8f51264214ac27185e50dba1a548f8853d149546fe906885b1fbd46f6419920aa2874a9c8e551078a7e4492661c5ab0a7e330a877cbbd1a5d42de02190b3978a11e424e8848a0c7450c074504580a63eba7edc4f90a5534f6231884987e221249094bc588ca4922156c2ad1f0d2ef62a1854122452eee19b8fda97070d347564b2784e6199c5c14b2188d211ac37f4b1f963e2eec590856d17892c7e5de8b1f0ac62c9a5dec5650ad22ef2277cd3d10b613ba7dac12723cd)))) (q (q (ReplayFast.packedGroup 6 0xf841e889bc9a4f14c438391de836f06dc1614d178d6e0bda686c273005a2bfa677c0c30a6e135c10f8831106e3e4c38c8fbd252d336e23e842d10f9335612b86351155334e1298cd19026232c93c481b875a411c0d887c71035333e1dc81d69997120c8c34cb399b614aa42bc5930a62215a64ec2a7229932660308445011131a61398c6898db1b941aa44b5892612d42394c3f8152402a61ed0d5254930de66a878c967717ec86f45ed80d617b421044a7a1aa129a143c2871d422cec9dd8ea296772cec7a18dfc967730dc75288cd0f1a1e3c7ca88330f0620fc4288b3b1b2a30dc75284890856332c2ec802f00a601dc135926d1d4e0ffc2dd8453187e185c3388eaa96770a1c7508c371d4a02e46e48ea31d4e004c23e8b3b1bf930de61b80b9186e30f47538c3704fe3aac1518667199e30044128f4917b61fc416287571d5930de61b84411b2a3a9c33682871d422d247518013085e32cc6fe4c37986e02cc6fe4c37850e3a8423b8491087a36546698cd1187e3aac33885e7225a34ec9588c3709e2141412386132812407a61fc04d0cc24694151935f0f1a1e4c82887f90c560b1439f8eac847b08f4309428190b222b42208280974b2e949084aff809a4724959428795fe109c1438d95005a09cc61f8ea31f0a16ec6368ea7192f19b40314c859a76179c9cf4c6d98da3aa42138f850b764b5c2688ead18df14c48c887070b2a3d3c4504c6d884e3e1423c804307e2334c6688493242616a442484b30dde1bd430185ff1d5a1c1c5c54c698cc24cc261fc2871b2a09cc01685c51d5a304e3358062850f2bfc2138cd319a202e4753866d050e3aac13f8ea507d610a423e8ea31f0a42dc2dd91391d510a1e05c8ea715fe109c66780af1bfa3004143882124d23a8a600c2a30cda226c45288a30c6e21743fd88591e960b143a592ea964f30047d14aff95fe3a8c3f38d95105a30fa57fcb271d4a304c6ca802d04e631a457f8ea698d32c9c7528c131b2a014c139802d016601dc8ee8dfc987f02e47534c13982630f60578dfc98272c9c2638ea4964f10dc7c285bb164e365405c827f1d4e3aac410879925952c9e21b8f85005a09cc6098eab0cc22c9c9988dfc964f3aac0598cd91d4e17d42f88b26982716ec21b93011bfa4acc3c0905123223ab25eac0dd0262403495c4bd1865a1a740f092711fea40ca5dcc3bb17252dc61768045282d2da626080e309b12d8e29e858495bb043c09a4a63870e4d52096c0710259296e358935086771ac419d82f881eb03d41c386b1244d296608681e324dd213e087813289d7043c26080e309d63fdc09942798d4e08b456e82788cc71204331912a8e2710ac6654691890e213a2b9c48f109d12ce249910488bb48c488492328227165c8f0403b96c602cc2598c13007617e42f8845d194e044c7c28a5b1925117601d830d0d2217bc041803b0be217e42ec8c130cb6117464082a3091e18ec454905102263e14634828718dd117601d8c130cb615cc2f885f90cb6044c7c28cef1a4a4b0c22e8d4c89672d8c22984b28ae70134826827314b112ce61e8b63007612cc2b9830d06160adc5218a630e25296e90e8c988e2732b4347868506160c0c1ee871317aa325a2b9c03b148612cc61e830d061600ec15b8b630ae6296c531c0bb0d1e1a141858303061e0b5c16a83e302aa066486c4573982600ec5b1865b0ae60b14161827314b235a41ea80bb1a1929668d2878d20a2352c65f8d26896730f452c84b294b73214347868506160c0c63683dd0e262f5252ccb63061600ec609830d056e290c52c8c81190a3d2461f4a5986161a3c01d87310cb615cc16282c3079209cc52d91a50f1a414425e8a591a4e2ee47d14a5b8cb60b141e4830b0d1e00ec3988d690c4a29642d68d0c8ae71fcc3f890511f2a46948bd8d6889672d8c1858303096602ec1f144b398b632b401d8ca716c60c2c347873118260c3415b8691193a124420e8421002a290c3118a590966482c2b9939f194a18e438e85ad190e298c0938c8c94b32f445b4807114c629643a58a5a96d32dc45b4874b16d5327662d8cad00762d8c185868f0e620c3415b830f00da327452184bd17a210ac8ec8c98987f226c65f4c3d81722d8a609c03b16c61a3c342830b0606180c30687311f72304c6b48d1707ba1c4c69c83d10e1212f461f8f8f1879345e020829327e92f561e8870917a9304e32d803b16c617ec301860d0c1e3ee416a8d1709221084940804b06161a3c398826b0606413425e829307ba32b434786850e26325c1e88709182630fc3a18c3ca09b0a8c24793329a2f196c5b1803b0c1a3ee4142830d06160adc187806d148608a4135830b06060b5416187f320a218ac02080bb20de0f8c4c289711a2e25ca7dcc30d060602e414446e78106354231bc4811136217431b88a50ff63e541518f4b1f6e02841629343075244dc2b593570dce4ba26b1c4810c6e3e541518f4b1f6e028416293430dc20ea489b856b26ae4ba26a7c5b11117224444585c69a9743440894c7fa0d21e342dd923e9803226c7df921082870b5416d8142977316ec0894b63807619ca591c62920a622ea0aecf9902ba1892122c29d0c5222bc16141b78fe61fa48c5411380824e9201dc65b0076044c0db824516c60fe463f8bb9195a167c5914b638cb600ec08981b7048a) (ReplayFast.packedGroup 6 0x29d22a7c1d90d021a341b18a7315b62be43a792b90a9e23045768ff326e20354272860f0c063e12539ca6b148929b60ec86d494d7154c5a38c05149b04343fbc69f20511b5636883b1071a0e2c1be836307763ee43fb8a370cfa2b6c57c8a2515621a7c3a7810d0daa0754464827322bd19f633e8a458aa629f251bc3b107160df41dd8fb917f62bc453a80dd021a28da33ec10d148a154c60243b187621bd437b86810d1a0eec7dc904107c208441ee8309042e415c33e876d0c92024c526467d8e5619f2534c10d1035295e12a82571559293e08692f4949b11cc53f8025003613e4293c1011642149a524c6730976186251fc64324e617bc1f98761896a19ca33ec0bb0ce50ec61dd8fb9203641041f082110402419c1ee831f042e076482b83c906b6435c39885610c860ec453c8a4d0b76407433e8761189e2c3c2a98c588ec31d848d6836f06da2b8a3b0cb1116be2fbc5ea8a908cfb2e145bb8b9114da28fa1d8c3bb1f72406c82083e10422080483390d70e62024c1ad83dd063e085c0ec90570d8a19f43b0901d0c020ec458b8a4716fe2dcc5b387c784ae29221d8c6c504aa1fdc3e38c19180629ec5e78071059a04341d893528f8f095436287c717ea29946028071021a1a6480786d68f8f292453a8a250f8e29f2524c2cd021a49e451b88bf01ba090c5694a4581ba28de93c900d02611fde5968b45153628e45a3837516311d8631887610fee2cb45a28b41153628e4459822d11223fcc68c47f784aa1b1431887f7184e300c53d8bcf11660b340868a448fef18c43fb8bfd11661a6ca0047f78c620b343fb8a36948b0ec48d44a3784aa1b143188a7714ae23a445983b11fe222642bf8813022229ca3fbc2cd04aa1b1493c88bf111e090c4598bcc8ec31b1458b8a4716fe2dcc5b3869f059a095c12188088cfb0f2438d83bb1f72415c80d904107c2076410b821107ba0c7c86b873106b6158410090670c8618c451b876101261b2c01d8295011a4bbc2e5867d1fe2009c25485d11ad119f61148255075a0b3c36285610d9615fc0ff87f70d2e174433e8a45021a3fbc3fe82e505c203745864a45951a28bc5438a8b0f8f1d3c1ba83468cfb29ac1d682cf0d8a04344098301113221b43e385dd036219f40ac84e915bd1fde12a86c51166226497a810d022229a4459888f117e22447f9822d0d4e0b841b5927914651d861d682cf0d8a1fdc3b08a4515762dbc5278257021a3e849454a458b760eb416786c5148a2874556810d04ae3342522c65b06d60d1c16486190ce21fcc3fc84270132414442c84af0e9e18aa3fbcaaf148a2de45448b648ec3196c536834705921fdc524887b15762e242a98760949328fc55a8a4916d62a2612b880694db0dac1b68abd203a2ada51fc65b068e1d3c16487f320a218ba51bca3f15262c6c58a8a3706d62c6251fca6d151228fc5aa8b5b154e40742a98b60947f28fc5508b4f06d640741a3870716ad28fe51f8aa3203a2aa49559310947f0dac1a3874f163228fc80e8a4096331a7c547c0dd205649e2544cb3716622ccc54c901d266e2ce2536c8b31122223c7f988bf14da4d9c59b4a6d8d4e08b4170836b24f22a9a526c7310c860d6c862856121ae29e45268b5d16322cd45528b59045a4012526ca6d15722ddc5268b8f01ba4a2c0868ffc94db29b45478c5715122fac5ea8b0a951f0eb41678bc717da2c3c547825306d60564945810d19ae3e825e3c22d178e40145184bc78d820eb4167810d200a334c56c4a6d978e30445718a6d17ab094c4034a799f762ffc53c8c2b15ea2df460e810d0d3e03745ea81310e9e1e9c6168ff30dda4074172822d18493eee8338b429f730cd41c283dc9f1f120c69b84ac9e9f4694151848f246d3b3e3f99051197d3ab619291a8960300f45804eab89f24b4c2c545cd8b3e17348c84ea99f2a20340058fb69d4f3b1c2158ece9d4b1b3c366841c9d470c2418281d69bfb03941714d95a006040a385c199265518b616f80311042455c07746058e1618142dd862d07e2384c6ca82931c1e00d49ef87ec9b2b1c2c30283f11c26118400d83f5012a06646f684d72326258241dc2df04e63eea302c3f11c2618b43028e0f0fda20e401a883b179535a619a833d049520ee1f88e130b8a383c302c60507c20a4c6fe4789871a0f82302c3f11c2618b43028e0f0fda20e43c4803517951e261f88e130c0a1714707462d87e638541f8862d1c2518166b48d950c091d9e2e884a88c0b3a8c1f88e1307e63854302862d885210ac70b80b91add18163028d6f0172385c336895f0c0225a2302c3f50ba20fc42dd862d09ca1812316c3f11c2600bc00d846107fe20e4451809503323844387862c8c0b0fc4709802f07e6385402985bb07fe20ec3c48075024620d442a8831107a3a9430284531c2e11f47ef928f0b221d9a752c3f11c2637b426b89c09d4735a46fe8d9585263652750d1e91f9537f61f88e1307e63854013801b04920a146b780bf0856114c4af4d959c220f4470e4d698e160fc470983f7003600946b48e0f0b8a26d42eb86b90d763654a068dec9b2b0fc47098d691c1e17144da83f70bae1ae426b89ae9ad31c2c1f88e1308c2009c00d83f526560a4c0cc8ded09ae26bc6a6c4e50ba24992385c7150e15352ea0088aa9a73114c4d6470b9c2238743858e1d1c22)) (q (ReplayFast.packedGroup 6 0x381a2bdc3bb014e1bdc338873086031b1c180886b09d9029e1d8808107763ee41b1837d07160e340558135014e15ea2bac3bb0d9600ec2ba8649263115ee05d857b0ce519de2a98a408c831b9440d458382b2206a2bad2030159149e2938333065e2b943068aae8a4f1b1412b8a4f11321774455867715c20a642ff8ae485330b3c36086d7117e0a6412142fb864e0c8c519860d14390176272805d02a60e720d9c29d03650a9608683ab059e1f0417d81b3160e0a94363824283ab0c949b840a7842e0eec2a783c9004a006c08080a70eda1cc434086df1642075448988d313f107562b081d901f2154449588ef02b229a207cc8e1214e241c48e890f064a29640718ff526e1029e0108169059e18c4321864b1f0e029c07c8551122e23848538907120a1b1412b83ad021a0c947f68a58839f039406f88e681f3029c07c89370aa623fa07cc01b004a040407c891711c2241c482890f0d8a095c1928b21149e1ae444c88ab122903e600d80250202056407c81cf0aa623e20e7c0dd0aa6266a07ccdeb0aa60a744c340a7859e23c44f8892f1326244c4fc897d021a1b1412b83ad064a0374046cfa126e1020609a83bb07620e2c7dc86cb00760f8c183833d011a024c0e786730c96190404081d50aea2ee2040c3b107763ee41c5838d026a0a4c0468093039e19cc32486410c96190c1f18341067a153c365803b0102109c30085270a5e2ee437b853f08aa02fc056911d1e86007400f804b020216e40ff86bf0b06113432d865701f219f477d80a71e4503e67458e6d01f209cc55a467d8cfa3b848868f208cfb19f40538ef88cfb00ac9d64583807645f46c48d9b1b9a373c6db803111c516060ac81df050d149e320864b07760f8c19e83070d9600ec0eacff11976008409080be810319cc320864b07760f8c19e854f03aa02047f88cbb0042022405f41d587760f8c1a0854f0a55073e1dd83e306820c242a784bb097a075433887310d021bdc37a81ce896b2404483822d122907565dc8fc70eda1a3437a8a7f1fb5073e25e84bb096a009400d852d02022c8209ac3b107160df41dd820107c60c2409a81d5039e333c01285810af5075609a864b0c8608041dd83e306820cf418f83090156153c1d8838b06fa3ee40ea835b0b02160c3da8c4b0a4e024c3258643059e3fc4012801b07e2040432b8917122223844828a57120e043c1d58cd08caf3d0c80b452787763ee41d8838b0a9e08041f18309026a07541ad85830afa16042b0834106c6024c7f8899911ee246c4fb89e901ba1a2a201c6a7045a200a0eac6490c821cac34c81d2826b08041dd83e30682153c1d8838b1f721db439880fb0806160c34080250036149a055c67d026a08041dd83e3067a0c7c184854f07620e341c5837d06c63ee40ea86f50cae075c0e980ab0d33024c8634657877604d410083e30cfa0c7c2a783b107160df41b18fb90e56100c474898b163224220eac35b0e6216042be858303aa23a42bd41d583aa2b6c5fd8bf903d2043c34c41d58d3e2a3c321856115f22bd45788ab115de1d3c32b81d5082208b4575860115e519f61dd813504020f8c1a0854f07620e2c1be83631f72300c53d8af701ba19f41ad85610afa160c6108c1b0d1707a433c467d87620eec09a820107c60d041be89a70dee100c2bdc0931fe1100e37a86f70d1504d61d8838d07160df41b183bb1f72100c2bd81351806269c5a28af7185e0b3419280dd26e21ff433e86f70dea1b545e782fb1856190c3b092728dab192c345c7610ed919f686b8731179e190c61582fb8d8a28da09ac57b07760ec41c6838b06fa0d8c7dc867d0bfe1834305813505fe0bec0868b2d162e2a6c59e8b4101ba01c413c41358682182c30685ff2002085c0ec81350d162b6a09ac7790daa04d435386a318511b561928aeb0daa30523bcc32515622dec36ac0dd1ffa4e0209ac32504aa01c409a88030f4e08b47f98af3185203749b8467d8bfe183430585f716fa305c5ff8b4315ea30b46128071045a037408691b68af70ec41be83bb0a9e100c53d83412002085c53a838b144a0e3452244038776153c1d8838d07160df41b18fb90806435c39886430af6076410b86d514ca289453a83270cf91b56360836306661b5456d8af515361f1c56946d586661a6408687788d330ccc3fb868b980a154c5fd457b8776153c20187310c86435c1ad83b1071a0e2c1be83631f720f8c18f833d0d1628e425e86d50af61a644924a3994722b6c33e8bfa94731b041668b1915f22bd454d8af115a6295c3a78243117e4ae251bc25704851a2e4748a250af619f453a457b8c82024c2bd454f84223ea2201c3b106fa0eec7dc8403064e0ccc53244038dea1bdc34583b1071a0e2c1be836307763ee42a784bd042e0f8c183833d147e1b5451b8a4714ca1a7c47486f70dae40944608229045a3fcc53b8dfd248a29c433984031fe128de34c877996322cb234cc1db021a1fdc5b98c050d321de4098813501be01c45fb850f17e91b5656d8a2515ea2a6c55882550d3e0b3436086d7117e090c9948ad28a9f0ec41c6838b06fa0d8c1dd8fb90a9e0f8c19e8a370cfa289454d81e30da919f65268a3903be19f2526c1e914d528de1d8837d07162bc459f8a7503b628da2a7c3b106c60df41c5838d07763ee40ec8a6d0a9e2fec5788b3f149a) (q (ReplayFast.packedGroup 6 0xfcc7b08489010e3d9c236846700563ed4093877f111206ac9518f6a83c31c544de4087894618241f880871e0219dc33c408787e60fc40f08f6108fa021c32d83e70c2a19f4255885310aa1e0c34c819124a63b2234cc3f307e23d8423086e48cfb18541f881e107e63d84043865b0d3119ee0578e408c2b182430a41e18c12078430ac34707c20f3c30a867483c30fcc251801303c23924043865b08c219f433d882d26563cc236ac6cd062a0c64365907c83c3021c25186730c6210a438b834708fa196c9e38851107a3e5442c87f900261184013801b03c21b8c3b08095033206441c386d50b760934466876c8ec3196c2368025011e0df404082c502d60a5c5e085d90bf24a6c48681751c19078604384a30ce618c42148717068e004c30480bf0ec21de44a18285010a23b40f081eb237e1db23bcc47d010e196c9e388511f2a10a4251801305723e644af82930edb20b471547618946004c3048455017d1c5e3048363079e0f84371c9ad0c02183c2fc860b136a25044db89bb258e22ca36ac47d08524f1c98f802f0066364c72f80af1a6e37ea043c4a30c120fc436a80871e0219e600993910c09021e33686d51396128c30486790e2e004c05f808711ea1b8c398c4610036009404a891903b6079c49989b906fa0c2481147178cda19e436a846107e20fcc7b0847d095621543c186e30dcb4cac3468f291c8202bc7d68dd48dc7023c4b446d58cda0fc41f986770cf219f47b08699885a37540578e410d1a064476485a11f1d1a361f983f11ec2118499584c71e5119f633b84a308c20fcc21480131c9219ec99583691e6119ee24181911da234dc99746798c120d1c1f083cf137119de30483f107e63c242148f008ceb242c320c08f12b918560c083468c130fcc05d86090cea19040588e4f0cda19dc05883f30176182433a86411c92393c05b8d7f005e11f41f389cb09561f8c42986150a3627d42a288108cef02c41f980bb0c1219d43208e491c9e02dc6bf802f08fa32ac1f3865b264612ac0cd87e3263e214c42886a520a220f494786730982204431586310dc633e233ac0b719b919069c8860901760fcc7b980b71bc619046988f368c83182405d80b71bc600bc1f98f73119a1e343c788330f060ffc95985bb04d602ec1f98f7308da009c00d80250492023c1498f19068e0d240b590e08c6f199c9e3460981760fc47b383f31ec202c405b8e410c1237522efc4d7257505de0bb803319dd0c4e485899f06de26f2184c3090625107e030841e8b6f06ec86244018f1a20cc200457f8a621654458457ba52a45122bac29d1c7d149e0838d9524011366246853122dd0d2e96b8f8509a216ec1a5855c882710dc89642fd8b62224c41482fd11550f6e1dc81fb07b5075607181d487cb1bb41c783e487b30cf480043b187120cd48e743518526163217fc6610c6e209217dc6f30e2d0a964c38751130904b619286a7045a0b9413c880505fe3f84096428b865e4d9a0d9c4c1109e1e2c26c41af864a03743518375204d057e087926e826b0e041a3413187262eea070c159035e1f143e18801102e0b8c33a835481570ca42d88255045a1a9c17087fd111e22cc2ef82b9090e18f49fc862a811b085c1f0408187763ee41d883630716153c09a808103b2029c5dc857f0ac2038406a8131011a2a7c50d8679153102361d8838b014e2ee42bf83bb0dee1cc432181310d32153c7dc80e1020a035486b85610102085c0ec80ab059e0e341b183ad036628d45118a21146228ac0af8257022202320d9c1b305162b441528333065e2b945578515209d0a9608682a51ff10a2e19281d50ffa0a9433c8ad683672b9c33c8b0882630eec7dc83b101c203540538bb90ac20e34040857f042e076409a80ab06c60bec0d983ad02b204342c181b10cf61b943e287a910ce13a40988325181506ce5dc85610afe0eec7dc81b3167219e45a641b387762ee437b87310c86435c2b08fb90366154c14541b3977215842bf82cf064a06cc0ea83ab0ffa154c5a88b4b0d8a095c0878fee85f70eec2a783b10102085c09a838d05f6038406a80a7177215842bf808103b202ac1dd854f07620e341b183ad02b206143de88150f8231b40d881111509038604080b701c10bee33b8a3c8533397c2cf8e5885172cc46078159021a19020d9c6791655057e1dd854f07620e2c7dc8a23014e2ee42bf8081042e0c8c50e860f209d03862bd803b0d960eec1d8808107b2029c2348bb90afe1bdc39886430cfa18c409a90d70aea15841c5838d0a7e14bc0ec80ab059e153c1b18fb90cb60f2414986490d1a0d440d98a9f14362a9454c88fd152e043c12b8325051619e418080c301c2104c2db815e83670d4434c86d503662b8c5888a31064a1a8c15282990ffa2c3c17085ff0c1a2c2c1168ab883670b3c12b81b3144628ac08882fb102622642f088ab082228bc3008a288367149c0868257059e0c943d187c503651b5634c8ad114422b6456b8325021a1b54527889910da487a36ac2510512295a34cc6c50d8e2c1a346c68d02f239c46fa84c71d191a360ac868d08fa0fac0bc8e3111723f34256468d8d1a120c9a4468d82f237ca33ed1f108491926324867d1b3a3ac4702868b84e6013424193348cfb19f46cb86091bfd19f623e83eb1022131c42988b91ad919267598ecb098e) (ReplayFast.packedGroup 6 0xf8447e803b00d211bc236801b0042119c9a5838506fa0e3414980810e9e1bfc25e867301c24dbc1f1865923fa0c541dc85fb0bf212a415686bf017e144c04440e1871a02043a784bd004a0df4236816b070a0d8c237801b0042119c1838305063e0cf419f810101c219648fe85f90e2e022444988e70969038615780970152245c4918739135224dc4cd88f9123a0ebc08680dd03b60382491c02508da05ac48d89a7126a243447b4917804a11b40b589ab123e23ec49c890d82b2076c14348fd90da0d049b785f70c1611b41f883f50042119c1f9830920020f8c5e083b90ce602b425e85750b163aac4ba8923131225fc4be89790ad210447ae486d91fa213c2fb83410d9200ec237846d08ce020405d86730cb2473c1be838d0dfe21b247ec8fd109f118400d884e91fb243438a8069042e23f2486c069042e0e3447ec0810e9d15f62be873291d3006c01281010a260422473c3f1202d0dfe1be837f0129238e1db90f326dd1d3e471874f13f61ce44fc474f8e861d3c50c48e3942a285c39e89f691270fc41f98f211e4610b46db486d8db612a207cc0f9122506be508899711ea2464499810d035d213e10580948c8f1ad4272426787ee0fcc32382669077434c04c481b82b23aea0f0c1e1139d201e4018a190e9627e2401c7570e7e27ea3fbca15135227e410682030426247449b880711f11f1e3ab875d14291e9e3d38a150eba27e23e1c01b00423f9a3e0c33326cd1ef650b873f14291ea61e883d51dd91e2e3d4878b12a51ea64a7833d13711e9e3a8875713ed1e2e3a689508ef3254c39f89548edb16a41ad47678d961bb4254476188de119c1ec833d26de19623a9c0e31cd91c5e4e689cf0e7227422bac29f0ae91b9615289728dc71b8c4a9468d8d1a282a371c9410ea22542346ca090ea226da33ec9ad139a1d444e7467984be284c5078745137118564a7822d132d077e0ef8a11141e1d444dc4387870e27dc4fc874d13e9182648e89190e9a246a1c3c38714221d6450a43878ea61d3c50743758dda097c5098745141d0c4e4c9874b1339097e12f87490eb6285a17bc2f70e921d5450c42f794261cfc508425f937e1d044dd41e180e223e20efc1df137a1d344dd41df8eb61d5450a41738eb627da09ec6bd09c904d619e936e810f097c2f740698c1211b4230802507e6021c09a80691e1e3dcc7a18e4f03be023c09e834707c20f3c48581731dae05ac1a48f18827b4cac09e41df87e6021c0348f73026a3d0c7278059091218247878461003602540ef819903223a648a98ed683bf01a404386091e1e0d1c1f083cf12b904f62638f3680d318240348615070e19e43048615070e01a42368025068e2574047813d23d21c3c4de413d8e2a182430a838700d20d1c4ae808f121607844a089bd06260dd482c8fc906be26344938305077a1a044b982f7057603544dc813d097a077c4d941e18c1218541c380690cfa0d1c4ae823b131a1a344cf836d03c11a361a3808f08da009448583751d4226f233ec6090c2a0e1c0348679852625721c3c46f08da1184013801b07c24cac149838706fe0e3c9d9824d067a0f8c18a830b07761bfc3b34615817204d430483f301661a341f086150cfa171434c86e304e619e46ee46e387ee0fc449d894b011e0e342eb890112a61ae42aa89448d330cf49b9468d826a02e403483f30d1a3cc46e0842b1a711a3609a83f707e217144ae89b5011e175c48586b30d7226f433ac555135d01a603480b9026a11841f98675068e34ac3858f430d1a1a646ee8da51afe364c061848900b2465a34cc3e707e61a647498e491da2135c919469988561e846fd8e5f09124954694468d817204d4304846d08ce0fcc7848db5027a0a1c302842b1f22087c1378f13106216447484675879e18241f98f09017236d409a842b08da009405986051e32114c1a48b8312be023c0b54069817204d430483f300d21a641a34069803619d403481991769185605c81350c2a35746e04615817204d43718615033202cc34646e38fce04d234cc3cf1e1236d4775813d005e10ac2e2883a8ceb02e409a83f3052a01a40cc80b30cea1a3600d802507e635747988dc11c56014c466878d237a1e3a33ac6751bba370433cc4c71afd19d621586791e6101a605c813507e619d4034867d9e6210ac6e04069806a171433c80691b2519e62e2803504e619de0c382bd857a018a33ac1351aba185605c81350c123bac6e087a11ced15be91089ae827b34447354135810e0fc47b380b907e2021c7b381350166390209ac3f307e23d846ea80530c123c04244856f084e04d4745813d22a63b2209ec13d03220d1c047871527b904f61f883f31ec21224029846d004a19dc0b541358c120fc478083f31ec2122404b846d08c2006c0128615031a344c7fd9219012a067489a878d0f2241443e886751ed6075c2cb813d260a04d40804675810e0fc47b384610966196c34690f1068d185604b860907e23c041f98f61010e3d9c23083e71d9234a40d087950c2a05d429b88ff03a212cc33885731ed918561f983f11ec218247808d290f1a1ecc0cc918f068d15be1f88dd50c123c041f98f6100a6118430a8e8b0cf23b24694878f0f0615bc794870b068e0f841e781730ce919e61f883f31ec21224029846d243219de1a48fb28c2b0fc46ea86091e02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28443af89f88e571d543ab89f48cbb06bc034860d187e1c1c4a982b9130d19060d780c902de197219dc33b2656296a1bac8e909c90a961ba90fe835f03841528069035e0afe38389bc854b01a407081af03be03240b784610f4e0e442be84bd0ce6192c1528f890c824cac15f872d0b5e0ae405b8d150dc519063d383f10c82080c3d442bf80d206bc1c880c902de1e9c2be8f8901c2077c25e86730c960a94321868d0c621f1c1b187510dbe1cac15f82030b5d0afe152825705720afc4558891102e1c1c4d48355126d1d46064816f01c20e6c03481df097a19cc321868d04ae15f4365803b09520d6c178856111ce1c1c3fb464187e219043a889a70ea624d2320c3f113521d4c49b457d88da00940b5857d02cd0e463de87510e8a28620d7c3910c8206ba430d36501291906064816f0e2a118400d8640835f2184064816f0036009408486b501c201a438888e90dda0dd40d789b290c3032407083f107ea21844c683270d3e1c541b1927911823fcc6fe8647135d218603483f107ea1d143ad86470c2303240b7846d08c2006c01287150c22149c4308095070605ac4734861819205bc2368025103605ac77b8732903702dc05d80b107e20fcc0bc8ec31c06366c76284891c6e22e2308c715019205bc23083f107e63a0c3089017265602c473684c71be1184638a80c902de11b4230801b004a18440b547ab87e20fcc741901701623c646f8475386ce206a353c93302b22692293c9e101ca26721c8c069019203844dd839102de11841f8801b07ea1c5429386b509ca23a4320c393012918461c180948a4f1c5403480c901c226ec1c886110de6149c1c9896a8a4f27740b7801b004a266408480e50a4d18464ee871500d2032407089bb072205bc00d80250e221adc4cc810901ca149c1c1896a8a4f0fc40b7846d004a05ac4d38e57202e0564101893487230dd44fb86cb0dda0e4401d84a90d6a15444ee432986521d7c3a489fa82e70e440b989f487231d7c3ae8a0e86eb0dd44fd874513ed0dd63ae874b142d0ca6509874b13e90afe0ef86e30c06280c3a88a00855b27bc3ae8a00835f1d0c4df40c9835e03240708640819301a438380c883ef104428289e4819306bc0708069004e006c06481f70e2a0e541cb82ad057e0934359860306ea1c4215fc715072e01a40cb819912d61d743a2875b12c625bc4b484bd1fb216bc35a8577062e183c29442ad83ee06bc38a8397019201a44b5893b0e8a1d6c4b7896924ea255a0fbc1af011e25b2064c1af055a23f406481f7072248020fbc0c900d20fc400d802507e6266c0fb860d0bfa18445088a0b139e1d7c4fc851f0a22141447c852713be27ac07184111d0507de4cd823b14061a9c4a9822d057e01a423683f108ce147c4fc850d0b2a168c7928ee103ee161a15fc3f107ea23e415f84ff0d5e13944f580d5021e14540f09288857f23e41f8801b004a277c293875284770fdc1f888d2819303240d9c60712a617fc15f8a10819308a4013801b140606cc4cd824b0d4e08ec4fc851113be147c47c80c9100a21842828b6913d508ee034875f0c1a28420d9c22900d20e4411d8a5b20be254c06a80ff11f20ca44ef86a5036627e43af81eb1422182c2fb81e1141604bc3d59286836723e428d850503c206cc4f548fd855a25b2469c6ad0bad0ab60d780690e2a1aac38886f3072a0e5c156889311a625941ca839712b21d241ca83970d56224c1b183210d4e25a44ad860d127641c417087fd0c562054450853b1f7a4a7a469c1af0e2a0e5c35587110dda25ba449c3f707e2175c30393b2855b1aac3888715072e1bb4034874b12dd06be0708069121606bc48d82ad0eae1d2c48e891f0e631aac7ec42ad855a241c0d7891b1226197628f8025003614440818a5b0676118499542ad922606bc48d80e1121601a4237846107e2006c1fa8467004a0b7415688e1020212d448e87150d5613943888fd9121e431c48f80e30e92395c29b90a0896b1c1c03442ad835e147c48d41af81c2242c034832d0ea21d743a2875b123a244c48f89190e2a3f647cb83630d6a1adc47f890f120e2f4447081af097a16bc2b08577205e24420d7c21312250386156821701c103e65078a130e722842070c2ad041606bc07c82ad01c201a423683f10402453c7ff84b51232269449981591d761c2438a8a108cb31d0c50744b5855a06bc00d80250422040415680e100d20fc442780bb1f72196425a41af81f21c5403480e1070e03e452d82ad03b2080410881af055a01a40708387068203e423783f108ce02ec82b91cf0caa12d207cc2ad01c20f2403483630e620e141c5838d0cba084410b83870e9a03e4469886d93f21e2e2a889de8e9b1abc5904731909e0ab235fc51102051976034801b004a040408482150a320e1a32cc46f08ce0edc699460988a612ca25ac6690cba3d92156c0e1079201a41f082ad26960e141c684b507c60d0419e833f0c121e2c149866b0036009408083f111ea265c06e8e6d1cc209cc39880af1b1112d623783f10042119c1db83bb0772195405685751306262439d8986855b0384034846f07e2008423382ad07c60edc1dd83b90caa02b42ba866b13050ab61f082ad08c2006c1c78094855b01a4070834112da25ac3a6896881c301a4230801b10da0f840708095071e1c1c4b640e190da) (ReplayFast.packedGroup 6 0x254c083899b01f626f4034871b01ca254c501822d142a1a7c193874f26ce23047f981df05c1039607289df020e28544cd869f064e0b34034871b02be03e43a785f10c02282c38b82550d86144c27d86d711f227ac45f810f0822223c7f7871f0bc103964cd820901ca254a104c069020e1c6c0af80f90192180c3078a0307f61c5a0fbc21707c503960838a150d3e1a244608ff3064e03ec4de80690e361d3c4b680e505c6077e1b1808c81cb03ec4de80e501c6247447c82092695057e3a0873b1429041e38d806903be041c0af851103ee0944180899b0192141428d851f13d6273c47c83fb064a280c30385f312a60bdc50542518a220b54128430180d21cec083815f0a2207dc06489970a0a146c28f89e7139623d40c283250c0e17cc4a78a0705ef01c420884ea83ef277c39d89da82bf057c39d873d13e9057e508874713f1041e30585ff020e280c38d80c908da006c010846707e6273c1fd89df05ee17dc306851909fe27e45058953011207844f585850ac610446ec41078bfe00ec0ef871b00d21cf40af89ef0a22094428f85ff132a146c4e3851113ae006c010802507e623cc08380e30bee18344fe8089129601c40fb8d8a82bf182c034873d0e361b0c236801b0042119c1f9815f03aa0bdc4ea851909fe23c430689e30b0a17dc4a48089021e27c4038832f082209549798c711bb22264390881285ef00ec0ef871b0a22094428f851113220bdc116830085ef144428289d30bfe0bdc180c60d12890bde4778027003600841f9826b00e2092c0448db9082217dc4ec41d5938a14444e0415f80d21cf401d81df06821c6c06484d107f627142fb860d1392250c128898f02be14144e1415f845a0c8c034873d01920fec4e286a10dc213040ea877b02be0b84476836326c10946364846f08da006c012851f0d6212a437f83b506f649dc0818a5a83ab16c436188990cfe335416682cf12ea263c4d0837b239d057e3bd87af03aa057c1b181d907c1077e38d80fb019201a44de86110e7614444dc89af0bfe146c4da83fb135903ee0648069079203ec38d873f0c220e4417b851b0a2217fc4e781b393be0fec50140fb896a286403481b307922854196830114061a6c07d9401078903ee25a8a1900d206cc3d383c9142a0cb41808a0304a219f428189eb0d361b0407d83c1126e26a41d382cf02221df403481df0e56183c3714251942a032403483fb13be4d9c45f88cb111e3f441e280fb126e0f044d4825109f627aa128c6c102224bd403483f707e609442f7868d04ae104437284ed0ac24da21e2c1df0c62192c32186e50d1a095c45543018e5a01a41e481b3096a28640ef85f10d1a1e9c50a832d0c821afc371872b0cfa0f1432590d70e6a03ec37c85610aee24dc4d489eb074e0b3c208811106011cb603483c903661afc37182b90dc91cae0ef825504a61a3413386e48d7f01a430181de8c8306cc03483c90c02077a0d9c4b5036612d406480691406190435f872a8c8312d450180c90c8227e435fc51b139e0fec28889de8c8312d450c85f71416280c06483f707ea18343058953139e0fec4ef85190d5e23e47ee81eb1352095436283a5059e146447c832b00e213fc4f5810f1fda2b72201c25506ca100a2c0ccf91391149e4e88a0507f6278219dc96507f62582190c93107f624aa0f3c9c90bf6250a0e7c3c71f1506be1fd89ee830b27fc1fd89da827b11840b7833a82130fc41fa813c81c3073c4c880dd11dd032603485810a4e03243838a18819306bc03485810a4e1afc17b85ff07e203240b781090c82038439f899b14060c841b8872d11f2079c06e8e7927020e6c40283490f7e1eac0ab81848e5b06bc03485810a4e038428f86108d7f149c07082bf857e01a2308c807137e26f439e89b28aa30ca44df87471371149e0d786ab021219042c080c902de0384034846f08c20fc41fa84670e2a1c4486384e511ce02ec058855104261644308852714ce1d2440d46119d0a2f6c6f8455188c20fc4064846f02de119c0d786ab0e221c54863810901c2190447380b726560fd4272858100d218440fe855107e226cc4788993065203743068d891cda09cc4a4461187e20fd40d786ab0212139438886f308de1184064816f08ce1c5486386410c22268c4c989d5125e03940ac8e568c230fc41fa81af0d56042427280c901c215463088551135d1846084864100d21d2c3af8610821319040d780c902de006c01281088c8303240b784610036218432046758036009428f86be8c83190403485810cea06bc17b860d0ef217dc30583f1003600841f98a19139e282c3a589f90a3e141404481e11faa27aa320c0690b0219d432088028ceb16040708069137e26f439e86411365160606480e10e5a16044de86750c82154c4d94109a6f6042233ac0e10e5a16044de81af019205bc03483f707e20fd4816839b1fba1abc33a472d8e6206ba2c0c4b5019205bc00d8581004a06bc3968519021203841f8899b13be0dc40728e79073615441a489f90afa1eaa396c4b5019205bc2c0801b004a040407083f111f2266c0f380dd06e239e4730839b06921ccc77b87aa8b0319042c080c9035e01a428c870710d919762a889f88b0303240b781af00d20fd41fb86b11fba190439580e10cba0864383802502de11b40b589a913f2160449b472b8e56)) (q (ReplayFast.packedGroup 6 0x19d42b7832d035e275c4bb86730c62190c4ec82571a9506be04683d9065a1adc34b83fb0c961b5c8128bd1118208a432c8ff304260db417182ad01aa09c418b81ae87b31adc26083fb13220dc41ec89608983192c1b8896507b309c415643a9a33e3f0ca0242ad921e0fec48a41e78076079c15d80fa83cf0ab4046803b136a0fec0f389ae855b00ec04682ad00d10d1608b852a855b1e9c3b385210d660ab41fd89d50eba277215dc6b30ecd079e29080fa83ab00ec1d4408d83ce00ec0ea808d05760d141d4c55101f50d1604681d5135a27141d489cc857726b44e289d10e9601a20f3c1d5135a02344e285ef1395075604689c508c2009c00d802108ce009415d81e70776153c0348345097e272c0ea82d7060626841f183dd0cde08041058c5d19be24a40ac9008868b00ec3b386b50d5614b20f3c2bb011a27141fb83f513a2079c01d80690e862734364860d068217fc35585f70d2a1bcc1a283890e290d164d089c712861184013801b131e092c116868d13922744013801b0042009482091cf201225d45e0836b0c6a3c720f3c9d1011a27142bc89ca83ab1d9c03486ab0eb22732046c08d139607544e681e713a21d0403441e7811a272c0f381d5139a01a43ad89ad042e0f620eac08d0b220d144e884b50a2207544e7851f09810d160f385fd13921b141a2808d139612d44e7851f11da01a430385050e92271c4e189ad021e085c09a84eb07c625d44c783a304ae33541668eac83cf079c15dc4b5139d079e0f389cd128602344e585910a3e01a428881d5098227443a489ad042e0d049b782bb12e9130603488ed0d56272c230801b0ece0b541858639131e495c33780e30c1233020f3c08d0da2187404689cb00d212d43ad8741139e26b44e886b3042e0eec3b3830307c502360f384c1139a12f403484b5139e19f44af86730c32190c4e88745135a0e3404644c1928612f42c885ff0a0a07544e389c30d4a130425a89cf0d9200ec1fb83f50d561a5437989a1059e1b7c2ff89c70ce618c42fb85808d43118400d8691842e0f84346c38f0d130e3404a41e783ce18344e641e78bf612f425a89cf0cfa271c0f389ad042e1d8433941e78d3612d44e7806904d6079c19687450dae274445f9275111e25d412b88ab0c6219ca33ec03b08c21acc32280690ece27443a289ad042e498499583e08ceb27744e683fb1401196647683fb11e5192e35986b7132919062088dd68c230b5435b86948bdf1d7c03443a98eba01a21d2c3a9074a26aa0b9c173136626ec3ac89b886ff0dfc19489b281ff267407f89e08bdb26c42b189be87bf0f7c4aa45e186060c2c1f145838b061d1c3a089f68b0719644fa45518d561d9a07bc0f70aa115e63a380688aa31ad459045218d6a1d9a27cc42b1bbd13ae1c487ad208619d225bc7410eb227ea225c6310dda1b2c1fb83f5007649d43218695127a253435982571156252a1efc3df0ad224821efc5610ac60e5c4a343c58a8e20421dbd01900f90e9e1fb83f505aa44a2043c3f707e6021a1cbc3f507e6047c27c42bf86660cac4dd40fb81f60afa03ec4b500fa28621c8c56513d9076e0bd81da871711c490d4209877608221bfc5910aa10dee356889286df00bc967436d8d5237f2192c32520650c061f5869083ff1b2c0ff42e186664de2138c3970e2909462e992da83f707ec5314243807e28ea11fc06b268108e62258b00842b12642f6420f8cbe2eba102c7db23b5078632f827083b73efc7d340e78056039a0a4c1710291074e5028a1712aa0cfc19a88fb133a1f04038822d118e18643f28267177e26220d7d0711275057e0d789d4825b094c12a897e821b06b414341078bfe26d40648519135e0fec29089ac81f301c409640e5842e082c489407d81f601a438d81070e9e057c07c80e50e7226ec03e8217021a118400d837f07c10436034873913321b84361846d0042119c01289a7075e0f84086838b123605ac0e98951067a17ec3b0936f07c628244c283b90c6a24d40568159053a382a0e9c30906da1a8c166832303c2261412981d307c60ee449a835502b2206414388010f46076c6fe811111ee277428089e883a70b34182833f11ee03749b887fd0486074c7f741e186460db416683b704ce4dbc504833f04aa23dc06e93710ffa20547f7835503a7043c49a89e90af2074a086c0690e7225aa03ec10701f601a4072873913761c6c3a79013066a081410780690e72269c48d83e306120ee403e893511ee04340ed81e0841f0cd41da837b07bd0816034873908da00940ec8205042a083c49a816711ee246c08681e1134e0ed41bd8fc883c31b841b785830ada27a42aa84fb13b9039603481070e361d3c07d89bd042e01a4083871b02be03e407d89bd01ca0cd43a781e1096e11b423385af0a0640842c741e1847e277c07d89bd01ca0cd403481070e36057c07c803b0e9e032438b83fb14061aec1049277265a247435d89df066a006c010802511f2040c06f900726b63fa41bd8953011208e40f08c5e847f1c6c034810702be03e401d80fb137a039435e82090e9e0cd40fb420988de11b418a83b5047d077e1dc90f681cb041c50a80fb137a01a438d815f01f21d3c4cd83270d3e039419e85fb1416180c5019367117e23044478ff319aa261c1db90b126de4cb41b1820f11f20b8c06e891c81cb) (ReplayFast.packedGroup 6 0x21c046846f08ce0fcc3b3830b061a00ec1ee82b5016a1f0c2fe901081bf020402e86ab010e023400d802107e6082c103820d00d2037c30385ff01120dfc1ee876681bf01a4043820d03f2081c105808100ba1aac046846d0036008423383f301be02241ee87670b1606bc1c884ff01eb057c09a856e81bf01a404086ab011a11b4233860d06fe1d9c18592570b0e13fc0c2405d81f611b40128087041608040b3821704220204364808d07ee0fc41fa802108ce0fcc25a807d123a27e449b83bb01ea0b543588fdd1352056406f84ff00ba27ac2c38565035d037e25a88f9123a006c012810313be037c14c40f593f22474040801b004a04043a6878a810f02040e9810720aa02043558fd9010e020407a8069003600840d9860d01124cf20d9c3850101021e04080870e2906160af856f0ebe06120d7c1af085210bc6ec41af89f23dba07ac0810a32041c0d7808f01ea075410440f58102146425a86c9011a0fdc1fa85e101ea1a541bd86ab0365075603480810d92023407d81d5074e0dec3358184835f0204347868104121d9c0d742098102147c28c8069020e01f410485ff010e0f841bf420980fa01a4046852702be1d2c82a856e820f01a4083803b0bc233fc33583d51371041e034808104121aac046801b00421d9c15f808706ea0e24306933d0112146428f8106810f021c11d438980d202041ba838586fe144419e437588c2006c344433d811a15bc0c287490a4d0afe38a820884f324644858749123d082604081d380fa06be82580fa820f041c0af81358e96149a07bd10f013102b61858208810f004c23080bf26560a4c14281ae8103021c04083f707e2006c010846700d201f435981d30cf203dc10b8279026a0cf40fb83e107720e3c1c680ad099e0a142eb42798102074c043806901ee19e410b807d07c21acc1fb83f1004e006c1c683891fc5074e043808100fa1acc23086450c061c549958271035f0e549d9412f923e246c3a2890a810f021c0d7808108c2119c09784bf00d2074c10b867883a70fc400d83f5004a01a403e86790d6a0f842728513071e40e2097c4bd003601a403e82a50e2a4bbc1c78bb4810f0204097808703bd073e02c916e810f06bc1f881cf0d6a0fd427284610036021c106886111d1021e043933c825f073c3508087025e084499e412f811a0f940d781cf0d6a02041f8802700360fd427280d500d203dc09788f7076218644a8826700e20cbc4c2825304f226649b2824926d904be03480f701aa074c3a188f10f8222fc447812f067a17ec15f89f119aa25f2097c7c111923f8419986191292099c038897d025e094c0ec827912c60f841c2899283a701a407b80d511f61f044648fe1076225540e98071025e0dd40ec902087630cf42fd82bf178219ca15fc01b004a4dbc1d8820b020103de2c18a17096e284a043c081010e03dc0efc2a500d103de0e781af08c2006c0ef80f704221a241f041df835e073c35a83f507e213940e7801b00420224142936d004a4984080408780de0f940d781cf0d6a0234040846d07e20fd4010846709ca13ec28980d5116e3f5c04385fb00d20afc10b81f703be16ba15fc4eb0982285c47b89e914120afc08784110b6204cc3d2888f1fa2176c38e84ec89831a6c19687450dae27b426088fa89d726ec4d888eb021e0ccc80a87c0810f00840e781af07e21ad41fa84e5116e02042378467010e1954275867900d113ae10b936e87cb073c0408a0107ca01a2260c8c9021e3f8409943e5940a1d143a189b50d4227ba1c8c3e513f60e4449c43e587ca24bc2b1892c87cb15a42b689e287b328144f2856d12610dd64fd88fb06ea24e219dc3fb13a5073e040807c835f020403e808d0102149c33a8461003606bc2b780690e861a440af41af8e8a01a2043c61d010e184a040c3d9035e02040e780fb06760eec0fb43dd9fca33221ecc081039e079a1bac33325050cee07d833d0c390aee0fb80fa839f1bb45d58069039e06bc040808d030a1d6c33a41cf8d961bb41d381af0102023419d81cf132a26341fd899106ea0aec03443758d6a1b2c37683a707e20fd41f28374874f0fdc1fa86108577265c3ac8992839f1bb40d78081011a073c29081850ade0eec034875902be4a147f58528839f0c9c34f868506160c0c040808d00d20f641f183dd071a213a0d7c0810d9606bc37682bb074e0c0c185833b039e265c19384c113720f742a7838f06c623d458c8918898306bc15d80810dda0c2c230846709821db425f44c187920aec18586ed00d20d6c0b983d50b5633fa1ecc30b0dda0fc41fa817306b63e5c2bb8561124e26c408886d71f8222fc46489af1fa23f8427684e50a2610ac06a813311d50cee0408a0f039f19ac03441af835e0cec0e780fa8507021499241cf842e12d450a83e1096a085c1dd82dd06c60e1c1418fc7039e0f6449b428387e249149d9828307c50f6619383f70ac215dc4f58111204a3f0411489df0d722f0a1c3c4b5042e0eec9a5837d0a9e0c2448e857d135223e4486922b126d0cee04081e7870e01a20d7c4b5133603ec1dd8081066a01a40fb8386810306bc0f3803b05760204156c4b512d9079e0d784b50102079c4b642138102118400d934d0129079e0d7808100760234290833a835f00ec04681e7097a03ec93a87670a420aec7cb86970642))) (q (q (ReplayFast.packedGroup 6 0x8600d8021004e085c01282ac80d3006c0f34027804e006c03481e6804f006c01084b513be0d041dd904b0576082c0134069804211b405384b5003625b2013c65d123900961c383e0804301f400dc0250036114c040401b8042118400d868d0e2900863558fd9016a0094237801b0042119c1f98069004e0dfc25c851f0a221414046833d0be6181c11d864f011208a40548087128223ac4dc89b1136e01c4319907e810f1b0c3a483a5134a23d44f38a07129e0b3c04340a9937e26ac4f688fb12aa28341d282cf0d8e021e038832b021e09547cf9286804f01a405a802508c2006c01084bb097a18342ff808d004e134428c84ff0e9a022406a808713f626fc50288fb12aa07ac07c831301fe2182043c46d08ce16143618087134626cc4f188f112920b3c1d780710656043c09987a51fde094c12a897d04ce27c2043c3f30e96250447589b10bda01c46ec85f7082226da013c0f50119009604380ab004e00940548068816b0b5c3798134804b4984043802508aa4cf2012c087004a142c00d8461012a009c05a80ab004e009404385090402077a05ad2ef0431009604380270156009405a8390804b009c0558087004a02d610080df0c16077a012c0b5004e11b405584670b0a021c05b80b1084e00940b380e30cb602c405b80e507e603847668a4b1c8903961f98dd927ce35ec9f681ce81c7009c23680ab08ce16141f98087084e1c0423783e701c637649f38d7b27da2c4c0858de481c7009c23680ab08ce1614043842707e60384722866d14963b32070c1d902c2167c03440df84020dfc03440b58156009c23684670b0a02d405880b707e6037c6eb80dd1af1037e013846d0156119c2c280b501621184043842707e61f9c38a932b1c4a3cac06ec05909b102d605880b7010e109c2368461004a0fcc7b78ddf1c96014c24487e71e664cac8f490791da502a61bf860b0549009e013808701520e4c287851d0036009405a8d1704e2040a05ac069004e021c28d80a9026202ac2378467060e0c1419a86790c0217e4009907d149102a608380ab00d2021c106851b004e11b423385030b5e163c0fd867908aa183c05f80a921f1009e013820d016a4cf2013c0870a3a02ac096802701ba1bcc287890f120e242c47086a901be0c947f988c10a36246c09792b881bb021c012801b0202143c07080270de61b7c09680ab027a01a428d814f01c6039406e83d50406399209ec3f1010e009400d81010a1e038401386f30dbe050c096859101560fcc28d8069029e038c06e820301ca0f547318657237e1812072c9bb131a267c475869d064e0dac3bb832481c7038c4dd898d133e23ac34e836b06aa4ddc19240e381ca29bc0718745133a2f4447d40e39332269c35482e326ee0d5206ec935124e1d1449c40278286021c00d8025027a009c01d851d0202143c06e80e1198232c402d866d04061a9a06ec0250036040401d890f120e2464470866d01c63302013c143025a16440558087084e1c04013801b07e604d4034812f0cf2097c05a851d0a1e23a4307860101c2053c12580130a96192443280dd149637ba0a7c9e113ba1d144d7413d80d202ac16b8135025a19e4043846100360254431813c828711b4012816b020e0e0c8f4413d8ce617e45e041358d921aac254412d842e1e24083c46100360252055c08701561c5422a84610036004c05f819701290376738826f1d6502ae36586ed074e021c013801b01ba183c2fc86010c16092c14a808f08da029c1b186ed0d9649d432d83a70e361c04083812d120e245448580ab120104b6380871b0d961bb41d3865b007614841b1927509521a5c0838135149218c409e812d089625444478b75101104b6096832306da1ff47f9888f118222ac36b8a00827b263449f82b912e104d64c889af13ae02ac4a2410792fe253415c89b681cb037c48383671315037e1b883651211037637680dd0d561c4206ec08708aa023c977933d00d21b2c37683a708c205cc2d592570e221c5418883050d660d8c99582890cd6283c4cb90250c2a27fa05ac455010f041c04086ab0d92021c04683f3016a12a437980dd01ca16ac28f8511040614140d780df0bfe0c8429383d90ada0cea06fc02507e6023406f801b0102144408180870b5606bc10b820308da05ac66e846f08ce0cf413c85f30c0e193c09a8a1311ea253c4ed871d028504d61f986070be614142888cdd027a04d20a1c0710f9104d6070813511f625544f689bf141a27844ce832b05ed04d638e87491cba249c0ac899e81cb11b401280810d561b2405a84a90de60fcc04680dd01be05ac66e808708de0fc400d8467026a06bc0a1837f06520844100839109fe040c3d680e501c216544d1815f13f624bc2f9871d02b236043278ea681cb429c0728569123d050e04683f3035e337406f8087010218342ff85f7028608041c884ff0642149c2b4815e8287050c10c850d0721050e0ec81fd072e050c47889e3134627c44a489fb00e20cbc363810f15ba0b3c1d782551fd9050e1f9859907be17b43a588fb13da28340388640826b0204046846d08ce2d8c2c584ff04020dfc2ff80f481bb02dc04340b5810e020404683f307ba037c05a8143029e00ec186830b05aa11bc00d802108ce02242fe864f056e290c4728983120a25c433680dd1981041e040805d0d56) (ReplayFast.packedGroup 6 0x1c6c98a4161879e46ea012ccdb088600920afc5371ea503ae32f805908fa0fac96580d724d60f34429885105523d4c7ca883d0a66483407584168037006c13241598036479a0a7c01b04b1045600d811481e7006c0794143803641ba09ec01b0ddd04d600d9216825f006c7d8412d803611ca014c01b0051047665f87990cc5042623e83eb242208943b98fbf10b2226c9528547104900e601c8e6e81eb007c88940e58cce493206bd1212595032602c848320f102b633690f0815702ac05684a3017e016c06480d701ca120c07a8cfb0cda38dc97e90b71e0903fe00886eb046103d62418059119a1e34828866d17b645bc2a3862a81cb006c23c8037015a016c70a8c9107d611f433680e5050e485454a8531025a3862072c66d08fa0fac08440d781ae03943828bda81cb035c3368483119a3e5442884ad256e03d206bc631015a38546478c8b1c260fac23e84290cda12ac416885310a2383c82887e9106620f4149821f1bda06644688001083218a431588110b7a170466687030a664542064d3e10cda032406b80ff1e0e3d2444d88510956109c07240ff81ae11e490a866d119a4ea43c640d788f219b40568e151c36035c1438d2b1c1e0a7c8c58fbf01f7236c44d90d081af0fac23c88db0b7641ca064c66d015a032406b8cf71e0e3be415180fb03220acc5ed910b18022094771855305262afa07dcf071df20fa415182870a6e15cc3ca87ef1d7d035e33693e107d623343c68f951e32214416784ad256e167c1e282ff1dfd032633693e1015a385470d8e13019210a431b819922b6214c70787e910660a4c468829f233903269f08e151c36384c6f686670852177a055c0ad094602fc06480ab0cda035c24180fb2722109c7c285bb01fd03ee9c884271f0a16ec07d870f0c5e233c44d40fba776131c76f40d7815a016c6488e110cda035c42992fd01f5035e336889c815702ac24180d70cda38dc38284ac81ff173478440d78cda035c241812f0852371c07a84ac81af035c77640ab815a38547088e1308fa10a433680aa819319b4064811d01fe047409a866d119a22743c6413588f219b477a8ced11b616ec010411d88f219b40568e111c3643c444f88a30fb6216496584271b92236c96b8e0f0b7613443ba8ded030608cc006862c819319b40568135019203fe67b8f07023a3bba064c0ad026a4f8407f813d0852032209ec66d1dfe33c408e41358cda4f8470a8e111c36384c6e386368267135c2ac41318296090a064d3e1119a3e5442892cb019212aa097c47d2582233208ecc0121e1045e8328f530f1903fe7088ef51dda419442d8636815b02b40578dad08fa0fac6338117008611e407f84a100b60474143812f1b5234ac6d3866d0262109c7c2801b177a498a098c4ab079a214c6d887e90a7e071c873412f815a03fc08b80af1b5a0474143804308f2006c3368c6700b643c444d939d1b6204b65e28fb0823b14dc23e83eb008611e43368811152a214c2dd91af0955045e05684a3015e004c6d541118dfa0d7a085d30b2291042623c8537242a2a52083c8a927f903fe9f080ad015e36cc7a18dab015a36b423c83eb0cce03fc6d3810724864b2a083c85310a241449ea90f1050e34ac6d440ff853e484411287e90a5e14dc29882871b62071c24f820e81fb0e64143400390e61e6c00140fba16e386207cc6cd10d103d62cf8f0081e311f421683eb11720f3442981611066466440840eb822206c43e2886709d1037e2d8888b199902b6056866d01be22e44299051089a03968688f8481bf037c071c02d275d037e06f863108fa0fac071802f19ea33c4336926d0336214c82887e9102218ac3148ccd0a6a14cc38685b122a1038e336863100a611f421683eb264622e40cd827710a6214442a9051106620f43c1928f00ea043c0708cf1102218ac31485350a661c3467c40e182c64c7a06fc3eb094619b445c885310b2214482887e90ff23e5407180df005e0382071c66d094622e44288f9501be10b423e88b910a220f4947805310aa1e0c03a810f10b21fe442988330fd24144991827703360fac070931f0fc64e3c26987a5111e3f44459927d09d1038677f93d521e20a7c147862b050e3bb416283490e020a4c0c882ea81bf3b84774801320ca383a064c66f1e2902b6064842f1df2109c0568ee304e600b47c285bb192d03260568ee304e600b43f38ef90cda3b8c88d8062816b11e4021844d24263e1437b91fc815b4eec77c842f0946004c9c88e148157371c25540a9853e09cc5d240a78e0e19ac91c408d85a20b4c3b440878d7a0cdc17c40818d7243b203ec43f2626420411c85f50a0210e2038c01b019600fc90c81671a26075c7518117023a474417a810080d319847a7400381e2000c075405d86660cc41938a811702302407e935a804f006c5c98ef306b500962168fac80433004314401b8192006c07d84b5004a008400d8027142a01a428a801b08c2119c25f805c80d3006c01086af015a0d04364846d007612a403e83e3076e1be4053820b04260e7a013c01b004a27e401086d10102009c307851712a623e43008a03051622fc46088c9111e3fcc7f085f9141622cc034934d0212247427e80d503d20b844f540698036254c501869b06621b440408427133608b417283612049009e3688069004b0084288850f0101)) (q (ReplayFast.packedGroup 6 0x1fc20680b7000901fe084840d000a02c4071939100fe081a084c40d000a02c4071939101d611f471082011bdd038e9c8840d000a02dc05881b10412038c0848d7c841335c41048e28836302dc058847d036219b425588530aae35fa0d8c0b1016e038c31881b11ae1082688d911e8193082c064840d000a08249dd93910162380a107c19706a108362d080aa841710340029391041202dc0588dff01c635b2104c53708fa0fac027c66d009d081e0718d7481c300c487440c9881a001423e8201019203ac2518013272237aa064c1d901920fac06b80e0819303ac2518013019202dc6b540e18cda0382100c03309ae19b43f140eb881a001405b90a301d60804214842d030b23340c2878c84034e44075c40d000a428c075819b8162006a075c66d214611f41f584ab10a603ac828866d094645ec1e692530402004c6bf40e188fa12ac428883d251e066c42a878310a620cc017903b2646043c13b80e08073127401c40eba14603ac07181b081d7103400280b1085a1034002819303b2051c07583eb085a035c96588550f06214c41990510cbe014c01f80e321e2081c01790bf2646032c1358dff05de3802103ce211c061ee471641b181be49b2012c49f21e9006e214842d1ae9001600d80250156001423e8e370b4211f49524005a77602ac2d08005085206c42d0847d04124a920d8c42d085206c206fc66d01bd0016055847d10fa18c410380050413214c828866d0c561c1c33d400587d611f443e8853102214cc29a925310a220f43f490510b4219b477886290c5617042a493bf000a0004148828d08320eac9b586c505fa2062103c66d015611f443e820310a618c411480df0309080e251933c81bf0fac23e885310224144314862b0e1a152406f42019aea37449dc8d9a81bf214441e885310661fa47ac913301bd017e02f8120827701040c680cb243204ec689834900be0a4410d8028807314f4310812c804b006c01280ab2776445c100909f050a11f41f581e10406380c7788e2d0526064401c82b30aea37c40bf8abe80730634149803884071684975885308521fa4828865f08fa0fac7d588110c5600142a487e2840311f471f9171252637e44299051040235f4142866d1de238d414982ed25fe18a2100d29310aa1e0c429883322e237e4214847d22661344778879d1c6903ce6fc818d1c15009600d820101564eec2d0847d07d6128c01280f325d6004c42891c10b424bac42987e9040e05fc14f820281e7128c07980131ed1009623e83eb0946014c66d885310a221543f48783153a009400991c1040f16847438ef100f20a4c103402599b6214c23e83eb004a44f47b442038cbe4bac42c88ad0c761fe442987e900f6414497192c91f5618ac93f82c505864d0c002800d0a92100c0774201803602ac1008479040611f4778847d0946004c1a1932f10a61fa41f5820903c2082c10681c703224122106c0af1b35082e0578dc2841302bc6e94203840211f40558ef1085a11f466d8851107a4a3c273805310aa1e0c54e847908c6127c1f584a30026080c73c8e8903c2395c0e381911109080e251801319b621543c188530fd242142d0842d08f211f49dc820305261e7426880ed1d8e081e9718fab0b76086c679420388fa0fac75d81e11e89080605593bb0946004c10080af08fa0fac6e981e11de2366c6958dc28403128c009834306e6128c009847d07d6080474481e11de2395c6958e788403128c009847d07d61c2c9dc820103c23bc475d42019de23d120fec7731f7e216444d92cb1042109c93441fba5ee4bea0f4c6690e0e4c2499741d38296032c0c7907a804b128c009401b8036009423c8b970155006e05580250036073e88b80aa8037168423e805b1de24a94429801b00fe1fa4336847d07d6087414882cf03a602bc64d401b8b4211f495280f3003602bc8b88e2081e70fac23e85a124f64a9200dc8530fd211f477884a303d2073c079846303f202bc00d8e1f1bde38a47e28b8c83f33c940098e26803700dc0578c951c3e37bc0c88b8d1a3a032c689834903864a44148815300360c7402f821b04d103ce01b81e70026325470f8def1c4e06445c680cb012a0d241ab838125220a4408090eb00be086c07941e990a611f41f5925283cf02bc71041cf9bfe004c75741b382fe40fa09bc47d0cda2c8a012c0ab222e02ac09b80250366073c05581d58b424bac4299051223620820e7c0ab03aa073a0efc70f1869075623e866d01563bc42d092a510a6214441e87e920a20fac10e8629052216ec1678f8503a6109c36286c70829074e3f49051043a18a4315918b10220a4492985bf0b861c0c14d85332411073e6df85a108fa4a944298c6b07d6016c94e90b71b7906ce05585a1036311f49528853030b41448bd8dd4804b00940c241a9831a04d60658d130269061623e8185008611e42d0844d276a10220c2ccdb00a610b442a878322aa214c7108e6d08fa42141f58185227a3c920c2d3b91d5e05d429b87cb1e5104de055842908fa16848b8929310a621444198f95107a06140d8805909de472c6658f9926364a6c57e819d0352095c36281371b0a36f48608d96826f0fac0179045226602348fc8136836320cc251801308fa0fac6b88def005e4114899812309a2090c9298dfe830b4a4c42988331d8105ce00b8e7c82c7) (q (ReplayFast.packedGroup 6 0x164c9714107886e3d549da8f8481ff27cc95340638b76018a071d2cd0556447206ec127029102260368028810f122c964810681070a740db405583720d5c0c54031804201540448031086e4b5c7c285cf0b7611e4128825d1bc602c42988083091a3dfc754889b1f45020e71280831c9900c6018843725ae13447c285cf0b7611e412891cd04ba021c7bf4031886e11e412892d709a23e142dd91cd006102269dd802100aa02246f180b11ee6393c02984d88107122c0414089889a4b5c2688f850b764734018844d239a4b5c2688f850b76021c23c80430112172407184a101ba347c6918e711dca45f45e28f8d025a150c75940e3889a473496b84d11f0a16ec73f80e281bb00b4139853109a203fc06e8e9881ff0aec1f584851796203a06ec02d02fe049c81f887710e61f7c3cd906281133dc479a8f0d1d2e014c139817f024e40fc43a9248810f14c42458fa311423ef40418e7103663b92041c66104e600b407f9160806336ec6d78d8d046600c202ec48b109a21742b890c30e45015601080dd04fe02dc057808308a24b5c2688f850b76372401e91cd0652038c02a86611e1a3cd474b817f006300c4118903e80ab018401e845100aa475c52a86cd0be617d429581211e1e165c0d58b5305121c941e383bf117e2f9462a83b3183d01562468451007a0184043827f09ce1b3c27b84ff0a0232640a983a300aa3b940448f0c80ab165c0d5888316a60a246288c0d00aa015c66788cb0d820174166881281bb02dc010811908a24b5c2688f850b7637248e68531015e038c24680dd1e563a3426c8031033e002c4074319843a0a748ae40e39c4a37d4071803104632f2c43b4119804211440578119091a14c47c285bb09b2002c54a41198a623e142dd8e4307d6121454a40e39c2e06cc6fa4089854600f42288c9904d60b0c82687f30fe2002400087d910ba08c4071863a810f046404380888513314436986d924f2313418f8fe918190a065ed8e3c80430a2401082811efa02dc729832727210a2618c802185023df405880b708f20cac21b82511f0a4b5c2dd85cf04ba0084336828909060cb60268b228513389c0548e50804319b463e8d7b0042379212ec4db04a210dc2f384990826085475284ff196e0a241818d2f04ba0b8a195c005016e19b411d8dd91c8a01349dd82eb1e590c9e7b5842f1bcd08f62f38441047a32da18cc0131ed50b8642c831910a10a0614080bf05c23c4a192c66d0b8a0082170cf7d05020c9413f80610cda0c9c170832b050a41b41968481065e17649978859115a394c198c2a30b4d0cbe2228a550a1a186a196d1171ca10cae88b81f885c30cac2d092eb272a214c42c88510b8a41443fc88ad1c7a3524170882486573da472885c509062cba193cf7d05020c9405f866d086e3e142dd827f064e341470c80211e210c9e13f84371f0a1684193432980c213ec28984230bea3262193c5bb272a2f6c72843258156001488b8e448503004c7be83251dfa19b42d080051eba0c9c7b492f905024baa193c0051a7e3d72192cf7d015e11e433683250936019c21b825108423e142fa8f550b5e3cec6f38273170d0c960028dd90cda0014191c44d239a4eec7c28e8f1e5a0c862dd802b0b650c6617f87f9115a0b8218acf25085e36f2189c0ef244a1572188c66101510c168c682fd8f2a15ca17ccea51aa90bde0ba8133244a2c9217ad1f50e5e1bdc09642eb84e64cd2172c4f10839062e0c5816885170a2c09642e388d2479202ec32d00b90206367808084df126c137423b88fa08ea170c6611ac50816018820483c312040f042d38a7a2c7a07cc31901f10b4611d8f6f091a390a07cc315055e03e215fc4dd238d0aee0558f02830b061495740d381a60aea154cc510552314a15dcf55224e3c3a15ad1f1245e0c72156c01721590aa639c8c54854b2e2c5678b88820b138c0824145808a032c8a38144853313cc2c7428b8dfa0d7213cc127009a42aa137c06704dd09c60c081831b0509be66c8503084909a6035821284cf16340c480be84cb1684a0d425f8b3e377212cc27f0155032657480c884af45145ca813284ab135c2bd417382063c6c135817284a7164c29890d525f908ee23f84831c8908e61a6823882730114176819502724ab211cc17b261a1edc40f42339b5e05fc6c6410d83560432116ccc519821a52112c1bf116907c61ea85a303e1006e00d88ba842f032c0144213a3d6194a108c09902c24372105c02f22fe0ffa104d30f0639081e0a387b884030bb40ca92ae83ff136c20341b18e0e18aa0d3c537034d066e0c5835902d1061600b92be826f14d44084109986e4832075c59f1bd1038e2dd914081bf4a749de40c98cde44aa03fc5870a561b6c0ff404f8fba225a00dd0bd0f2500162068005016e1034002804f01c610b421480b1030a006a027c1d901c601fc11480c9016206249c880eb01be0acc23e83eb0cda12ac4299051106643c410f8e2d0aea0a4c02780f18c56153455f40df8c6211f433684ab10a620cc10f80df1ae903ae0758d6b1be200bc33680f081c701fc5a4842701c501fe09b8109081a01fc00280b7033504de2068005016e042403f8429085a131c6db4109881a001405b807f084e1034002842d02123e142dd847d016217346bf410980fe109c7c280590b7604da071d3bb00ff) (ReplayFast.packedGroup 6 0x3e748968ea505ca012c04a84af277e357c428885509a613542dd878300ee09ac42f86190076141436d8c451f4a023467c85b921c902562c9859f1ca501ae251801307d20cdc0638e50802f00042518013000a19b4017842f002e35040d9806b1be6135c84493be80d7128c00980051e82381472480298a6e0014017842f03de1c1c2cf885310aa22c4842878309a2069c3ce8e2e802f128c0098005014a19b42178e47194e32a47148cc31c16110436e93211bf20cf42f28179032e0a4c58285fb00d5000600b8095000200a41328bda81cb19cc01040d184d6186204ac017012a06249c882a30002128c0098667005218c41fc835918fa0c941ca831500f20a4c1598bdb0b3e0bfc2a98abe812b005c0728427002e001415180010cce00a424083f907d20d649f68dd90ae6499c443913f0f2a0c5403c85d9258a010414981970096440404a40178946004c00080291af60fa433380de8003080c2518013005218c41fc8223054600140b1853f1e8206ec0c48167002e008c0688001084e03f46388d8b064a135c6dc83951b8a0a4c6a682b3173500060b18223000a0a8c3338029198e1b140008cc318e1058e1118005005212041f480e5084e16ac0ad8c711b3a0c9429b92531b720c1444388a9033a37147a5819702c64caa0add2dd2642012c2ec8fb7246a0cc2072c2a30cce00a41f492cb01ca072c663885310a2001c36287b31f2a00048c682cf18c2056c8bb42238946004c01482231ada330c0028d768447128c009802907d24f54428838e81fb120499092dd0bb2035c91a85a681af007402591f7213500a625180292679015e07e8e108053128c009842f005e120433387e309a24b2c42a878310a620cc4288005196a015c06b84d7005237ca06bc057085e00bc24086670fc6134496588550f06214c4198851196a135c0148cc3071100a60c4842f007e0e140658f4121d6012c89b802922760e1c176852f04461a1a02bc42f005e120433387e3196a015c1f480d709ae37aa02bc0a5085e00bc24086670fc6134496588550f06214c8288cb507d2035c7a38dff0f3a3802000c2a30cce001424083e9259603940e58cc710b2000402b88ad263e1f8c7a585c10b7a4bc4261880a872b1c3c600882487270f3c7c1433d9c6a37e419e84d70306330c42b8e508723120c23f8d7a80ff01fc2c4438f8cc635fa12bc49704ae1b721c6cd4101550e2693e8df6870f10bc1f483d72382389a1c2c03f1e3d0e0e26881231ea10e060028dcc865300b40158e7480d7110488c85ab09e64c8403590df0be617446598522852b1b3c194419b8a7e06ec0cd829486ff126c0e3853f223a19342c741df82ea14dc0ef437b830205ec143435d8946196c3378020856b42dc6ec427184e236a40bf8d8684630434118428b86ba1bec14541ffa386453a0f1c43503fd04fe21b849725c213cc2d58ea500d6078c0df813f05690dd623f859323c1078e24b85ab25c213cc892801520c234f20a8c1510835077e0f181de81db03b491291ec800705fc001855e835314fc0d4437389024cbc97e80ab22623bf21b8c5311971095e2208ea483c70d348f74101806a496a042c0c3006614dc0ba8257228a0e840f18fce80330a4c01b819905da33cc00c8023010a040207fc0ff1a390db65cc808f15a90dae3308f47054622943fd87fe812302445614367a52a467a1b2c3b507724e6a0c5c5930a62062a1afc70f24710cde23f833686b7140420f435989064bf41abc5311d5221421aac47b22890d0e38392388683191c35a88a6867b382c6fc81771c690cee0258fb685e30fac244914880bb00d402e410585e2041219bc4831e2d0cd63ca92bc8667432499343298d9a108a193cf211c7231a47af42c397b63902118cd6f034635b20d9cd77014a388a04ec10d0139050e8b380ee81ff344c98187b8815b0a1464c405d8b8a4f7c8cf4031861e0c34036814280132c8c44d800927a5008611883270062008407f83290a6219b423f800525fa214c428905126760b0c056805d0526259c0d9405d88fe0ccc02e8d3f1e890cce19980aa85874144161432981fe00841938231006202c433692fd10a64144298847f26760b0e40890f112ce0a4c716426f97b638e207fc021064e08c4336803106520cd497e8851017e0cdc02e8d3f0585017629885930cda03fc220826f00ba4b32161c66d25fa214442688590ff2164c23f8dd31e4e09cc16182970882038a19bc66d25fa21643fc88530fd21f6482880050a6211fc6e680ab1e423bc401682731e7e0b241e4821d102218ac148822f12ce1c041a482dd011e0e6a19ac5310cda11fc00292fd10a64cec0578e3925920caa199cef11e7d0ca60108327046219b401892fd10a6216482887d90fd21fe419480b7016235d4710802d04e60874878862b05920a441178e2d0e020f241a482dd032e0e6a197d33f1e4d0cae057827f1c7d0ca6193933b004109d624c8274846308c4193c0311ece004c727802107d20c7e2468531053a0bf68ae800909b10b361f482fd23490a26298848d05110aae1f482fd25410a260d5916d053a09463c680a08467052c177423180420fa40d941b785fa41920a4c1491d5101762ec84e700b906ce33680de80630084018859308fe4ed48d8419f97b635da0c5cf85080a134421384a682933d2c2b5918c8233))))) (q (q (q (ReplayFast.packedGroup 6 0x16c0088c9f089e47348c18df309a205fc12990b71c8900a688b8001016e0964008401784fe004600080af0052004400b80aa80531684008800503aa2f6c72340118022005e05b8000802300440468337020d004692780018002005c00883810002005c00880290b2637440338d411ba5019e00080170022019c6ba8483005216846d585931ba2330c6cd85371d52056c428938680cf000400880170052164c6e884f3092e16846d5866d00ce4b7c06c81bd084a109c0358dd2805300440008017012a02c40088017000200a404acbdb1ae900a60088001002e10343368067012a374497e885310a200a44268dd301c6139c13a40e38fd211fc2988375033a4474408829722d5025624d80110002005c6d5840d0cda00a46e992df09e6109c6cc84af06fe214c6cd9085216a3752014c4810129004601480e3002e001463b8c730022164c15a4011802e001463a8c710cda044c1b18149016204646d68dd925fa214c828866d0c561c340084149802e067a08cc005002e038c63b8c73216d044e00280170cda128c6e281f30395038e00280171bb631c4071820d016235dc1ca8dc5041e36e40fe921081c7001400b8ddb27d60256952885310b241443f488ad01c500a6014808d012903f67ca814881c70004336921102c5025600b83910cda0254063c4351f0a02d62dd8008812b005c1c88d7b0b2646249714009853a00243144029811a427c21b8f850b7610dc00b92dd027e012c0148c5a80231c0c29887e920a211fc3368629102216ec00883ef07da062c1468291105205d414d9086811b4e8c046406b852e176466340298cda120c59140178052005c06380010cda01ac2c992fd158e0b0a040c197265501ae000906b050100a600b80c70cda00a411d844d27763e142dd8a51000a19b41968e22805310dc96b84d11f0a173c2e4845708f2010c00b80c70052179c24c882f08264e7c1728ea5009613fc8e6825d0076180c6978081178a14bc8e186f10dee02d414b806b08fe3e142dd811880d719b403580950b3e132c79d406b8cda01ac13982d9054a394a035ce271ce63ad42418179187900a60638017086e115c01480c7086e4b5c268866d09464bf442990851a4e0392014c3371f0a16ec3368029015219b41968e2680530cb47284017800203f40638005002e3d7433692fd10a641440d88f60802f02c40358441174e34fc07e80c7000206cc00b85d900024be4952885910a222b442680e31dfe00a439140e380024be49528851109a216445688530fd2414411485eb000a19b40b192cd09ce3dd40008ec71de2044c0718f45033a34ac0c882b108c605a20d9c2290002031c3368f69002e080a035c441174e176469f80fd018e02c400092f90cda06cc1108eff1dc209cc00b837300d6214414b884d01c50886336859b25f62164428884d005222b43fc80010cda169c19741b3800219b47b480a91e4903f606380050cda128c22691cd25ae134404680b105760c8c33692fb10a6421400282531a4e05fc749408d889a010c33684a32602319404640c7818e350406381b308ae03f425184410ce64c842ec92dd0096000433684a3056615d45ec8981017e16ac6618be5094a08840ad90791d8d088671f8e030a6e44fa0f7c29326fd06ce0638d4101fa07bc06380010cda110496e804b0366056c0548e20836700043368e3f03663c9a0f7c1ef0086031c21b8479081203f433682b3264204fc2f985f10bea0b541658a4316da2f245f88273204a34941ca8c9283df427c07ed131018d03ae77881812105031e07580fd000200140638e391ebe0c9c00091a50f2622b43c687e920a2120c002866d0452058a063c0eb01fa4eec0f7844d1f0a16ec063419b8336099a063c481000a19b419680c683df4eec002866d1c8e1a2c797416382c618a2075c0fd0002001433681ef1ebe03ac11480b1000219b4106820386e6214c42c90510fd222b42408005000219b49718163853e18ac14693fd0e1a08840b141ef889a4eec7c285bb016203f4106866d14a200149ca8f2e81fb03f40008005040638e424188bd20a607ba101c005008611340188f85216e16ec64f84830b9a355a0e5c66d1b8e4a920d9c48305d503f60588001000a19b425182bb00b606cc10681cb1e4203f413982c90fe641440f741cb83963a0c0bf812703de22843e884cd1ec107be8bd8f60839708a49dc8ec302ea077c79f829305da06645608acb15924094566860d0a3e0bba0d9c479216e11349dd92051f0a346c1908cbc82c7353c97840fd800a0f547b040eb81523c82063c0a91c45029629f812c811b02c423c849b086e3e1466c92cd25ae17242f985f10102008409e84fb01a60bd4154406b8cce4e5c9754029852e038a00bc5930b423bf2000c01700d600041328bdb00510006000802900d6445c1c6400180d600a400b8001222e36ca035c02900d600a40028017011a097c5ed408d9a8200a40028483002e00046408c831bb6330c36e8da31b221f2429b817901d630f2035cbdb002e4fa2014c4a30026005c0148d7b072219b41f48531068635fa014c0170946004c0028d77000235046be40179e9a128c99e80170cda128c0098005005e10bc03581b305a21f8c26884d71be639240a3824300523812035c001085e005c035866d0932128c009802f085e0fa422085e72366) (ReplayFast.packedGroup 6 0x86c92842af898e0aea013c43b042a11dc24c86710bce44b46a091950a0a32dc68a82af004e194210bc21706b10f1e1e3827f01764d646a0804b074e0f361448d431bcd0f1e13f8d4107870a041f482950042123429883bfa4721c1c08c43bb972a491a1dcc0210011073632d800882230734088812c876f1c3c1a68bad011e2be211cc09903c20a7411c82668763052405b83b0876b0a743db43b38e0e15fa1d8c4c701c50ebe23a91a087570d348da43a9816e0a52127c449092a11d433884bf0bce093a0cac671232a11941344185805e06541768b71030a1344091916883bb09cc10e81dd099249421d3c4d91b6109a624a85e704d24d621d2c877114645ea1d1cdc9098e037a1d0c1a103563b621b2c03f01960d940c69114873706841ccc175216a21c40f84397898e09d21cac173098e06f21bec37d07850e4683c81d4871f026469584c701e10e36818937502d9057613a8267053a0572028c3cf00a10e261ea8707081d0da624a843d190906a68f9920c827712740d440fb8cc2037c90e921104ca3efc23c80fa80330b0c67f848f0cc20e2413283e906d2037c09d82870a6e042c54a80990b76006209dc13b1cf6026209dcf47110e226c2978fbf02750e2623c8661091e48540044387a4be1e321c2c385097212f46214385989212ec620438197ba12f45ef42ab8a620aaa1a1c78d1f6d0cde83283372319085e0d08342814b124c0524115822a085a1bfd2530f1a34b21bac0b70501008632d866b00410dce7a3870f158903f624780fc81ff063c07f40878cc2021a038c18d00e10276246809c85ef14dc17b424f8866093a171c47105c508462478ea8836f0fac0db852f04210dc609e8710822b0454036435d9f320aea1acc10d05490d5e016804d04e641721a1c1ab03610cf692e878c866f06840b9424f892210849cf8015049d0cc66d58c691dc10cbe7808665054636ac78091a50f524d1a196c66107510cae7a4922284231984151805920ca4d7c3c7871b107e2ecc2c2400180020842193c001279d08b6000822c81ef000407b4325800220ea191c0010dcd09860008260864300049eb431580023382182c00118f10bfe0008c7a85eb0004671409980020262175c0011ab50b860008d5085bf000478642d980023302168c0011ac10b2e0008cfc858b000468042c38002340a15ac00119450ac60008430855300047be42a580023c2a14ac0011bbd0a060008dce84eb00047ad426f80023d8a133c0011ecd09960008efa84bf000471d425d80023a1212cc0011a89094e0008d46847f000474a423b80023a5a111c0011b1908860008e98841b00046624203800239920fec0011ec907ee0008f7a83f300046f041e980023dfa0f3c0011e1d07860008ec483ab000472c41cf8002381a0e5c0011da906f60008eb28367000466f41b180023b4a0cfc0011dad062e0008d9e82e70004765416980023dc20b1c0011edd056e0008e8c829300046eb413380023caa090c0011aa504760008f72823300046f14113800236ba083c0011e4503c60008f3281d7000479b40e3800236ea06fc0011dc903660008e708193000479a40ad8002347a055c0011a4502560008df4811b000472640858002385a035c0011c95019e0008e2480c30004650405b8002390a014c0011af100460008e4e800b066401b90c1019614fc68981c325224b92000c0110002019c05b835d00d6016c002840d04fe02bc19b82b30052018497d8853010a4fcc195408590a614c496440618022384c1f480de805300440008e3d1c323f4c1f485a103c24bac04a829f1c12214c03c914320a20a4c0c880f0800b016c000806706ba128c05b802901560fa400985a104760014256927b1c89016e000806b016e019c1ae805b222e0004055827f26763c4202dd1170906000425180b700b60d5c06992a480b7000401b80b7015602b42228061052a0a8c3188097050a016c0088efd1a0a0e5403c82930ede399c26b82b3047e3d24090811d17361fc41d182ff0a320b144158ba080d7019c1ae84a3000202dc04280eb000a0234009806b25f6214c428905124fa038a035c0670946000405b835d010a03ac04680130b42001400881f900d63f4a046c001016e03ac06480d903f60232075c011000202ac13f80af1c26383c70d83e90b8a0ea4839915909a20a1c0988dec81c750146858e2881b300140088001065602bc71c40c98022079c000408d802200040578e3c810b019c1ae8085011a4bec1b88850811b000405b8011015609fc1ac8eff06d23ba2042c06706ba023400080c904fe02145ed800104fe128c2d280e48193019c1ae808d000a0da4796408d8906000405b80111a923bf40028f5d04fe3da415180c905c24cba042c001016e341477383251e2100a600080b7002202ac0028f5d0b3600a2033c001094602dc0338013249e02ac00285a1011a0a1404280951c5e036422c82331be605fc0998877114645ec72440d9800a07a472440958b4219b4075408d8946000405b924f01560014336803708aa004c0428e230b8a20b40468e2f075250148ac84d1113e37cc3ed814b033205ca046c5a101d5021600080b7249e073a035c5c52729019e00080b7249e02ac2d08029815e0014008826e802f135c042400385be000a008c001002e00040578001016e02ac002866d0052)) (q (ReplayFast.packedGroup 6 0x2640068193016e003406581010e1e00841f14101852a1234298802106bd03fe00681470486134405b820701230244026805d01eb1364078409180ba038a002c091078e001204dc33d013500160488005017203d4144811a81eb36ac73f8efc81230014006826501ae03d404c83cf030202440f081a103c2026438783251762042a048c13b06ca024c04840f5801a035c13280f503c2068407bc39904cd03d60cc803f04b2094c06590c1171a0ba40ce81c903860d2418e91ff1e32053c1408d2104e9035e137828904c901c623180fe800b01c41e3800500de4cf2002c3c7001a001407a80d701be350415740d781ae350407b81730736047207bc199007e0e5402c8489034234a48cb83990f1a03ac3ec88330b8a040207ac25502960a1417780d781ee000414640059a82003404b818d2182468c0e481c301ea001408982c30576037c09881530912171401a84d1073a100406b40058a7e032c0c6816b069235040a0853f019606340b580972346350401f814b08aa474408280050456048207ac00d2182070c0e48097031a468c24e8159022a044c1618455012603d208ac53f001a032c0c6816b0692350408a81419e32052208ac53f019606340b5814b1cf60d4c082c36501320bec387800103022c0a07ac14b008a09ec7eb80f52551027627193c10e2a0bca038c15d0282041403883e10e2a027478980790e120f441bd909907b101c6082806f001a025c12a871500e10416037800d012e041412a84770e16009c04e8f05098e3b9a04ec287009a123492c809c820b00340cc803f00de025c0828255099e125433882930daa09a408a414182ba05041f081610e2a070403c8181213901c623b84531a7619c401f818d23462ed40c78071029a147c2898541256a0b8c2a190eb0bd2178c34a824123f60bcc9ae418f807e032c8d1807123a24ad40d782e28283003401f806f012e06640e0825508ee19c42298bb50e1603e40138115028206846a18eda8283063c76683991eed045601f80310332032c0a080710a820b8c2f485e3044e1a5408a91d0838314943c6848d0381063e2158489005e44d481e8ba90f1e16ec135883f070a185a08fc3e9229504160c791a308e2347468981d726060c6c08f8105057e3e920d7c5e323850576006815d01720c4c6d88531091a11dc1f483191b521c3c38a83e11b6a16541e881ae86331c2c18c8da6862702e41e642e1879e0f6210bc71507c205841a38707035f19ac8ea415d812e02fc0ae821707d206bc1528287091a14e446a41af82ba085c14481b107320aa20aec00d026213440a583e902ba0a94010848d0a6206bc1af8098835f1ee402e80de82bb0a246a182a8811300041f0870f187100360d7815d078e0574044800d009a350413a848922de3c6429b834907ba07820d7c15d01120f1c1338d4304c90576044815d07be3a1a0aec00d0112057405d8e7f04dd05760068089009a057426c8efc82bb09e408dcd431ed5022608d8089035e00340ae8d4102b610ac244804d072235040ad85ab093a14fc7488221113645ea13ec06f04ab025c05f423d879e0a320bbc3bb07f90226044811b878e06ba044c1af001a0f9c24e802f009a01bc6a085ab09ae0fb4044821f0fce20c441b81331f261c647de811b02e6030c29b817902ee433c2ae80ef01320d2438082dd032e0a4c1cf411b87e21c1c08e40899a820b8426b85ab093a0fa404b8427047a0fc40b980c30a6e05e42ae825506ce0c4c43788730b7604cc16e8f951f261da43cd80410b964d3c10d80e9033a092c091807f04fa13d408d808887e306242db811d069219ac1f7d0bb211d0fb6215821f106220f494c84e7091201341f48fae87cf01bc6a084d707120aec0938a8302fe0da466e4389891210ac10f88c5106108f66a0870719b906be11e83df035e114c338849508ee12fc74e85ad1a86399a1c2c5d90e250da62d18388847b06bc05d800d035e0f7c26b867100de025c22984771a7616441f38f130cd61c1c1c2842b1e0a009c1b4912d176e141411e4385870a0d0462343e788a611dc69d859109ae01bc04b8127230a05fc9198051071201e47bb8edb1a56009a1f2cfa50ba2184a0d7c1af07be08fa0d7c00d02ba0f7c01082a90e0e06bca0e821e835f0aa4383802109ae06bc0d8832702f241da0d7c06f035e46cc00e82a90e0e00840c483e3853a18ac44d8f951f7e026c847819d104d0f7e73f800c82bb025c006806f017d0036006815d078f11dc1d3c6710c1100360ae800d078e0e9c6ec8289017636b21d3c15d001a0f3402c80bb074d0f0e0618171034204220aec00d078e05240ae811307860164244916f1e3214dc1a4818b07bb06242db43c3801a0f0a00dc3d1003505760068d43023100361e3800d017205721ecc3e10e2a2c0a0aec0b702ba0992006c0b9016e00341018d430441003605b83c7001a0f6416080de87b300341ec82c102650f66006822a851b026438a83e1213908ae2638d4301d505f614480f0801b02dc00682bb045602dc04c81830e1e1c541f0800121c5003600681439a860472006c22b013205f401b828500660a74466878d00f61fa4419828d001a086c26b8143228908ae01b8293050a0a74466878d0fd220cc146821b045609221ebc537034242321acc0590912233499a80090f1a09ac2dd87e90492) (q (ReplayFast.packedGroup 6 0x2dc05d80810b5600e404181f9029201641a181f90fd2057c0c581890b6e0d24847408387d2020c056848f234a1e34064842b02b63d049298172819302b424791a50f1a1fa415183e91a1a032408281890b6e04561a4828e820b46943c6810502b6057c0ea4105805e2bfc13591a50f1a20cc1ff85bb20a206147a38098819303647a09253037902b611d81691e8212248ba81ca8107020c1c48168810701341f4848f054646943c687930f1e20cc456821f0856020c099835704e60812041d05107d2198431e90f124a61c6c04c8173032e020c99540ab8186135c10f90cd106e067438c8104810302ec040814f2776158406480ab18d204cc056813e8157158405b80c9008611e404b840d006232740558117242614dc0cd81bc819300e408a93bb081603220a7c081016e0c1409f814907d600e40fc848f008611e417f8097277611349098f850b76458429b819b031502060b1808106e9048624793170145042602681208103058c04085ab08be118c01c814f0b1644940848189078216da090c2a326bd042613a83eb0212123c0f092530f1a04820a7c163010209642d59093033a06fc0dd81e1029e09d4279844102a221120a7c537029e04220b1c4770101020e0dd9314810302ec01c837502421e348288109010631a404c8081020d057624b829882a7114c2d4849309e63af467584f323ae21148fd841a829f0a9c19a8300826b11ac2388134829b3a940b6940f003a0b6c594414b8a6614d44234141827a188a09dcbe314ba07ac5e9413980723c1a002c0051dfd04c62da917c8253062c92781b081df0fec15880e901de21040949362825f0ae40f64121a34a042208dc44d08d6119490984070dea43da08ac16903f60b4409f4109800a07f2082d16500fd03fe32d860881f302dc0fc40c5820e09cc50f8283155502461408089820e09d413980532491020e7a381fc807b19847a388af282900e6002803d007201962d683ae8073020c00284790072010c01e85ab016e019404b844d1a82481496b8f850062136c26f85c9216e08b417a8121046e030c0bc8537033a0422041c00508f2010c01e844d2776101c20484d10b76022402680f509b20aa43358082811302dc1d48c6f02310196002803d00ca127463181bb0a7e425485b406580ca00142268005007a02dc96b84db09be4eec0028f8508f2022424c8ea521de4764175804b09b1022601081330292020e139808280cb00142268f850b7612241dc403d80ca00140628065000a024404b80bf00ca0014927803d0646048485b403d81120014227803d000a473402c848901fe03e416c9153036503fe17a9153041903e600290b300c90226032924f000a03e4191812108f2022207cc48900ca001423c8039089e4b5c26d812f0c3e473426f822d02fe3e142dd853f012e03e404482db05ae0c0c1868c23234609841c6816d07b602641e7836c81f3025c0e680f8818b11d41d34091858633fc85b4089889e00f409784070072492a032c00500ca425c2238091018a4b5c7c284d109b6137c2dd8089050e05e47338c6f1cd5022600292d709a202e47c28475092a05bc04b91a3000a16ec07f8d09011103fe63780fe818b02440028065088e4b5c26f84db08ea12540628d091a0e3c4c7d2812d0a5e1c1c335834a818b019405c80c501ff39fc6da40c580ca00142238f850b761dc485c4091800a019484b84470122031496b8f8509a216ec0bf81751cb631bc72f40c5812200140329097088e4b5c7c280b909a216ec06280ff02023b6c22e8e9c81ff363c6f38da10b460f540d087b11045031600280650172125422380c481230014032909701220a240bf8d431d3902460028065088e024407f800500ca111c96b84df09b600147c285bb25ae134423a8495020235946b3808882031dc492340ff800a1254062d2d709a206ac81f923d10de21e402680591d361f540f88ddc812302e403240899f4a2ef40964065800a428c13e800500ca126421a8ea504fe044c18282950446010c23c92d71f0a05fc0f184d109be40fc697886f1f262ef41904065812e02fc002918309a20194044820305760a947c8828681130c9c044809125b248f40ba81d48123001c02c922d02e5022611f8163078606c2032c00500ca0e8c15d40658b5e034c03280990e2a0222032c00508f20d8c144838f02c5003638387d72321001600280bb000a024407f800d1e8208e407f800d1e8202dc0c9814706f2095c08080990b5618c4387804d00ca05cc0bd834d07560ed40ce881f018a0862032c70f005e0134244842b1e322334085916f00ca0b3c1a7878d0f1e0c5429985c10b7a211c3f4883f112a333438941018132062c178814881ff03fc0808107001a051c1bc8257072d040607f800d028e0de405b8f4104ae0404017804d072a14dc08285c503b90416099848922dd04061f4818b01c604640a485370b8a19ac2448a9481ff00340a3819306f216ac995813905de118c8498225048d0246002809104de39fc1ba409181fe024404c83e9016e1c3c0808105036200841a683ee820b1234026832722dd024600680ff032600fc05b8147020a0244268810301820c9c1f48115009a00bc07a85c50042466a08ac295031612340d688d4820b003401f814705260bb4177820104d6008c12685bb0042091207fc0ff07d2) (ReplayFast.packedGroup 6 0x1400c8531009616ec7c2848f0662499c1668da680970014298801b0032007c31382111135007e7758c691b69006e00484532206006c1438537012e00e41598005091e006400f804b22e636aa025c00500320fa4151848f0cc20b3408b913f1b62339c6d6401f85460a1c29b80970ac204340e8804b003e0a4c58e401b8012440c002801908ee34ac00d8531003e012e73f8daa803f123c1f491e3110e36a200dc00908ee34ac0028019003e14fc00d401f800a0a8c00f800908ee34ac04b80390566440c229801907c20cbc00d84930b5218240ac865b011e012c6d48db504e20f4456a404b854646940848f4f0f261e3c38d85d90ff220fc2c2932109ce4a648528eee803f002423b8d2b012e00e41599103000a0064025846b01420cbc1f4809700720acc00280190012006c2d482a3003e2e8c2a38b9c8037123c6d880791e260134330801a809704b42588b9e803f123c408880d0f1a226c04f804d1b52212c6da40058072002402c8ee9003236cc23b80051cd21c2c77a804d09b23c44249815902221c54143837b076d001601c80191b66013400284d91e21001603885bb001200e40258005003236cc02c8ee908a6010423b84930b5218241f6813925ba13cc990801f0bf617dc124824b0a4607bc29540718072012c00280191b6600240268477228a20e445184d90c5203fc78840598096001401c80191b6609cc14e8186809700e400c8db30012425c734802b088e010c23b84090b764eec0ee8ee8803302e4004400d89ea0d149c1400b8a6e490485a4007800e002c24780f9000d002602c8009091e003404d800d0012016404b807f0132012c05f8019012205f40388d2a8123025c025800d001202fc03f809900b2074c90e80d6809701fc04c800d001202dc048820701ea0134071400d8096016424780a3001a0c9c8b983a881470164151848f014601d46a1819e814701640048097003202fa03fc00900b201fc1b58019018d012e02c804b091e14c4964878c80970a8c8d2918d23a6062c05b810c800f14dc247837f0ae6001c3dd8e808013028c0048099015a226c4508fbd018e21747ca805905461c3c1b58f4b0406060c02582a5249e0d72025cf95091e012a063c059015a226c7ca91a506d6044a056cf4700b1028e004809900ff02dc02c8f4711363e5442e821101fa4694832918d1e9614bc1d48149033a1c6c0ae404b8a6247042ad800b0ad2028a004c0ad00fe0244114805901f601fc004804b015a493c02c82a3091e01d4064833718fe0782025c059091e0cb49f7926709ae109c29b804b03a90026056807f00b2198424780c70a624874004845524d209ba063c0590072084444d8cbf01c902b603f82550123016463482290cc2123c05b800d075214c49338281018e0ec203fc07f016e0244071800d009a03d2048c07f016e02b4149820f001a016404880e701e239fc140409182ae016433082a30072025c29880910a9a0caa078c3e900b20a8c24782fd01cd02b602c80ad037a062c006820f064e0b340f040ad80b20a8c2478537015a083c00680e723a638cc3ca811f04b9039e14a82cd04dd02b606c800d1c6603c203fc10500b2198404b80bf006e01fc06c829305120d6411f924f02b501fe04b80bf020a039c0bf80ad0072025c1598289006e01bc02c866105460454149807e822b016408380f1037a113c02540ad820a025c05f80e700b20aac08a80f1015a06f208ac059055605fc04b803900b20a8c33082b3052600dc037807f86b22afc0c8807e812306c40c88090820b039c02c8661054600e404b820301be0a1c0208293032234ac159835108be099405f84d706b20a145cd82bb06b63262073c53700b20a8c2478097017e045c073820300eb01d400580f9801e465a073c059091e38cc07382bb249e0a92073c3d70016454a064c059015b115402540a18d06050202cc03900b207ec00682df1a8607a204dc29d0a7e430490c819d06920e1c050405980720a2416f8e7f01f1012e02c878d0136012c92790650285012e02c853f0f1a0a9c247912f0095026e00680590f1a0a9c247809b225e044a04dc0590f1a0034927906505750166153848f02ae003482887e9106609b4056809b05960b14101826507d2087c8a28811026e17042de8533029619fc421881d01920ac402c8661211e3d1c29d9047075a0482064c42b05764c842ec8068815b14fc08a92188137026c8288cbf0441026e04d836b013102ae093826301cd026e04b819102fe414415387e9231600e465f80eb052602461598abe810701bc12e81270121020621583fe80ff04a40b9404b854e123c3c688a9013e4194050804b0292067424b84f3084a1f840ae40758342494c128400d817600e4041849709e6330c05680750396032422093210bca16ac040802f007202ec26b817905a202ac0618537053a026c0ce807f024603a43cf879b03d2228c439800c819302ec01c807505a2020c12b823a80eb02b404184f3092e02041f485ab091e0a8c8d2878d0f2622b406480ad234a1e3c3c1878d10660204017804d01060ff41c180748193109c99085d9102214bc82d863e815b020c66180b7017602041f480390ac207e4094848f24a602ec05b8083060a02b412b8222815b1e3401c80bb016e07e424780830ac2330c094808106ee109c19d92dc8107)))) (q (q (ReplayFast.packedGroup 6 0x382a086c0051ad9042600281ce820b001464440ff800a37fa07ec0051be503ee0028d7681f300146b940f5800a35ba078c0051c3903a60028e1281cf00146f840e5800a37e204ac0050129038e0028e5081af001472a40d1800a386a046c005011903360028e10810b001404240c9800a3902063c0051c7d02d60028d74815b001472240a3800a3862035c00500d502860028d7a813f001471e409b800a394a04bc0051c7102460028e14810f0014724407f800a35aa033c00500cd01e60028e2880ef00147074075800a38aa039c0051c4501a60028d7e80c30014713405f800a316a02dc005195d01660028060809f001402d4029800a00a2026c005195900460028010809700146534039800a323201bd17b04cd00d6057801f800a004400280b7010a0f54383801f2222026200fc005016e02142d1870707aa19ac1b1862b113622847df8fbd10f642d43b28763039e1b4401a801f00ce462c90890af0536023429d86e904fe205c02d88d7273a1ca200fc005016e02143358707003e18ac4508fbd216a073c43d87650da200d49dd823304be0d5404a4035800a064400f803708aa0ad403085bb0036187430c80670ce617a4695829310fe471402f84631a1d007e002845504d60a14033801b003e097c01a8c130021007e0028455050a019c00d80b7010a428c8c1809509a205fc0808010803700142dd85c51f0a097a00cc0050052006400982808033006414a85310042006c0a483eb090a0efa00dc0050052006414a853111ba2e9c0fc85d9010d006600280290162044c0218479093e0bfc1828019038e14fc08d812c80330014014801b2746052400c818a80370bfc18290b680330fac0fc848700160462006c02b003d0026002809509ae097a003c04b02590016002801b001200340038d430172379a003c01b003200141b58079000e002423b8c6900723b6c6958f3a807300648d2878f107e1e0c3c988810ff21e34828806918d21984151800500360f543138765058e16c434d82770dae22fc463888f1fa2223497985c7022e4a641b78533021e13a2006c00908ee18240048039017216a4002801908ee0134006836b00e2027c6d280591a5613cc6e084c71bb900360278019234a1e4c456878d001200e425d865b0b52124c1518005091e11dc04b92291e96176438d932100e6003436d85ff06e24eac03a852f0b0a13fc159807717d215241c0407788b60f142a28be0801b006432d80090976123c05a800500320a8c8d28793115a123c91485d900e64c847a5871b0ff200242d48493003600e40ec93ab0c3209ac16383c907960f4c03a852f0a6a4f0c006872704b64b5446c88c300ee4a3409d407797ce07ac52f4075a34a1e341668f531ec101ce3c988810ff21e3482883d50eca189c16386d10b760342038c1d900e1013e00c91a50f261fe4004804d000a07641b58c69009e01c61a385a3042d013e00c82a3000a123c00484770e16189404d8eb8809b00641518005091e01d200fc12701d1006e01c80970566002400d84bd00320a8c18f86611301006e00c8005035646343ca82a30b2e14c44bd8572803300e4002800908ee006400f801b007e01c4026842b009e09cc039819d03560e849c28ffb1e72063437e84530e162ed41be816100f2060457d407380320134027801f085600bc2448005241a40dc81e88890f1a1e3c4598125106620fc44b83fd253221ac26981c109d1013603880090036425c00c804d007213647b4404f803e122400c804d000a00bc215820b175201dc97681a50f021dfc4198f95107a0ff47cc87132532134c15085b1009e1772038c07f0012007c00d9097007201c403984c71e4d01ce00d801f091200640028039005e10ac5d4819d034243043f38eb680e30024249847708a601fc00d801f09120064002803904520564039802f08562ea403881a11db901fe004801b003e006401c800503b211dc1398073085601fc2298f3d0e160f840b083470e2a1c3c619407f803e00641398073085600242298071800a0f542d180090b5200e40ec8c3111c601c2039c0090926006c84b8005007211dc7b68f2702b20e6c763401b803e12242068019009a01bc0028039001211dc04b809f012202840bf8127230a454c039827300fe124c7b680430062006c0528ce51091006e004844708e2002423b84b30076124c2d4909109120fac0028039012e4b5c051813d00361bec15982d3278614040ce920d03521e343c883c50fa204bc530407f807201fc9dd8f3880e7001400f8019009a02840158127206a01ca051c043081204c496b40a1813e00e474f4091813e00642b08090813f350c0024091807200147c082791d3d007e00c804d09b2007c00280391a863e0203fc039000a3a2413c8f6880e30a745eb401f801216a42498019000a00e423b84530c120be401d801f09e64c842f285f7180e134402c8071073648cc74f80cd02a6138c8dc4071800a00e46a18edc80b3124c052853f00970e2c00d8584803f001401c8d431ef1006600c8039000a350c6f4401b8a7a1bd40964005801202ec025801b0012114c002801900b2369c77391a500d2124c2d4878d0bb24144990801f0c4e3b8c2dd81b71f0a10ac19840598096006c0048005003231a46d88493003e32fc44d8f9510ba08448c693c51e95012e00d800908a6) (ReplayFast.packedGroup 6 0xb4139800b00830104072817f009501060469097018e171402e85550f2d002e00c800b0081003604680bb01a20f3c0c080408017002c00681148017023423b932b00f200b4139804d01ca0acc16080c7275602ec00585bb057901360469097018e171433b4041811a11dc00c804d01ca02ec84b80d1018e010401781150e1601e402e8d5904e617143e981f50f2d01360468477003203540268115265601e413980bb00aa287434c8a2680ab0c5c09f8ab2809b0234020804b81760342020c70f06c607641ec403d8cd64fea01dc3a51a4d006600c8029017600ec0348041014200f40868231073100f602580190082028401480690e0e19ac23b803d1a5618ac44d939d004e03ea025c019005202ec01d806907aa1c1c88880f88083006401483c70079006605980188053007c0144023817602c40088023000e023402c812f216d008e058917b113e20d43ed866b000e023405b8029025200bc26280671a82013c8b184d1001207147a0809903e6008a01fc09b01660aa201ec005026100ee08980b301e900e601d803108ee1822018c0410d0a0c3418583030d260c3c16a8453016600f423b80bb017234ec01c806d006207dc02691d9007e022c1ea812109ca05545334049890a48e2020c0b3009a0c2c18682b7009604dc347873700761c743328a4317e500f609b803b06160c0c18782d70922114c46f912d0bce09fc00a805f032a16b427d85070072075c02682e30c720f540a6812101ba041201bc0bd01f500962e98049234d008e0858108802f001c071400f869a04f2006c3d101ad002e51083171559001e31880050016001c033800d028e003c149820105de008c67982b30c062e7a007c00b000a003404c8f471136003c0bd8109008e3d04094927d00d5003e0028099001600340c98f47113618c4159829f1206076c8e081091e8201aa006c005011202fa005c005000e019c0448029012a1984005812907d200240068099001e04240bc8017032e021401281271b961e841b4804f084e00da00bc005012a022400380670cc2002c0948009001a0264007810902f20a4c31882b3053e2afa007c293008201640978d2b0322118c05f930700aa456412385bb10fe0822006c66100523d1c1b08183113a228421583730f9a3ef402785370a62422c084806b0b22330c88383930109002e00280072776019a003c661011200140548028800b001433080a9000a114c04480070b7617147c280b4800f2c9c002c007000a01c401e8004800f0034002847701120d8c007806326560a4c385816f002e001c07381110192049c29b8082800f19841f480070236049438390b50b460f54005839910ee122c243819d1102047c07e87630b5213cc1734007824e135c8c287a106d2001c2138087013612cc99092dd09c22cea00bc0b5021a01fc03483e90066005c06184d7216a002c2e0817710e6121c3cd80ee80c7003c330800501fe04e403a400f800a11dc695829f00ea3b3c312400d800a198488184531f0a16ec14f8629114a1fec3128074800f40fc43788731f26003c3cd9207021a003408d4005800a02ec003910300ed001e04480bb062203d2002c0bb01d2023c05d8007023200140c680e907d211dc38580cd026a3d1c052889b2382028a003c0bb01d2022407a800508ee18c426b806300ee34ac066818306c20dcc215852f0a62024405184910b5213cc0034063817603a426b832c800b00140498661011202ec07a80e900ee4eac139802d00c5024e00280bb011f487403b400588ee18c4881800505261c2c05d811901d2135c159829f17360d040788707174500160478f4711363efc05d8004811f02ec06640898172007a007c00f2381015e9dd801c806b00d400c403780224b7c1544025885616740098094803b009412e801d09a2099401b8281024e05fc1b48266806f02bc0944025803a1344132803710ee00941378d2704cd009609493b900ae078200ec26704ca009412e817f003a09bc29880350502049c041c4cd0f9a42143e5407b8b2e28b40d18332804b00741378265004a07840d180f6804b090c09190eb05ba00d4140826f025602649e08107005a09cc10e822f0fb6099c44f917a803b02ac12e8265004a026401a8281024e007403d83cf07c2294a012c25d0276099401a8281024e00740c8807b02fe287a00ec0ab04ca097409d80350502049c094849f038e14fc04790c502ce024c1a4801d004a0a5c1de828f05161fac69587832262022203dc0ab0252127c1328035050201ec09d81c70a7e023c862816701260d2400e802522620a5c1de828f05161fac6958783010502ae055812880f7048c1328035050204a412e807b038e14fc0a08167019e055496a830706720ab40bf80c4828301ec132816f032208f404c407b825244c412e812304ca07840b880c300f502ae9dc813a80f701ec266826680f700d4140827500a60fac01587cd0f9e01ec3b587830436022402080aa827f0cfc1848154827b43c429b8ce8827704ec3358266827709940f0826702731c1c83a90b4806f228c01b4057a16a099a002c00500ad03ce00280f2826f00146524133800a3832098c0051af904be00282b48253001412f4125800a37ea090c005190d047e0028df6823700146f54119800a37b208bc0051c8d04560028e3482230014701410f800a)) (q (ReplayFast.packedGroup 5 0x1c00780390112000c006800b003211dc38580110e0e19ac00b8d3100c214c400a4017805e159c039401587d20122008c7070012001c01c8089000600340059097012e027c33583eb090a14c491c400f800e001438380bb07c21c54335800f01a243f4066400f8cd6001c38380bb07c21c541ea8c3b0ce2003a004c089000e00241e38002801b001c23b80b9074e000a004c00d000e02ec05c8009003100360068011023e02b400380b9017600648c280a2802314c400880fd090a0fa405381248023004426b803b010d004600380b90066006421580110176001a008c4d71eae0ecc07840098012027c07380e9019214c42ca83d502fe049c38390da801b001c007800d0172002e003843b08ee085424a8ea50ce2179c89680271a760b94109850507c900260048017000e0024223811f0136002c051817f25ae4eac26885bb0201002600480070022000c03e8005022d004600880890031004600a80110012001c07e8091088e05fc093808725ae13441b440118012001c0328010802b093c0034011800e000c037807d006d00260078009001a14c426d84df000e134424283eb275616ec05d808900320044092866b15290046003849508ea004402d80f11f4a3e340968bbd02650046298848507d6029a007c0070172000a006c031000d002e0328006801346ac003c0110052001c04280090212002c017802d0252019c107809902f619ac007400b8cd600240848007010a008c03585950e0e00a4315889b113e22849ce87db1f7a013c69390b9034e13440bc8099012a07140338273098a1e5c09484370035002600380850312001c04280090252002c023809480170024094847900160094033400b805200ac38382730f2e113400d4009800e0214011806b07f2002c41b8fbd1a4e134469a800880170fe40038085004601ac383800b00ce00340048d2710ee228c8bc400d803e000c01485cb005e001c0428059025e051c022809d0baa07fc26881b50372458c0a2804e801700a400f8003005e1714854919f0fda020404a84d1084e013c065814711be00540814007803e076405f4003800e023400c800b0006039407980bb0332034408a800d03bd000e00180c702de135c02080d1024e003417b810f0322014408a404181760232001c08d0096023422992d709a2428c881832900f20394093800d01da043c0c88003022900362d180d68017023423b801900160034995807904e6023405d80d1024e039484b80c70b8a079406b400d811a003408a870f01760b84068400d811a003408a8181009500360468477265601e401682730081002e04684770032003408a932b00f2) (q (ReplayFast.packedGroup 4 0x4006801c80030004004804308f24eec00682c319fe037c005831105be113485b840925ae0a942dd84d118de079a000c009000600140008035024e005c139803d0aae1fca000c0050012000c335801303b200740008479008600d4226840925ae16ec268800706d205fc00b400580120012001c0090026076400e8001006a006c0938003000b004c0ec80568007006c0758273043a0c440f48011023a0fac02992490f021e1c3f480e10ff2462c14880c305920a5c1a4819f001e0082000c479006a07641ea800100064cac075831103d20014008811c800b00d418881e9043a09cc00d81270056076400a83eb00a649243c08785210a1f643f480e10fa2462c14880c101860a5c1a4819f001e08bc06d8165033a0012001c035003600ac23c80430322067c03d80c3007e000c08e83eb00a64eec22680eb081209cc2dd92e68017002c00c400784e6001a00dc0150441005e06c8015a1460034009801c800f001c1644003a746000a009c0130005004669f8002801f1ed4001400d8162000a005c0af000500260598002800f00b43f987f50fb208d2002c0d3000a3e6c0f390b90549001611090b9047d000e00384530012425c01c84770176000c06480f1000a035c05c80190016021c2158d3100ea1c2c38a83e102c243ec61940038012) (ReplayFast.packedGroup 0 0x90026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34639 : (runProg 6 (evenMask 217) (s34639,get4 s34639 0) p34639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 46] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h52 h54 h70 h72 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u22 := (R u54 (R u24 (R u21 Z1099 21) 24) 54)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s34639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u72 Z811 72),Z4684,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1737 u38 38),Z5594,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2685 116),Z7057,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u72 Z178 72),Z3756,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1029,Z5005,Z1029,Z1029⟩,⟨(R u37 Z1961 37),Z6022,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2931 121),(R Z7247 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z506,Z4128,Z506,Z506⟩,⟨(R u27 Z1377 27),Z5144,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2253 108),Z6319,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3158,(R Z7452 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u46 Z687 46),Z4407,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1531,Z5366,Z1531,Z1531⟩,⟨Z2424,Z6748,Z2424,Z2424⟩,⟨Z3352,(R Z7848 u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3599,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4907,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1814,Z5690,Z1814,Z1814⟩,⟨(R u101 Z2740 101),Z7085,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3814,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1154 24),Z5066,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z2000 101),Z6138,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2951 57),Z7293,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z560,Z4192,Z560,Z560⟩,⟨(R u27 Z1395 27),(R Z5215 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),Z6371,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3221,Z7522,Z3221,Z3221⟩⟩,⟨⟨Z726,Z4476,Z726,Z726⟩,⟨Z1552,(R Z5428 u22 22),Z1552,Z1552⟩,⟨(R u46 Z2450 46),Z6774,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3420⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3653,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z927,Z4935,Z927,Z927⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5754,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2834,(R Z7136 u128 128),Z2834,Z2834⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5089 u22 22),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u57 Z2067 57),Z6202,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7352 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4272,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1427 91),Z5252,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),(R Z6532 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3269,Z7689,Z3269,Z3269⟩⟩,⟨⟨Z761,Z4556,Z761,Z761⟩,⟨(R u91 Z1592 91),(R Z5491 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u54 Z2558 54),(R Z6805 u128 128),(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z973 91),Z4977,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1890 101),Z5965,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u54 (R u24 Z2863 24) 54),Z7192,(R u54 (R u24 Z2863 24) 54),(R u54 (R u24 Z2863 24) 54)⟩⟩,⟨⟨Z473,Z4052,Z473,Z473⟩,⟨Z1329,Z5121,Z1329,Z1329⟩,⟨(R u108 Z2158 108),Z6263,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3106 57),Z7401,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4336 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1499 u85 85),Z5310,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,Z6622,Z2382,Z2382⟩,⟨Z3286,(R Z7740 u128 128),Z3286,Z3286⟩⟩,⟨⟨Z783,Z4620,Z783,Z783⟩,⟨(R (R Z1656 u88 88) u128 128),Z5557,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2619 u52 52),Z6861,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z816,Z4700,Z816,Z816⟩,⟨Z1761,Z5601,Z1761,Z1761⟩,⟨(R u116 Z2689 116),Z7063,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z191,Z3764,Z191,Z191⟩,⟨(R Z1036 u88 88),Z5042,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1971 37),Z6106,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2937 121),Z7255,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z510,Z4144,Z510,Z510⟩,⟨(R u91 Z1381 91),Z5170,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2257 108),Z6332,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u54 Z3173 54),(R Z7460 u128 128),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨(R u70 Z699 70),Z4420,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1539,Z5400,Z1539,Z1539⟩,⟨Z2431,Z6754,Z2431,Z2431⟩,Z3359⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z883,Z4911,Z883,Z883⟩,⟨Z1819,Z5696,Z1819,Z1819⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z7093,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u72 Z334 72),Z3820,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1168,Z5071,Z1168,Z1168⟩,⟨(R (R Z2033 u8 8) u38 38),Z6164,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2956 57),Z7302,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z577,Z4216,Z577,Z577⟩,⟨(R u27 Z1399 27),Z5225,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),Z6494,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3237,(R Z7530 u128 128),Z3237,Z3237⟩⟩,⟨⟨Z732,Z4508,Z732,Z732⟩,⟨(R u27 Z1560 27),(R Z5441 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2466 108),Z6782,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z4945,Z932,Z932⟩,⟨(R u116 Z1856 116),Z5798,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2840,(R Z7144 u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),(R Z5095 u22 22),(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u121 Z2096 121),Z6215,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7361 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z605,Z4288,Z605,Z605⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨(R u46 Z2335 46),Z6549,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3273,Z7697,Z3273,Z3273⟩⟩,⟨⟨Z766,Z4572,Z766,Z766⟩,⟨Z1606,Z5517,Z1606,Z1606⟩,⟨(R u116 Z2570 116),Z6834,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,Z4983,Z985,Z985⟩,⟨(R u101 Z1895 101),Z5974,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u54 Z2873 54),Z7200,(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨Z481,Z4076,Z481,Z481⟩,⟨Z1345,Z5127,Z1345,Z1345⟩,⟨(R Z2193 u44 44),Z6294,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3118 57),Z7409,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4356 u22 22),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1504,Z5329,Z1504,Z1504⟩,⟨Z2392,(R Z6710 u128 128),Z2392,Z2392⟩,⟨Z3317,Z7761,Z3317,Z3317⟩⟩,⟨⟨Z790,Z4640,Z790,Z790⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5570,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2627 116),(R Z6883 u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3578,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u72 Z820 72),Z4716,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1773,Z5644,Z1773,Z1773⟩,⟨(R u116 Z2693 116),Z7071,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u72 (R u70 Z288 70) 72),Z3786,(R u72 (R u70 Z288 70) 72),(R u72 (R u70 Z288 70) 72)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z5049,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1985 101),Z6112,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2943 121),Z7263,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4160,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5185,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),(R Z6345 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),Z7481,(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u70 Z705 70),Z4436,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1543,Z5409,Z1543,Z1543⟩,⟨Z2435,Z6762,Z2435,Z2435⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z906 u22 22),Z4916,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5710,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2806,Z7120,Z2806,Z2806⟩⟩,⟨⟨(R u72 (R u70 Z381 70) 72),Z3830,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5076,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u72 Z2047 72),Z6170,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z2976 121),Z7311,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4232,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1403 27),Z5240,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6503,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R Z3259 u128 128),(R Z7538 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z747,Z4524,Z747,Z747⟩,⟨(R u27 Z1570 27),(R Z5460 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),Z6788,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R Z4952 u22 22),Z936,Z936⟩,⟨(R u116 Z1860 116),Z5847,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2854,Z7165,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5102,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,Z6234,Z2117,Z2117⟩,⟨Z3052,(R Z7369 u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u108 Z610 108),Z4304,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u21 Z1461 21),Z5293,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 Z2342 46),Z6570,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3277,Z7710,Z3277,Z3277⟩⟩,⟨⟨Z772,Z4588,Z772,Z772⟩,⟨(R u24 Z1621 24),Z5532,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2582 116),Z6843,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3472⟩⟩,⟨⟨⟨Z161,Z3743,Z161,Z161⟩,⟨(R u24 Z1000 24),Z4993,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1901 101),Z5993,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2891 116),Z7207,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z485,Z4096,Z485,Z485⟩,⟨Z1352,Z5131,Z1352,Z1352⟩,⟨(R u108 Z2198 108),Z6309,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3137 121),Z7436,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z672,Z4372,Z672,Z672⟩,⟨Z1512,Z5339,Z1512,Z1512⟩,⟨Z2404,Z6734,Z2404,Z2404⟩,⟨Z3325,Z7774,Z3325,Z3325⟩⟩,⟨⟨(R Z801 u8 8),Z4656,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5581,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2674 116),Z7043,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z826,Z4732,Z826,Z826⟩,⟨Z1788,Z5669,Z1788,Z1788⟩,⟨(R u116 Z2697 116),Z7077,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z320,Z3792,Z320,Z320⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5060,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z1996 101),Z6130,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2947 57),(R Z7271 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4176,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),Z5203,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2265 108),Z6366,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),Z7514,(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u70 Z714 70),Z4460,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1548,(R Z5420 u22 22),Z1548,Z1548⟩,⟨Z2443,Z6768,Z2443,Z2443⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z918,Z4925,Z918,Z918⟩,⟨Z1848,Z5736,Z1848,Z1848⟩,⟨(R Z2828 u53 53),Z7128,(R Z2828 u53 53),(R Z2828 u53 53)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3840,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u24 Z1206 24),Z5083,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u72 Z2055 72),Z6194,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2980 121),(R Z7319 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z592,Z4252,Z592,Z592⟩,⟨(R u91 Z1423 91),Z5245,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),Z6526,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3265,Z7559,Z3265,Z3265⟩⟩,⟨⟨Z753,Z4540,Z753,Z753⟩,⟨(R u91 Z1585 91),(R Z5479 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z6797,Z2537,Z2537⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z964 91),Z4968,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1879 37),Z5866,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2858,Z7180,Z2858,Z2858⟩⟩,⟨⟨Z463,Z3883,Z463,Z463⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5110,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2141 u44 44),Z6254,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7390,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z621,(R Z4320 u22 22),Z621,Z621⟩,⟨Z1483,Z5298,Z1483,Z1483⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6609,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3281,(R Z7732 u128 128),Z3281,Z3281⟩⟩,⟨⟨Z777,Z4604,Z777,Z777⟩,⟨Z1644,Z5547,Z1644,Z1644⟩,⟨Z2594,Z6851,Z2594,Z2594⟩,Z3489⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3749,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1013 u52 52),Z4997,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5998,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨(R u57 Z2917 57),Z7238,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,⟨Z1357,Z5136,Z1357,Z1357⟩,⟨Z2222,Z6314,Z2222,Z2222⟩,⟨(R u121 Z3144 121),Z7444,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u46 Z678 46),Z4392,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R Z1526 u22 22),Z5349,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2415,Z6740,Z2415,Z2415⟩,⟨Z3337,(R Z7796 u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u72 Z805 72),Z4668,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1712,Z5590,Z1712,Z1712⟩,⟨(R u116 Z2679 116),Z7051,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z812 72),Z4688,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1755,Z5595,Z1755,Z1755⟩,⟨(R u116 Z2686 116),Z7058,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u72 Z180 72),Z3757,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u116 Z1030 116),Z5010,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1962 37),Z6024,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2932 121),Z7248,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z507,Z4135,Z507,Z507⟩,⟨(R u91 Z1378 91),Z5146,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2254 108),Z6320,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u54 (R u46 Z3166 46) 54),Z7453,(R u54 (R u46 Z3166 46) 54),(R u54 (R u46 Z3166 46) 54)⟩⟩,⟨⟨(R u46 Z690 46),Z4408,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1535,Z5378,Z1535,Z1535⟩,⟨Z2427,Z6749,Z2427,Z2427⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z859 65),Z4908,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1815,Z5691,Z1815,Z1815⟩,⟨(R (R Z2748 u85 85) u118 118),Z7086,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨(R Z326 u5 5),Z3816,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u24 Z1158 24),Z5067,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2011,Z6140,Z2011,Z2011⟩,⟨(R u57 Z2953 57),Z7297,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,Z4200,Z565,Z565⟩,⟨(R u27 Z1396 27),(R Z5216 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2270 108),Z6372,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3227,Z7523,Z3227,Z3227⟩⟩,⟨⟨Z728,Z4488,Z728,Z728⟩,⟨Z1553,(R Z5429 u22 22),Z1553,Z1553⟩,⟨(R u46 Z2451 46),Z6777,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3422⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,(R Z4937 u22 22),Z929,Z929⟩,⟨(R u108 Z1853 108),Z5757,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2837,Z7137,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),(R Z5091 u22 22),(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R u57 Z2070 57),Z6203,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7353,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z602,Z4276,Z602,Z602⟩,⟨(R u91 Z1428 91),Z5253,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),Z6534,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3270,Z7692,Z3270,Z3270⟩⟩,⟨⟨Z763,Z4560,Z763,Z763⟩,⟨(R u91 Z1596 91),(R Z5492 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u54 Z2559 54),Z6829,(R u54 Z2559 54),(R u54 Z2559 54)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z977 91),Z4978,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),Z5966,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2867,Z7193,Z2867,Z2867⟩⟩,⟨⟨Z475,(R Z4063 u22 22),Z475,Z475⟩,⟨Z1330,Z5122,Z1330,Z1330⟩,⟨(R u108 Z2159 108),Z6264,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3111 57),Z7402,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4344 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1500,(R Z5320 u22 22),Z1500,Z1500⟩,⟨Z2388,(R Z6626 u128 128),Z2388,Z2388⟩,⟨Z3288,Z7743,Z3288,Z3288⟩⟩,⟨⟨Z784,Z4624,Z784,Z784⟩,⟨(R (R Z1657 u88 88) u128 128),Z5566,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u116 Z2621 116),(R Z6862 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u72 Z817 72),Z4704,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1763,Z5630,Z1763,Z1763⟩,⟨(R u116 Z2690 116),Z7066,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),Z3776,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨(R u21 Z1053 21),Z5044,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1972 37),Z6109,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),(R Z7256 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z511,Z4148,Z511,Z511⟩,⟨(R u91 Z1383 91),Z5178,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2258 108),Z6341,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u46 Z3174 46),Z7463,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z700,Z4424,Z700,Z700⟩,⟨Z1540,Z5401,Z1540,Z1540⟩,⟨Z2432,Z6755,Z2432,Z2432⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z892,Z4913,Z892,Z892⟩,⟨Z1822,Z5699,Z1822,Z1822⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R Z7094 u128 128),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u72 Z335 72),Z3823,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1193,(R Z5073 u22 22),Z1193,Z1193⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6165 u128 128),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),Z7305,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z582,Z4220,Z582,Z582⟩,⟨(R u27 Z1400 27),Z5227,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),Z6498,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3251,Z7531,Z3251,Z3251⟩⟩,⟨⟨Z733,Z4512,Z733,Z733⟩,⟨(R u27 Z1564 27),(R Z5443 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2468 108),Z6783,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3436⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z933,Z4946,Z933,Z933⟩,⟨Z1857,Z5829,Z1857,Z1857⟩,⟨Z2841,Z7147,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,(R Z5098 u22 22),Z1254,Z1254⟩,⟨(R u121 Z2100 121),Z6226,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7362,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4292,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u21 Z1449 21),Z5285,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u46 Z2336 46),Z6550,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3274,Z7700,Z3274,Z3274⟩⟩,⟨⟨Z768,Z4576,Z768,Z768⟩,⟨(R u24 Z1614 24),Z5521,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u116 Z2571 116),(R Z6838 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z4985,Z989,Z989⟩,⟨(R u101 Z1896 101),Z5976,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u54 (R u24 Z2874 24) 54),(R Z7201 u128 128),(R u54 (R u24 Z2874 24) 54),(R u54 (R u24 Z2874 24) 54)⟩⟩,⟨⟨Z482,Z4080,Z482,Z482⟩,⟨Z1347,Z5128,Z1347,Z1347⟩,⟨(R Z2194 u44 44),Z6295,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3124 57),(R Z7410 u128 128),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4360 u22 22),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1506,Z5333,Z1506,Z1506⟩,⟨Z2398,Z6731,Z2398,Z2398⟩,⟨Z3319,(R Z7762 u128 128),Z3319,Z3319⟩⟩,⟨⟨Z796,Z4644,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5572,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2630 116),Z7037,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3579,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u72 Z821 72),Z4720,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1785,Z5656,Z1785,Z1785⟩,⟨(R u116 Z2694 116),Z7072,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u72 (R u70 Z289 70) 72),Z3787,(R u72 (R u70 Z289 70) 72),(R u72 (R u70 Z289 70) 72)⟩,⟨(R u70 Z1138 70),Z5057,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u101 Z1986 101),Z6114,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2944 121),(R Z7264 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z534,Z4164,Z534,Z534⟩,⟨(R u91 Z1388 91),(R Z5193 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),(R Z6346 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7482 u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u70 Z708 70),Z4444,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1544,Z5415,Z1544,Z1544⟩,⟨(R u46 Z2437 46),(R Z6763 u128 128),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z908 u22 22),Z4918,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1845,Z5715,Z1845,Z1845⟩,⟨Z2811,Z7123,Z2811,Z2811⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3835,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5077,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2051,Z6174,Z2051,Z2051⟩,⟨(R u121 Z2977 121),Z7312,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4240,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1404 27),Z5241,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6504,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R Z3260 u128 128),Z7541,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z749,Z4528,Z749,Z749⟩,⟨(R u27 Z1571 27),(R Z5462 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),Z6791,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z941 27),(R Z4955 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5848,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2855,(R Z7166 u128 128),Z2855,Z2855⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5103,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 Z2122 46),Z6236,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7372,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z611 108),Z4308,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1467 21),Z5294,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u46 Z2345 46),Z6572,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3278,(R Z7711 u128 128),Z3278,Z3278⟩⟩,⟨⟨Z773,Z4592,Z773,Z773⟩,⟨(R u24 Z1623 24),Z5536,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u116 Z2583 116),Z6846,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3473⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3745,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1001 24),Z4994,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5994,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),Z7210,(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,⟨Z1353,Z5132,Z1353,Z1353⟩,⟨(R u108 Z2201 108),Z6310,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3138 121),Z7439,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z674,Z4380,Z674,Z674⟩,⟨Z1513,Z5340,Z1513,Z1513⟩,⟨Z2409,Z6737,Z2409,Z2409⟩,⟨Z3326,(R Z7775 u128 128),Z3326,Z3326⟩⟩,⟨⟨(R Z802 u8 8),Z4659,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5583,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2675 116),Z7044,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z830,Z4904,Z830,Z830⟩,⟨Z1789,Z5684,Z1789,Z1789⟩,⟨(R u116 Z2698 116),Z7080,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3810,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5061,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z1997 101),Z6131,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2948 57),Z7285,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4180,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z5205,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2266 108),Z6368,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3211,Z7517,Z3211,Z3211⟩⟩,⟨⟨(R Z720 u110 110),Z4464,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1549,(R Z5422 u22 22),Z1549,Z1549⟩,⟨Z2444,Z6769,Z2444,Z2444⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,Z4928,Z920,Z920⟩,⟨(R u108 Z1849 108),Z5748,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2829 u53 53),Z7129,(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨(R u72 (R u70 Z394 70) 72),Z3841,(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨(R u24 Z1208 24),Z5085,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u72 Z2056 72),Z6198,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2981 121),Z7343,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z593,(R Z4256 u22 22),Z593,Z593⟩,⟨(R u91 Z1424 91),Z5247,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),(R Z6529 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3266,(R Z7560 u128 128),Z3266,Z3266⟩⟩,⟨⟨Z754,Z4544,Z754,Z754⟩,⟨(R u91 Z1586 91),(R Z5481 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6798,Z2541,Z2541⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z967 91),Z4972,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1882 37),Z5958,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2859,Z7183,Z2859,Z2859⟩⟩,⟨⟨Z465,Z3888,Z465,Z465⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5115,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2145 108),Z6258,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7391 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z622,(R Z4324 u22 22),Z622,Z622⟩,⟨(R Z1494 u85 85),Z5300,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6610,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3282,Z7733,Z3282,Z3282⟩⟩,⟨⟨Z778,Z4608,Z778,Z778⟩,⟨(R Z1653 u88 88),Z5550,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2615 u52 52),Z6854,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3491⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3750,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1018,Z4999,Z1018,Z1018⟩,⟨Z1958,Z6000,Z1958,Z1958⟩,⟨(R u57 Z2924 57),Z7239,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,⟨(R u27 Z1365 27),Z5138,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2250 108),Z6316,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3149 121),Z7445,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u46 Z681 46),Z4395,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1527,Z5357,Z1527,Z1527⟩,⟨Z2416,Z6743,Z2416,Z2416⟩,⟨Z3339,Z7810,Z3339,Z3339⟩⟩,⟨⟨Z806,Z4672,Z806,Z806⟩,⟨Z1726,Z5591,Z1726,Z1726⟩,⟨(R u116 Z2680 116),(R Z7052 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z813,Z4692,Z813,Z813⟩,⟨Z1759,Z5596,Z1759,Z1759⟩,⟨(R u116 Z2687 116),Z7059,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u72 Z184 72),Z3762,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u116 Z1031 116),Z5034,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1969 37),(R Z6026 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2934 121),Z7249,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z508,Z4136,Z508,Z508⟩,⟨(R u91 Z1379 91),Z5153,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2255 108),Z6329,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u54 Z3167 54),Z7456,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z692 u6 6),Z4412,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1537,Z5398,Z1537,Z1537⟩,⟨Z2429,Z6750,Z2429,Z2429⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z866 65),Z4909,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,Z5693,Z1817,Z1817⟩,⟨(R u54 Z2764 54),Z7087,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u72 Z331 72),Z3817,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u21 Z1160 21),Z5068,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2016,Z6150,Z2016,Z2016⟩,⟨(R u57 Z2954 57),Z7298,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z570,Z4208,Z570,Z570⟩,⟨(R u27 Z1397 27),(R Z5218 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),Z6394,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3233,Z7526,Z3233,Z3233⟩⟩,⟨⟨Z729,Z4500,Z729,Z729⟩,⟨(R u27 Z1554 27),(R Z5431 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2455,(R Z6778 u128 128),Z2455,Z2455⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,Z4939,Z930,Z930⟩,⟨(R u116 Z1854 116),Z5769,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2838,Z7140,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z417 1),Z3861,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),(R Z5092 u22 22),(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨Z2086,Z6204,Z2086,Z2086⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7354,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z603,Z4280,Z603,Z603⟩,⟨(R u91 Z1429 91),Z5255,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2330 46),Z6538,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3271,Z7695,Z3271,Z3271⟩⟩,⟨⟨Z764,Z4564,Z764,Z764⟩,⟨(R u91 Z1597 91),(R Z5493 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u54 Z2560 54),Z6830,(R u54 Z2560 54),(R u54 Z2560 54)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z979 91),Z4979,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1892 101),Z5970,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u24 Z2868 24),Z7194,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨Z478,Z4068,Z478,Z478⟩,⟨Z1331,Z5124,Z1331,Z1331⟩,⟨(R Z2168 u110 110),Z6288,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z3112 57),Z7403,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4348 u22 22),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1501,Z5327,Z1501,Z1501⟩,⟨Z2389,(R Z6686 u128 128),Z2389,Z2389⟩,⟨Z3289,Z7746,Z3289,Z3289⟩⟩,⟨⟨Z787,Z4628,Z787,Z787⟩,⟨(R (R Z1658 u88 88) u128 128),Z5568,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u116 Z2623 116),Z6876,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u72 Z818 72),Z4708,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1765,Z5634,Z1765,Z1765⟩,⟨(R u116 Z2691 116),(R Z7067 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u72 (R u70 Z285 70) 72),Z3780,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5045,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1973 37),Z6110,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),Z7257,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4152,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),Z5181,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2259 108),Z6342,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u54 (R u46 Z3175 46) 54),Z7466,(R u54 (R u46 Z3175 46) 54),(R u54 (R u46 Z3175 46) 54)⟩⟩,⟨⟨(R u70 Z702 70),Z4428,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1541,Z5402,Z1541,Z1541⟩,⟨Z2433,Z6756,Z2433,Z2433⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z898,Z4914,Z898,Z898⟩,⟨Z1825,Z5700,Z1825,Z1825⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z7118,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R Z352 u69 69),Z3824,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1194,Z5074,Z1194,Z1194⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6166 u128 128),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2974 121),(R Z7306 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z586,Z4224,Z586,Z586⟩,⟨(R u27 Z1401 27),Z5235,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z6501,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3257,Z7534,Z3257,Z3257⟩⟩,⟨⟨Z739,Z4516,Z739,Z739⟩,⟨(R u27 Z1565 27),(R Z5452 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2479 108),Z6784,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z4947,Z934,Z934⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5839,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2850,Z7150,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5099 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),Z6228,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7365,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4296,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u21 Z1455 21),Z5290,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u46 Z2339 46),Z6562,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3275,(R Z7704 u128 128),Z3275,Z3275⟩⟩,⟨⟨Z770,Z4580,Z770,Z770⟩,⟨(R u24 Z1615 24),Z5526,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2577,Z6839,Z2577,Z2577⟩,Z3470⟩⟩,⟨⟨⟨Z139,Z3724,Z139,Z139⟩,⟨Z992,Z4986,Z992,Z992⟩,⟨(R u101 Z1898 101),Z5986,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u54 (R u24 Z2875 24) 54),Z7205,(R u54 (R u24 Z2875 24) 54),(R u54 (R u24 Z2875 24) 54)⟩⟩,⟨⟨Z483,Z4084,Z483,Z483⟩,⟨Z1350,Z5129,Z1350,Z1350⟩,⟨(R Z2195 u44 44),Z6305,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3132 121),Z7434,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4364 u22 22),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1507,Z5336,Z1507,Z1507⟩,⟨Z2401,Z6732,Z2401,Z2401⟩,⟨Z3321,(R Z7768 u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z798 u8 8),Z4648,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5578,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2639,Z7038,Z2639,Z2639⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z822,Z4724,Z822,Z822⟩,⟨Z1786,Z5666,Z1786,Z1786⟩,⟨(R u116 Z2695 116),Z7073,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z3789,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u118 118),(R Z5058 u22 22),(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z1143 u85 85) u88 88) u118 118)⟩,⟨(R u101 Z1987 101),Z6116,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2945 121),Z7267,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4168,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),Z5195,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),(R Z6347 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7488 u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z709,Z4448,Z709,Z709⟩,⟨Z1545,Z5417,Z1545,Z1545⟩,⟨(R u46 Z2438 46),Z6764,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z909 u22 22),Z4919,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u108 Z1846 108),Z5723,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2824,Z7126,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z384 72),Z3837,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5081,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u72 Z2053 72),Z6178,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 Z2978 121),Z7315,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4244,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1421 91),Z5242,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6514,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R Z3262 u128 128),Z7544,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z751,Z4532,Z751,Z751⟩,⟨(R u91 Z1580 91),(R Z5474 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),(R Z6792 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z945 27),(R Z4959 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5849,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2856,(R Z7172 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5104,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2134 46),Z6238,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R Z3074 u52 52),Z7375,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z612,Z4312,Z612,Z612⟩,⟨Z1470,Z5295,Z1470,Z1470⟩,⟨(R u46 Z2348 46),Z6596,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3279,Z7725,Z3279,Z3279⟩⟩,⟨⟨Z774,Z4596,Z774,Z774⟩,⟨(R u24 Z1626 24),Z5540,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2587,(R Z6847 u128 128),Z2587,Z2587⟩,Z3475⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3746,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1003,Z4995,Z1003,Z1003⟩,⟨(R u101 Z1932 101),Z5995,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2915 57),Z7213,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨(R u108 Z2203 108),Z6311,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3142 121),Z7442,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u46 Z675 46),Z4384,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1519,Z5341,Z1519,Z1519⟩,⟨Z2411,Z6738,Z2411,Z2411⟩,⟨Z3327,Z7789,Z3327,Z3327⟩⟩,⟨⟨(R Z803 u8 8),Z4660,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5588,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2677 116),Z7045,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4905,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1812,Z5688,Z1812,Z1812⟩,⟨(R u116 Z2699 116),(R Z7081 u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3811,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5062,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1998 101),Z6134,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2949 57),(R Z7286 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4184,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),(R Z5208 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),Z6369,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3219,Z7520,Z3219,Z3219⟩⟩,⟨⟨Z724,Z4468,Z724,Z724⟩,⟨Z1550,(R Z5424 u22 22),Z1550,Z1550⟩,⟨Z2445,Z6770,Z2445,Z2445⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z4930,Z922,Z922⟩,⟨(R u116 Z1850 116),Z5750,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2830 u53 53),Z7132,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨(R u72 Z397 72),Z3854,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u24 Z1210 24),Z5086,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u72 Z2057 72),Z6200,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u121 Z2982 121),Z7344,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4260,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1425 91),Z5248,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),(R Z6530 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3267,(R Z7566 u128 128),Z3267,Z3267⟩⟩,⟨⟨Z759,Z4548,Z759,Z759⟩,⟨(R u91 Z1590 91),(R Z5487 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u54 Z2547 54),Z6801,(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z970 91),Z4973,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z5962,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u54 Z2861 54),Z7186,(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨Z471,Z3890,Z471,Z471⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨(R u108 Z2147 108),Z6261,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7397 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z628,(R Z4328 u22 22),Z628,Z628⟩,⟨(R Z1495 u85 85),Z5304,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6611,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3283,Z7736,Z3283,Z3283⟩⟩,⟨⟨Z780,Z4612,Z780,Z780⟩,⟨(R (R Z1654 u88 88) u128 128),Z5552,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2616 u52 52),(R Z6855 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3493⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3752,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u116 Z1019 116),Z5000,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1959 37),Z6009,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2926 57),Z7240,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z501,Z4123,Z501,Z501⟩,⟨(R u27 Z1368 27),Z5139,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2251 108),Z6317,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3150 121),Z7448,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z683,Z4396,Z683,Z683⟩,⟨Z1528,Z5358,Z1528,Z1528⟩,⟨Z2418,Z6746,Z2418,Z2418⟩,⟨Z3341,(R Z7811 u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u72 Z808 72),Z4676,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1734 u38 38),Z5592,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2682 116),Z7053,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u72 Z814 72),Z4696,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1760,Z5599,Z1760,Z1760⟩,⟨(R u116 Z2688 116),Z7060,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u72 Z185 72),Z3763,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u116 Z1035 116),Z5036,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1970 37),Z6102,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2935 121),Z7252,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z509,Z4140,Z509,Z509⟩,⟨(R u91 Z1380 91),Z5167,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2256 108),Z6330,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u54 (R u46 Z3172 46) 54),Z7459,(R u54 (R u46 Z3172 46) 54),(R u54 (R u46 Z3172 46) 54)⟩⟩,⟨⟨Z698,Z4416,Z698,Z698⟩,⟨Z1538,Z5399,Z1538,Z1538⟩,⟨Z2430,Z6753,Z2430,Z2430⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3604,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z878 u85 85),Z4910,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1818,Z5695,Z1818,Z1818⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7090,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u72 Z332 72),Z3818,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u21 Z1164 21),Z5070,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2032 u38 38),Z6162,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2955 57),Z7299,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z576,Z4212,Z576,Z576⟩,⟨(R u27 Z1398 27),(R Z5221 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),(R Z6398 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3234,Z7529,Z3234,Z3234⟩⟩,⟨⟨Z731,Z4504,Z731,Z731⟩,⟨(R u27 Z1559 27),(R Z5432 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2460 u44 44),Z6779,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,Z4940,Z931,Z931⟩,⟨(R u108 Z1855 108),Z5784,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2839,Z7143,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z424 1),Z3862,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5093 u22 22),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u121 Z2093 121),Z6213,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7360,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4284,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1430 91),Z5256,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2332 46),Z6540,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3272,(R Z7696 u128 128),Z3272,Z3272⟩⟩,⟨⟨Z765,Z4568,Z765,Z765⟩,⟨(R u91 Z1598 91),Z5516,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2565 u52 52),Z6831,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z980 91),Z4980,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),Z5972,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u24 Z2869 24),Z7197,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,⟨Z1344,Z5125,Z1344,Z1344⟩,⟨Z2170,Z6293,Z2170,Z2170⟩,⟨(R u57 Z3117 57),Z7406,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4355 u22 22),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1503,Z5328,Z1503,Z1503⟩,⟨Z2390,(R Z6688 u128 128),Z2390,Z2390⟩,⟨Z3290,(R Z7747 u128 128),Z3290,Z3290⟩⟩,⟨⟨Z789,Z4636,Z789,Z789⟩,⟨Z1659,Z5569,Z1659,Z1659⟩,⟨(R u116 Z2626 116),(R Z6877 u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z819,Z4712,Z819,Z819⟩,⟨Z1772,Z5636,Z1772,Z1772⟩,⟨(R u116 Z2692 116),Z7068,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z3784,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5048,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1974 37),Z6111,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),Z7260,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4156,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),Z5184,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2260 108),Z6343,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u54 (R u46 Z3178 46) 54),(R Z7467 u128 128),(R u54 (R u46 Z3178 46) 54),(R u54 (R u46 Z3178 46) 54)⟩⟩,⟨⟨Z703,Z4432,Z703,Z703⟩,⟨Z1542,Z5403,Z1542,Z1542⟩,⟨Z2434,Z6759,Z2434,Z2434⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u22 22),Z4915,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1831,Z5705,Z1831,Z1831⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),Z7119,(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3825,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5075,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6168 u128 128),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2975 121),Z7310,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z587 u44 44),Z4228,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1402 27),Z5236,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,Z6502,Z2276,Z2276⟩,⟨(R Z3258 u128 128),Z7537,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z745,Z4520,Z745,Z745⟩,⟨(R u27 Z1566 27),(R Z5455 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6785,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z935,Z4949,Z935,Z935⟩,⟨(R u108 Z1859 108),Z5844,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2853,(R Z7151 u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5100 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2112,Z6233,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7368,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4300,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u21 Z1456 21),Z5292,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u46 Z2341 46),(R Z6566 u128 128),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3276,Z7707,Z3276,Z3276⟩⟩,⟨⟨Z771,Z4584,Z771,Z771⟩,⟨(R u24 Z1620 24),Z5529,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u116 Z2581 116),Z6840,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3471⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,⟨(R u24 Z995 24),Z4988,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1899 101),Z5990,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u24 Z2879 24),Z7206,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,⟨Z1351,Z5130,Z1351,Z1351⟩,⟨(R u108 Z2197 108),Z6306,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3136 121),Z7435,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z671,(R Z4368 u22 22),Z671,Z671⟩,⟨Z1510,Z5337,Z1510,Z1510⟩,⟨Z2403,Z6733,Z2403,Z2403⟩,⟨Z3323,Z7771,Z3323,Z3323⟩⟩,⟨⟨(R Z799 u8 8),Z4652,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5579,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2646,Z7039,Z2646,Z2646⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z823 72),Z4728,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1787,Z5667,Z1787,Z1787⟩,⟨(R u116 Z2696 116),Z7074,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z300,Z3791,Z300,Z300⟩,⟨Z1148,Z5059,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z6126,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2946,Z7270,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z544 91),Z4172,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),Z5196,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),Z6362,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R Z3209 u110 110) u118 118),Z7513,(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨(R u70 Z711 70),Z4456,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1546,(R Z5418 u22 22),Z1546,Z1546⟩,⟨(R u46 Z2439 46),Z6765,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3637,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z914,Z4921,Z914,Z914⟩,⟨(R u116 Z1847 116),Z5730,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2827 u53 53),(R Z7127 u128 128),(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),Z3839,(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨(R Z1199 u88 88),Z5082,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2054,Z6190,Z2054,Z2054⟩,⟨(R u121 Z2979 121),Z7318,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z591 u44 44),Z4248,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1422 91),Z5244,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6516,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3263,(R Z7545 u128 128),Z3263,Z3263⟩⟩,⟨⟨Z752,Z4536,Z752,Z752⟩,⟨(R u91 Z1584 91),(R Z5477 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),Z6796,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3692,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z954 27),Z4967,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1878 37),Z5854,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2857,Z7178,Z2857,Z2857⟩⟩,⟨⟨Z462,Z3882,Z462,Z462⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5107,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2135 46),Z6251,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7376 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z618,(R Z4316 u22 22),Z618,Z618⟩,⟨Z1476,Z5296,Z1476,Z1476⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6600 u128 128),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3280,(R Z7726 u128 128),Z3280,Z3280⟩⟩,⟨⟨Z775,Z4600,Z775,Z775⟩,⟨Z1629,Z5544,Z1629,Z1629⟩,⟨(R Z2592 u118 118),Z6848,(R Z2592 u118 118),(R Z2592 u118 118)⟩,Z3488⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3747,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1006 24),Z4996,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 (R u70 Z1935 70) 101),Z5996,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨(R u57 Z2916 57),(R Z7214 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z498,Z4112,Z498,Z498⟩,⟨Z1356,Z5135,Z1356,Z1356⟩,⟨(R u108 Z2205 108),Z6313,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3143 121),(R Z7443 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z677,Z4388,Z677,Z677⟩,⟨(R Z1524 u22 22),Z5347,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2414,Z6739,Z2414,Z2414⟩,⟨Z3331,(R Z7790 u128 128),Z3331,Z3331⟩⟩,⟨⟨Z804,Z4664,Z804,Z804⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5589,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2678 116),Z7048,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3598,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z840 1),(R Z4906 u22 22),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1813,Z5689,Z1813,Z1813⟩,⟨(R u101 Z2738 101),Z7084,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3813,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5065,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z1999 101),Z6136,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2950 57),(R Z7292 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4188,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,(R Z5214 u22 22),Z1394,Z1394⟩,⟨(R u108 Z2268 108),Z6370,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3220,(R Z7521 u128 128),Z3220,Z3220⟩⟩,⟨⟨Z725,Z4472,Z725,Z725⟩,⟨Z1551,(R Z5427 u22 22),Z1551,Z1551⟩,⟨(R u46 Z2449 46),Z6771,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3418⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3645,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z924,Z4931,Z924,Z924⟩,⟨Z1851,Z5752,Z1851,Z1851⟩,⟨(R Z2832 u53 53),Z7135,(R Z2832 u53 53),(R Z2832 u53 53)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3858,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u24 Z1219 24),(R Z5088 u22 22),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2058,Z6201,Z2058,Z2058⟩,⟨Z2998,Z7345,Z2998,Z2998⟩⟩,⟨⟨(R u108 Z598 108),Z4264,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1426 91),Z5251,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),(R Z6531 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3268,Z7688,Z3268,Z3268⟩⟩,⟨⟨Z760,Z4552,Z760,Z760⟩,⟨(R u91 Z1591 91),(R Z5488 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u54 Z2548 54),Z6804,(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z971 91),Z4976,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1889 101),Z5964,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u54 Z2862 54),(R Z7187 u128 128),(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z472,Z3891,Z472,Z472⟩,⟨Z1324,Z5119,Z1324,Z1324⟩,⟨(R u108 Z2157 108),Z6262,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3105,Z7400,Z3105,Z3105⟩⟩,⟨⟨(R Z640 u5 5),(R Z4332 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1498 u85 85),Z5305,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6612,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3284,Z7739,Z3284,Z3284⟩⟩,⟨⟨Z781,Z4616,Z781,Z781⟩,⟨(R Z1655 u128 128),Z5555,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2618 u52 52),Z6858,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3754,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u116 Z1025 116),Z5003,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1960 37),Z6010,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2929 57),Z7243,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,⟨(R u27 Z1374 27),Z5141,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2252 108),Z6318,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3155,Z7451,Z3155,Z3155⟩⟩,⟨⟨(R u46 Z684 46),Z4404,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1529,Z5360,Z1529,Z1529⟩,⟨Z2420,(R Z6747 u128 128),Z2420,Z2420⟩,⟨Z3351,(R Z7817 u128 128),Z3351,Z3351⟩⟩,⟨⟨Z809,Z4680,Z809,Z809⟩,⟨(R Z1735 u38 38),Z5593,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2684 116),Z7054,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34639 ok34639)
