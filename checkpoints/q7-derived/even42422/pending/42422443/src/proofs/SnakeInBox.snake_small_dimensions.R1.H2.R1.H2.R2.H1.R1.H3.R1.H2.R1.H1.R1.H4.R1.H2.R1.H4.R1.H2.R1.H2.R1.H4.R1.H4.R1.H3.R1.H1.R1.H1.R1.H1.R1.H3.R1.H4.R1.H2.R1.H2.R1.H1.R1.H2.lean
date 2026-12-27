import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s38475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 8781641078763290329156) (lf 57349)) (node (lf 59927477755949) (lf 126457260564582) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925315) (lf 9298194933431208296488) (lf 1925315) (lf 1925315)) (node (lf 140203773255855) (lf 8781541966586139164680) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6198790635083801870468) (lf 3473789) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1387172460663054386) (lf 774706006990356510) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8120967193) (lf 9372081019704308629600) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 8707745985290935238668) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 1116999920173121560) (lf 14429708439) (lf 14429708439)) (node (lf 33539064438813) (lf 9150296712871999160344) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838175) (lf 655411) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345131196) (lf 8707755000186771390490) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362330137) (lf 878304193461829676) (lf 4362330137) (lf 4362330137)) (node (lf 141300197744829) (lf 1008916278163537948) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047274597) (lf 1062970470351863900) (lf 7047274597) (lf 7047274597)) (node (lf 3227907) (lf 140752253354076) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138823) (lf 3178833) (lf 1153030364848586822) (lf 1138823)) (node (lf 3288719399) (lf 1026938372113596502) (lf 3288719399) (lf 3288719399)) (node (lf 663631) (lf 9298113870836938735660) (lf 663631) (lf 663631)) (node (lf 7449747505) (lf 9445732839631948070920) (lf 7449747505) (lf 7449747505))) (node (node (lf 7526974222789667537028) (lf 94567664803884) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564839) (lf 837764098355052588) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 1062947927477813256) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 8560280119092047478796) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10404369013426366930962) (lf 963877533110681628) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916399665325) (lf 8412426952121298173980) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101313244) (lf 16577822828) (lf 15101313244) (lf 15101313244)) (node (lf 141304358887615) (lf 9445777885523826507802) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6912548903) (lf 1026916381881040942) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 9298194926834138529820) (lf 1859779) (lf 1859779)) (node (lf 136904835899561) (lf 6936606350433440595976) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211535) (lf 8191237171017337569328) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1153042459476590672) (lf 13221568645)) (node (lf 35737416622121) (lf 1117018061242564708) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 1135017069743407162) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 8781343810401557757964) (lf 1007715) (lf 1007715))) (node (node (lf 96766755176584) (lf 117660831580246) (lf 96766755176584) (lf 96766755176584)) (node (lf 8120639529) (lf 864790094165835828) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 990890333708189708) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816747) (lf 108861986488346) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241361933) (lf 864777999202385950) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808194401697948) (lf 7084324429206577840156) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134568226422340206660) (lf 891820490371940420) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023808609) (lf 12617121852) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10920940896786378440712) (lf 1135014320561684532) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127008023060679) (lf 9298113863140357341214) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 8707556831907562078216) (lf 16846266603) (lf 16846266603)) (node (lf 3375401) (lf 8781641067768174051376) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 9445777921807710224476) (lf 1188963496369373188)) (node (lf 106114751766673) (lf 711654512695427100) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 1117019164847833190) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 792710505600253964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295670941) (lf 711652313336627224) (lf 14295670941) (lf 14295670941)) (node (lf 94905178124558541550665754) (lf 1008922874427998292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 98416626106394) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768221) (lf 9445525683944693301274) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6375596059) (lf 878300894658461736) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 9371729701549977747484) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 999907980940656710) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002337) (lf 120959567364166) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3959808045) (lf 1008913531800387648) (lf 3959808045) (lf 3959808045)) (node (lf 127556839325832) (lf 7822257249148155150376) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590573) (lf 8117360100739585015816) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424567) (lf 8707908141265799938108) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 8781650085962545086532) (lf 155655)) (node (lf 130304812916909) (lf 139651400097918) (lf 130304812916909) (lf 130304812916909)) (node (lf 8634058124478226382986) (lf 8264925065921484406828) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1144045712696787118) (lf 1044909887320621064) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7379454317793767399558) (lf 3408255) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 466983) (lf 109961767157790) (lf 466983) (lf 466983)) (node (lf 6241869851) (lf 806221308240166920) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 8117459182130410602508) (lf 16443547829) (lf 16443547829))) (node (node (lf 204823) (lf 711654512359882780) (lf 204823) (lf 204823)) (node (lf 35738221977629) (lf 9150539907251877609496) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 14764703795) (lf 8657838175) (lf 8657838175)) (node (lf 9445872510601273245884) (lf 1044919782925271066) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6509797401) (lf 954870334929666092) (lf 6509797401) (lf 6509797401)) (node (lf 141300197695665) (lf 8412670146501176623132) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274537) (lf 1112516666208354398) (lf 7047274537) (lf 7047274537)) (node (lf 3383707) (lf 140752387571806) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3342673) (lf 9445723866517553774662) (lf 1204363)) (node (lf 131403519221927) (lf 1135024766928781398) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449862223) (lf 9372080991117006307372) (lf 7449862223) (lf 7449862223)) (node (lf 8657936465) (lf 8781713103371979554824) (lf 8657936465) (lf 8657936465))) (node (node (lf 3154370567) (lf 98965711314996) (lf 3154370567) (lf 3154370567)) (node (lf 2023591) (lf 963864887921655852) (lf 2023591) (lf 2023591)) (node (lf 68725718556701) (lf 1153019920025387016) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 8560289126291302236172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043492070650799079562) (lf 1116978478823964700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021021) (lf 6420223628153316507676) (lf 139100906021021) (lf 139100906021021)) (node (lf 1859683) (lf 17181892736) (lf 1859683) (lf 1859683)) (node (lf 140203773386943) (lf 103365904662576) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11342766215) (lf 1135014320159031342) (lf 11342766215) (lf 11342766215)) (node (lf 1459212463387459588) (lf 9372080982320913285148) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1117020816129425576) (lf 8117197971152999383048) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326223) (lf 891809488611885104) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3457381) (lf 1153043558988234832) (lf 1105927)) (node (lf 3288703017) (lf 1144039659006836836) (lf 3288703017) (lf 3288703017)) (node (lf 7852499029) (lf 9298194943326812946490) (lf 7852499029) (lf 7852499029)) (node (lf 2007267) (lf 107761535320076) (lf 2007267) (lf 2007267))) (node (node (lf 1728659) (lf 125353990381668) (lf 1728659) (lf 1728659)) (node (lf 12416622745) (lf 1116994971833925690) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 1071955127001006092) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846119099) (lf 127553684439066) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861595) (lf 1008893187278503966) (lf 12684861595) (lf 12684861595)) (node (lf 4362592315) (lf 8486276978811053899804) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681093) (lf 999906881429028932) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023611969) (lf 129754989428796) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 128104984289447) (lf 963877535123947578) (lf 128104984289447) (lf 128104984289447)) (node (lf 7896134315035445444742) (lf 9298194927933650157598) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742821) (lf 103363220307976) (lf 7315742821) (lf 7315742821)) (node (lf 3162411) (lf 8707908134668730171440) (lf 3162411) (lf 3162411)))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 8781695136252470034526) (lf 84122371432583)) (node (lf 864788446912512144) (lf 810733704497758236) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1108003719927611542) (lf 9150593983432754987092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131093) (lf 8707655913298387664908) (lf 8121131093) (lf 8121131093))) (node (node (lf 954862087250788484) (lf 878300893584719896) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1126004373065261234) (lf 1008923973939626070) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194702) (lf 1062947928685772826) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067049149) (lf 8707709964190497603610) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6375596059) (lf 954870334661230632) (lf 6375596059) (lf 6375596059)) (node (lf 17114325179) (lf 7084387479601361141788) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643271) (lf 120952453726259) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358772929) (lf 130855172161606) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1342130966160048162) (lf 1116998270033264704) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876635) (lf 1008916278968844328) (lf 876635) (lf 876635)) (node (lf 1135037413930401964) (lf 7305757404690416893960) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3391803) (lf 8707755023276515573828) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 9445777908613570691140) (lf 548883)) (node (lf 129754989985965) (lf 1026937272601968724) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906611405) (lf 7822257251347178405932) (lf 15906611405) (lf 15906611405)) (node (lf 8657952877) (lf 8191345235418162102280) (lf 8657952877) (lf 8657952877))) (node (node (lf 1155085) (lf 83572548526104) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 774711504548495400) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 16577003528) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 9445624755439914237964) (lf 974951) (lf 974951))) (node (node (lf 12416393353) (lf 878297595318222876) (lf 12416393353) (lf 12416393353)) (node (lf 33538661785629) (lf 6420178592157042720796) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 14899634270) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634747966) (lf 8560280126788628873242) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1297089471254331416) (lf 1035935128222482476) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1153027620231151792) (lf 9371909845535072895004) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121032745) (lf 1153049059969204328) (lf 8121032745) (lf 8121032745)) (node (lf 3326217) (lf 130857722298476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3244381) (lf 8781695123058330501190) (lf 1597603)) (node (lf 130853696299174) (lf 1117015862219309152) (lf 130853696299174) (lf 130853696299174)) (node (lf 16040714439) (lf 9150539919346505515054) (lf 16040714439) (lf 16040714439)) (node (lf 8657903665) (lf 6493947545257412608012) (lf 8657903665) (lf 8657903665))) (node (node (lf 148439304618014) (lf 105562781081664) (lf 148439304618014) (lf 148439304618014)) (node (lf 4362543157) (lf 1116987275252531244) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 12013633548) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056315) (lf 8707908114877520871436) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 1144021518205829148) (lf 1286173) (lf 1286173)) (node (lf 106115557073053) (lf 8412471988117571960860) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789603) (lf 135801497845808) (lf 15369789603) (lf 15369789603)) (node (lf 9445881518900173848766) (lf 120958090969136) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11745419399) (lf 109964250480692) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 6420241643651337650206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020815994978472) (lf 8781280757807751200776) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3293467) (lf 8781541988576371720240) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3424615) (lf 1071986461069115472) (lf 319495)) (node (lf 97318524526761) (lf 1144040762276560998) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 9150593972437638709312) (lf 14295916741) (lf 14295916741)) (node (lf 2023651) (lf 122055186694156) (lf 2023651) (lf 2023651))) (node (node (lf 12147957907) (lf 136349106659448) (lf 12147957907) (lf 12147957907)) (node (lf 16711688377) (lf 1116998270368809024) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 1153057303689166860) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 7231916395095520575514) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730843) (lf 1116999920575774750) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341807) (lf 7084333436405832597532) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079493) (lf 1112518863486812228) (lf 134706081079493) (lf 134706081079493)) (node (lf 8658067553) (lf 13153992772) (lf 8658067553) (lf 8658067553))) (node (node (lf 128104984289417) (lf 1035935129162006586) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 7822194198753371848744) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 120955406614536) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326251) (lf 7305793462074738245692) (lf 3326251) (lf 3326251)))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 9445795942803289505896) (lf 84122371432581)) (node (lf 417827) (lf 954848892573876252) (lf 417827) (lf 417827)) (node (lf 8120885333) (lf 9298276022413756923988) (lf 8120885333) (lf 8120885333)) (node (lf 8389566517) (lf 7305757406889440149516) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 109964250251288) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 1135033559599251558) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 16577331248) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224653533) (lf 8117450182627737239578) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122056462254230) (lf 1026927928699289640) (lf 122056462254230) (lf 122056462254230)) (node (lf 1581121) (lf 8412553052910864777244) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 135805524607056) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956119745) (lf 15570108496) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1417261) (lf 1144019867797536832) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 1135017068535447592) (lf 1794253) (lf 1794253)) (node (lf 8523735147) (lf 8781496930589865377800) (lf 8523735147) (lf 8523735147)) (node (lf 3309885) (lf 999906875724660804) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 999907975236288582) (lf 1138821)) (node (lf 1062952877965025420) (lf 1135023663659057236) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 9371810775139363586092) (lf 1695823) (lf 1695823)) (node (lf 7449944145) (lf 9445723832432693313544) (lf 7449944145) (lf 7449944145))) (node (node (lf 1206988891270258692) (lf 86871083409438) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 2023609) (lf 109962438246440) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 74772159815688) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 1062926485121794060) (lf 2023655) (lf 2023655))) (node (node (lf 50031738724379) (lf 109961632899100) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187765) (lf 900806797361922076) (lf 106115557187765) (lf 106115557187765)) (node (lf 794705) (lf 16577790056) (lf 794705) (lf 794705)) (node (lf 141304358985967) (lf 8560289133987883630618) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15235080355) (lf 1144021519279570988) (lf 15235080355) (lf 15235080355)) (node (lf 581699) (lf 9150611967044938924060) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 1153057310265835630) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260685) (lf 9445579739234849751088) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 999920069864292432) (lf 4630585349)) (node (lf 1450033) (lf 1144037459983581280) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 9372080992216517935150) (lf 14430150867) (lf 14430150867)) (node (lf 13577380159482921549872) (lf 8117261023746805940236) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 9731932296) (lf 13423370384) (lf 9731932296) (lf 9731932296)) (node (lf 4362543145) (lf 109962840899630) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218701) (lf 882803942651101196) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114833147) (lf 9445795892225754628108) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537051025421) (lf 783713205909569566) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971885) (lf 9371702679952213475356) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971973) (lf 1153018270221000752) (lf 59930430971973) (lf 59930430971973)) (node (lf 8658083965) (lf 130853695766576) (lf 8658083965) (lf 8658083965))) (node (node (lf 1384489) (lf 1026919680415924276) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9297942726354516951070) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 7305604282303086018568) (lf 893035) (lf 893035)) (node (lf 3244321) (lf 1062946276331094064) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 8781650099156684619868) (lf 13355786375)) (node (lf 97318524493969) (lf 1144052853146370172) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443416773) (lf 1117015866312949856) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 140746884644876) (lf 2056371) (lf 2056371))) (node (node (lf 14295474329) (lf 138551552508028) (lf 14295474329) (lf 14295474329)) (node (lf 1531963) (lf 123158725263456) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 1112485875318915098) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 8191147086930162090010) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730829) (lf 774711504212951080) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341871) (lf 8412499009715336232988) (lf 8523341871) (lf 8523341871)) (node (lf 1099005867797004484) (lf 1153057307447263300) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 8658034753) (lf 129755526299716) (lf 8658034753) (lf 8658034753))) (node (node (lf 1044931881915957384) (lf 109964250579008) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 127556839325892) (lf 9297942731852075089960) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792429613) (lf 130851011411976) (lf 68726792429613) (lf 68726792429613)) (node (lf 3473717) (lf 8707755018878469062716) (lf 3473717) (lf 3473717)))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466531) (lf 1035913685866692636) (lf 1466531) (lf 1466531)) (node (lf 8120885273) (lf 9150621006130030886998) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 7305793435686459179020) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 1008913529116033048) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311931) (lf 5829873772398985314328) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 16577495108) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527037) (lf 9445615755937240875034) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552459926) (lf 1144021519011135528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575997) (lf 900825489059872796) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266394278) (lf 140754065293392) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564758855778496) (lf 122060555403356) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 4094009357) (lf 123158725222496) (lf 4094009357) (lf 4094009357)) (node (lf 1794255) (lf 9371900844932887904296) (lf 1794255) (lf 1794255)) (node (lf 8523735087) (lf 9445615746041636225032) (lf 8523735087) (lf 8523735087)) (node (lf 3440961) (lf 1153029265336959044) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 9445723865418042146884) (lf 155653)) (node (lf 59926672416781) (lf 136352865214584) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925339) (lf 9372062974519473537064) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 9445624753240890982408) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12685090997) (lf 783713206245113886) (lf 12685090997) (lf 12685090997)) (node (lf 1549304248956256280) (lf 9150621013826612281444) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980549845) (lf 8781532961585907662860) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 1134990678310223896) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 8265006119719660945432) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 1466448) (lf 794719) (lf 794719)) (node (lf 9445872513900345000124) (lf 9445624763136495632410) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509813785) (lf 878307491996762156) (lf 6509813785) (lf 6509813785)) (node (lf 141300197744817) (lf 1026930676673052700) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 1112519964609069148) (lf 66527500755045) (lf 66527500755045)) (node (lf 3252619) (lf 127558247841886) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 3211601) (lf 8560280150977884684358) (lf 1204359)) (node (lf 7449485359) (lf 1026938375871692886) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 9371900847131911159852) (lf 6375989319) (lf 6375989319)) (node (lf 8657936489) (lf 8707908112678497615880) (lf 8657936489) (lf 8657936489))) (node (node (lf 7527046280383705464964) (lf 107213927612460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564823) (lf 864785696119324716) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 1112518859460280328) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283625) (lf 8707854071681992327180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10404369013426501148690) (lf 1008892087766876188) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021045) (lf 9150296715071022415900) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589668572) (lf 15972810803) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358756543) (lf 8781713113267584204826) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6912598055) (lf 1026927929101942830) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 9371981903129110954012) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 7231754255613330292744) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244303) (lf 8560172052492199690288) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155205) (lf 3342687) (lf 1044957166320730192) (lf 1155205)) (node (lf 3288719401) (lf 1117018065000661092) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 9150539925943575281722) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 9445426597056309575692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 123154967126112) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 1008905282241953844) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 999897532962947084) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816731) (lf 10335420442) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241624093) (lf 878307491057238046) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808194401632412) (lf 900814493943431196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418583777348) (lf 107764152664132) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023808577) (lf 120958896275516) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 89464347826477860678582280) (lf 1144021519816441908) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007083520135) (lf 9150593953745941037086) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943843) (lf 8781343808202534502408) (lf 16040943843) (lf 16040943843)) (node (lf 3408169) (lf 8560289146082511536176) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1188972292462395396) (lf 3391859) (lf 8781713149551467921500) (lf 1188972292462395396)) (node (lf 106114751733905) (lf 756690508969213980) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976533143) (lf 8265105231896812109908) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 8117360102938608271372) (lf 2007157) (lf 2007157))) (node (node (lf 810733705035399300) (lf 878288798956634136) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105016045559963) (lf 1035944472192270420) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 135800021450778) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224768189) (lf 7231970438291049119770) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 253975) (lf 878304193193394216) (lf 253975) (lf 253975)) (node (lf 17114341567) (lf 6862999529118679597084) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798886) (lf 1062958375723958342) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002305) (lf 122059079008326) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7181033517) (lf 1026926277485690944) (lf 7181033517) (lf 7181033517)) (node (lf 127556839309448) (lf 9297996775047603634216) (lf 127556839309448) (lf 127556839309448)) (node (lf 1135037413930598604) (lf 8560081958509419560968) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473719) (lf 8781695117560772362300) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286727) (lf 3162439) (lf 9445732872617296904260) (lf 286727)) (node (lf 130304007577741) (lf 963886881576763476) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 6862999537914772619308) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712428351662) (lf 1062924286098538504) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7379454317793767399556) (lf 3441023) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 417831) (lf 1008893187614048286) (lf 417831) (lf 417831)) (node (lf 6376087579) (lf 1112466082901360648) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 8560181039900245147660) (lf 16443416757) (lf 16443416757))) (node (node (lf 204809) (lf 878288799225069596) (lf 204809) (lf 204809)) (node (lf 68723839311925) (lf 8265105198911463276568) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 14765416540) (lf 6510321745) (lf 6510321745)) (node (lf 2089087) (lf 1062934181703188506) (lf 2089087) (lf 2089087))) (node (node (lf 6510092317) (lf 1008900883859898412) (lf 6510092317) (lf 6510092317)) (node (lf 869299194305118384) (lf 9150539909450900865052) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032805) (lf 1062971569863491678) (lf 8121032805) (lf 8121032805)) (node (lf 3178761) (lf 129757942218856) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3227993) (lf 8707863110767084290118) (lf 1335435)) (node (lf 131404458762415) (lf 1144031966183538774) (lf 131404458762415) (lf 131404458762415)) (node (lf 778319) (lf 9297996778346138517550) (lf 778319) (lf 778319)) (node (lf 8657936433) (lf 9445795890026731372552) (lf 8657936433) (lf 8657936433))) (node (node (lf 148437157003270) (lf 107214464483380) (lf 148437157003270) (lf 148437157003270)) (node (lf 2023575) (lf 1008900884195442732) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861204) (lf 1153057303420731400) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284664) (lf 8707863078881247084556) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539944263818) (lf 1116999920441557020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557138605) (lf 6862945485923151052828) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 882803945067020336) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106334) (lf 107763951239216) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503532199) (lf 1144021519413788718) (lf 15503532199) (lf 15503532199)) (node (lf 1459221259480481796) (lf 6862945487022662680606) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1049465172316979368) (lf 8190984947447971807240) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162395) (lf 8117459201921619902512) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73735) (lf 3539301) (lf 1062977062656868432) (lf 73735)) (node (lf 4362477613) (lf 1144039662764933220) (lf 4362477613) (lf 4362477613)) (node (lf 7852433477) (lf 9298276008120105762874) (lf 7852433477) (lf 7852433477)) (node (lf 2007251) (lf 108861046964236) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 125357412974692) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 109964048859200) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1071933685114978316) (lf 1826911) (lf 1826911)) (node (lf 9372081034554964132026) (lf 129752707727386) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14832345243) (lf 1026907585788018718) (lf 14832345243) (lf 14832345243)) (node (lf 4362592303) (lf 9150359765465805717532) (lf 4362592303) (lf 4362592303)) (node (lf 134706081112293) (lf 1044942877702815812) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658067577) (lf 130854501072956) (lf 8658067577) (lf 8658067577))) (node (node (lf 128104447402121) (lf 1008913531397734458) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 9372080983420424912926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501035) (lf 107761266884616) (lf 8389501035) (lf 8389501035)) (node (lf 3195179) (lf 8781695110963702595632) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 8781713150650979549278) (lf 110510650499207)) (node (lf 864788446778294416) (lf 837755302262030364) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1108007568553853078) (lf 9298185950421209350228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131061) (lf 8781442889593360089100) (lf 8121131061) (lf 8121131061))) (node (node (lf 954862087519223940) (lf 878304192119652376) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 9224227824150620029082) (lf 1117015862554853472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 11811577904) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224719085) (lf 8781496940485470027802) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218076311) (lf 963877533915988008) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 900822190524940316) (lf 12819226783) (lf 12819226783)) (node (lf 128108608643239) (lf 120958292295760) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304224751841) (lf 140750776959046) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1342130966965370924) (lf 1116999922857476160) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1486246157188972610) (lf 1026930677478359080) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298226494919463764140) (lf 8117414143935113560072) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3440955) (lf 8781541999571487998020) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 8781713136357328388164) (lf 548899)) (node (lf 129754184654988) (lf 1026937276360065108) (lf 129754184654988) (lf 129754184654988)) (node (lf 14832738445) (lf 9297996777246626889772) (lf 14832738445) (lf 14832738445)) (node (lf 7449976913) (lf 8560280116893024223240) (lf 7449976913) (lf 7449976913))) (node (node (lf 147336437276676) (lf 107212585435160) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564857) (lf 783718703803252776) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 1112485874110955528) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 990868890010124300) (lf 974935) (lf 974935))) (node (node (lf 101165338640520) (lf 878300893853155356) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570810925) (lf 6641539521041959993372) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321745) (lf 15570108467) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711704186634616894) (lf 8707854079378573721626) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1297089473536049180) (lf 1116987274916986924) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1153027620231119024) (lf 8412724189696705167388) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835916005) (lf 1153057309863182440) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178765) (lf 140753327095916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 8781713137456840015942) (lf 7158066364012550996100)) (node (lf 130854635831471) (lf 1117015865977405536) (lf 130854635831471) (lf 130854635831471)) (node (lf 16040845519) (lf 9371954891426951331886) (lf 16040845519) (lf 16040845519)) (node (lf 7047094321) (lf 6936669403027247153164) (lf 7047094321) (lf 7047094321))) (node (node (lf 1216014783430770694) (lf 107215269789760) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 3825639465) (lf 1135001673762045996) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 16577036300) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849851) (lf 8781695091172493295628) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378253) (lf 878294296917508126) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472877) (lf 8486258964412544385052) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 1112510066051481648) (lf 15504007331) (lf 15504007331)) (node (lf 9408965512754617893054) (lf 122057602613296) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503581351) (lf 954870335466537012) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 900814494077648926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 9445363544462503018504) (lf 1925227) (lf 1925227)) (node (lf 3326235) (lf 990888681219424304) (lf 3326235) (lf 3326235)))) (node (node (node (lf 581639) (lf 3195245) (lf 1153051255569743952) (lf 581639)) (node (lf 106114751783085) (lf 1135043458626453624) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206597) (lf 9371954901322555981888) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023603) (lf 127552744914956) (lf 2023603) (lf 2023603))) (node (node (lf 14295441555) (lf 136352529252472) (lf 14295441555) (lf 14295441555)) (node (lf 12416524441) (lf 1135012668878323776) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 10335182874) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 7305703371390492999706) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684861581) (lf 1134993976845107230) (lf 12684861581) (lf 12684861581)) (node (lf 4228341791) (lf 7822203199355556839452) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041039229124) (lf 1071964475467087940) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 8658067521) (lf 120959433146436) (lf 8658067521) (lf 8658067521))) (node (node (lf 128105521160329) (lf 1116999922454822970) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 6862972514117985091624) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 122054918258696) (lf 8389501029) (lf 8389501029)) (node (lf 3178801) (lf 8117450201319434911804) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110510650499205) (lf 3539321) (lf 9445804952201567518828) (lf 110510650499205)) (node (lf 417811) (lf 963856091828633628) (lf 417811) (lf 417811)) (node (lf 5839167513) (lf 9372062998708729348180) (lf 5839167513) (lf 5839167513)) (node (lf 7852564565) (lf 8117414146134136815628) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893331) (lf 954870333587488792) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026805) (lf 1135043455203901560) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 12616958003) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224653501) (lf 8560172040397571784730) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581552459926) (lf 1035935127954047016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575929) (lf 9150422815860589019164) (lf 4362575929) (lf 4362575929)) (node (lf 131407143526599) (lf 130853897093200) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124410592) (lf 15838576720) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 4094042157) (lf 1144021520621748288) (lf 4094042157) (lf 4094042157)) (node (lf 1925325) (lf 8486457129393218813992) (lf 1925325) (lf 1925325)) (node (lf 7449960495) (lf 882780299124572168) (lf 7449960495) (lf 7449960495)) (node (lf 3350935) (lf 1044942872669454404) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1044943972181082182) (lf 1204357)) (node (lf 1433647) (lf 1135023667417153620) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8265096202707324796972) (lf 5436465223) (lf 5436465223)) (node (lf 7449944113) (lf 8560289124092278980616) (lf 7449944113) (lf 7449944113))) (node (node (lf 95118293082253) (lf 86871082819614) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564851) (lf 1008898685172187176) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 74774777298952) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 1071933684510752780) (lf 2023639) (lf 2023639))) (node (node (lf 10404224882845128286226) (lf 109964250284060) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557187757) (lf 7822131141761518780444) (lf 106115557187757) (lf 106115557187757)) (node (lf 1056865) (lf 15838576691) (lf 1056865) (lf 1056865)) (node (lf 141304358985951) (lf 8781650062872800903194) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 124256760676515) (lf 878300895061114926) (lf 124256760676515) (lf 124256760676515)) (node (lf 1614019) (lf 9298185919634883772444) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 5682227753418909384712) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293453) (lf 7305793455477668479024) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 1044956066809086032) (lf 4630618117)) (node (lf 26941189365801) (lf 1144037463741677664) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 7084387492795500675124) (lf 14698586323) (lf 14698586323)) (node (lf 13577380159482652917808) (lf 8191048000041778364428) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 96766755176584) (lf 116557897359444) (lf 96766755176584) (lf 96766755176584)) (node (lf 4362543129) (lf 1008901983707070510) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 891811141905858572) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 96767358402586) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069837) (lf 878300893987373086) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971869) (lf 6420241642551826022428) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745918533) (lf 990895284127760444) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841377) (lf 140749300564016) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 57727649128457) (lf 1026927929504596020) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736550504854511682) (lf 900822190659158046) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 909419) (lf 693629114774667272) (lf 909419) (lf 909419)) (node (lf 3277089) (lf 1071953475720052784) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 9445732885811436437596) (lf 13355901063)) (node (lf 106114751783057) (lf 1144052856904466556) (lf 106114751783057) (lf 106114751783057)) (node (lf 1098999269653364932) (lf 1135030264822464608) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859795) (lf 6936768482219049484300) (lf 1859795) (lf 1859795))) (node (node (lf 12147957893) (lf 139647641542782) (lf 12147957893) (lf 12147957893)) (node (lf 4228358203) (lf 125357748519012) (lf 4228358203) (lf 4228358203)) (node (lf 140202833862871) (lf 846775146571595802) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672121417788) (lf 8560081968405024210970) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282651873420) (lf 878296496611885096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 8486285986010308657180) (lf 8523341855) (lf 8523341855)) (node (lf 1099008066820260036) (lf 108863664291910) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70926620958785) (lf 130855037943876) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1044936279962468488) (lf 954870336271843392) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514207752328) (lf 900818892795314216) (lf 110514207752328) (lf 110514207752328)) (node (lf 13429788191944845590572) (lf 7231916385199915925512) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522869) (lf 8560280145480326545468) (lf 3522869) (lf 3522869)))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466515) (lf 1116978479159509020) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 9372081014206750490710) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 882782498147827724) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 1026904287253135384) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504365) (lf 6862900447727854010392) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 13288128563) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664395965) (lf 891797393983979546) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2080612377) (lf 783720902490964012) (lf 2080612377) (lf 2080612377)) (node (lf 8657575985) (lf 8265006121918684200988) (lf 8657575985) (lf 8657575985)) (node (lf 9076843046387410583718) (lf 999920075568562268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157563659344150720) (lf 127558113624156) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 7315365933) (lf 123158725681248) (lf 7315365933) (lf 7315365933)) (node (lf 1925327) (lf 8486529186987256873000) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 891787498379329544) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473729) (lf 8191345268403510935620) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 8560289157077627813956) (lf 286725)) (node (lf 59927477723149) (lf 138551888011388) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794187) (lf 7084333445201925619756) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983726) (lf 990866690986868744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16443220149) (lf 810734804009386014) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 9298276032309361573990) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 9445615748240659480588) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 1135014318682636312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 7896161310237346398232) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329681) (lf 974928) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513899808129212) (lf 990876586591518746) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6510092319) (lf 109964250415148) (lf 6510092319) (lf 6510092319)) (node (lf 106115557171377) (lf 1117002669220626460) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273498665) (lf 1153042462899437660) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 129757271130206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3244369) (lf 8707854103567829532742) (lf 1335431)) (node (lf 909359) (lf 1035945575126450262) (lf 909359) (lf 909359)) (node (lf 7449731143) (lf 9298167914032467279916) (lf 7449731143) (lf 7449731143)) (node (lf 7315726417) (lf 8781695088973470040072) (lf 7315726417) (lf 7315726417))) (node (node (lf 7527046286980976582794) (lf 95667176431662) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2023615) (lf 109962706681900) (lf 2023615) (lf 2023615)) (node (lf 53332555767837) (lf 1071931485487259656) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956185273) (lf 8781641047976964751372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815008792731) (lf 1008913529384468508) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399599773) (lf 9371657643955939688476) (lf 103916399599773) (lf 103916399599773)) (node (lf 17181712606) (lf 15973376110) (lf 17181712606) (lf 17181712606)) (node (lf 140204578824415) (lf 9445795899922336022554) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11342766243) (lf 1035935128356700206) (lf 11342766243) (lf 11342766243)) (node (lf 55531042021381) (lf 9298275991627431346204) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835670185) (lf 7305541231908302716936) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260687) (lf 8707746005082144538672) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3375461) (lf 1062971565098647632) (lf 13221601413)) (node (lf 4362477615) (lf 1135032459752079460) (lf 4362477615) (lf 4362477615)) (node (lf 5704933445) (lf 9298113878533520130106) (lf 5704933445) (lf 5704933445)) (node (lf 2023669) (lf 96766418878476) (lf 2023669) (lf 2023669))) (node (node (lf 1237139) (lf 123154966773827) (lf 1237139) (lf 1237139)) (node (lf 12953526453) (lf 864793392700719162) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811278492) (lf 1044933529236733964) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816699) (lf 120956614574106) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569869) (lf 109964250300446) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298010295745849426076) (lf 7822194192156302082076) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132963) (lf 135802840023108) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658083937) (lf 122058407919676) (lf 8658083937) (lf 8658083937))) (node (node (lf 10920940896786848227336) (lf 878307492936286266) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 127008023044231) (lf 9298167906335885885470) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846282987) (lf 9445426594857286320136) (lf 16846282987) (lf 16846282987)) (node (lf 3424553) (lf 8707863098672456384560) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188972293469052934) (lf 3424627) (lf 9445804943405474496604) (lf 1188972293469052934)) (node (lf 864788446912544936) (lf 774704907478728732) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951430) (lf 9150548947436481200212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 8191147079233580695564) (lf 8389599349) (lf 8389599349))) (node (node (lf 954848893111255172) (lf 878294296514854936) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 138001394393243) (lf 1135023663994601556) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 990890334647713818) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067180253) (lf 8117414153830718210074) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6375596055) (lf 878307491728326696) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 7084360458003596869660) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118569510) (lf 1153030368271532102) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358969569) (lf 127556637229126) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7181131823) (lf 1026927930309902400) (lf 7181131823) (lf 7181131823)) (node (lf 745551) (lf 8265006128515753967656) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 8707655911099364409352) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3522871) (lf 891820483728162884) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 8707908145663846449220) (lf 548871)) (node (lf 130304812884109) (lf 1008922874092453972) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480325) (lf 7084360466799689891884) (lf 15906480325) (lf 15906480325)) (node (lf 9372022478413690945710) (lf 1071931485487497224) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1155211) (lf 3473791) (lf 1155211) (lf 1155211)) (node (lf 516135) (lf 1116979578671136798) (lf 516135) (lf 516135)) (node (lf 14967087323) (lf 806229004821676040) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 8707754992490189996044) (lf 991351) (lf 991351))) (node (node (lf 466969) (lf 756690508633669660) (lf 466969) (lf 466969)) (node (lf 35738221912093) (lf 9150548914451132366872) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838173) (lf 14764925020) (lf 8657838173) (lf 8657838173)) (node (lf 70927023726687) (lf 1071941381092147226) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6510092313) (lf 1026915282369413164) (lf 6510092313) (lf 6510092313)) (node (lf 9445602264933595545776) (lf 9298113862040845713436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258153) (lf 1112519964743286878) (lf 7047258153) (lf 7047258153)) (node (lf 3211529) (lf 130857453863016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3178845) (lf 8781650087062056714310) (lf 1597579)) (node (lf 104465417232550) (lf 1026943869671735392) (lf 104465417232550) (lf 104465417232550)) (node (lf 909391) (lf 900825490267832366) (lf 909391) (lf 909391)) (node (lf 7315529777) (lf 9445804897225986129928) (lf 7315529777) (lf 7315529777))) (node (node (lf 148439304486918) (lf 102264246198330) (lf 148439304486918) (lf 148439304486918)) (node (lf 9076653869361316282518) (lf 1026915282704957484) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839366271999406669852) (lf 806229005090111500) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1121531563521933496) (lf 8781650055176219508748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618171440365453450) (lf 1134992877333479452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138589) (lf 900812294920142876) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 891809487940640816) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106302) (lf 108863462883376) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745419427) (lf 878304193998700596) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 900812295054360606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150634525732254580904) (lf 8559919828922833928200) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195163) (lf 8560181059691454447664) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764803079) (lf 3359079) (lf 1071984262045827152) (lf 4764803079)) (node (lf 4362477609) (lf 1117019164512288870) (lf 4362477609) (lf 4362477609)) (node (lf 121510330785989) (lf 1008916280579457088) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007219) (lf 9395896332) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 126453502009446) (lf 14161240211) (lf 14161240211)) (node (lf 12953526441) (lf 1008911879311720512) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 1112519959240359948) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 130852219371546) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 1026927928028200990) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592287) (lf 9297933718055750565916) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132933) (lf 1112516664463523908) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590881) (lf 140750105870396) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 101716705222793) (lf 1026922978950807610) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 6862963506918730334248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742765) (lf 108860778528776) (lf 7315742765) (lf 7315742765)) (node (lf 3244331) (lf 8781713125362212110384) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 9445795937305731367006) (lf 92919001325703)) (node (lf 434227) (lf 864776900026302492) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 9150621005030519259220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 9445525676248111906828) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087519273092) (lf 864774700667502616) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1126003273486450842) (lf 1135030261064368224) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 12013928496) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719069) (lf 7305793443383040573466) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122608365592731) (lf 1008913530189774888) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 7822257242551085383708) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 135804584968272) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751809) (lf 14764703824) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1342130966965354530) (lf 1135012668542779456) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695949) (lf 1035937876733116456) (lf 1695949) (lf 1695949)) (node (lf 1135037413527748780) (lf 8560136001704948105224) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3522875) (lf 9445624786226239815748) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9445795923012080205892) (lf 9518817198302440767492)) (node (lf 1062952877965025420) (lf 1035944475614822484) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480269) (lf 8265006130714777223212) (lf 15906480269) (lf 15906480269)) (node (lf 7449976881) (lf 8707854069482969071624) (lf 7449976881) (lf 7449976881))) (node (node (lf 147337511018500) (lf 85771571781660) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515687) (lf 837761899331797032) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 846775145363636232) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 999876089399083020) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 878304192388087836) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 6862900449926877265948) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838173) (lf 15570722920) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711701987074490430) (lf 8781641055673546145818) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1297089473536049176) (lf 1116999921515298860) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1153027620096901296) (lf 9298167905236374257692) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108608659657) (lf 1112519965682810988) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195149) (lf 140753461313646) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3293533) (lf 9445795924111591833670) (lf 1089541)) (node (lf 1071961176731410598) (lf 1135030260728823904) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 9298194936729743179822) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657707057) (lf 7231817308207136849932) (lf 8657707057) (lf 8657707057))) (node (node (lf 97316510998665) (lf 13422952587) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639449) (lf 1144008873016803372) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 1112485874379390988) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 9445777877827245113356) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878299) (lf 774706006654812190) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472861) (lf 9150341751067296202780) (lf 139101174472861) (lf 139101174472861)) (node (lf 8634112179769926238370) (lf 1112518862144634928) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2105473) (lf 127555160834096) (lf 2105473) (lf 2105473))) (node (node (lf 15503515783) (lf 963877534721294388) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 8264916051025648255006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 84671522357256) (lf 7449976939) (lf 7449976939)) (node (lf 3178785) (lf 999895880608383024) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 8560289170271767347292) (lf 10134560903)) (node (lf 97318524526737) (lf 1144050654123114616) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832804037) (lf 1008922878186094676) (lf 14832804037) (lf 14832804037)) (node (lf 2056419) (lf 129751768203276) (lf 2056419) (lf 2056419))) (node (node (lf 10537345157) (lf 138548129915004) (lf 10537345157) (lf 10537345157)) (node (lf 16711622825) (lf 1144019868133081152) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 12013748250) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419804) (lf 792718202181648410) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345229) (lf 1135014319085289502) (lf 14832345229) (lf 14832345229)) (node (lf 8523341883) (lf 7895990175650529263644) (lf 8523341883) (lf 8523341883)) (node (lf 1099008067021611234) (lf 1112519962998456388) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889394241) (lf 122058944790596) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 828759099802173576) (lf 1135014320964337722) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128106595147913) (lf 7822203205952626606120) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693613) (lf 127552476479496) (lf 7315693613) (lf 7315693613)) (node (lf 3391797) (lf 8560172059089269456956) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482931) (lf 1008892088102420508) (lf 1482931) (lf 1482931)) (node (lf 8120967255) (lf 9372081013107238862932) (lf 8120967255) (lf 8120967255)) (node (lf 7852564533) (lf 8560136003903971360780) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 963877532842246168) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026797) (lf 1144050654458658936) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 12617932860) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 8707745992987516633114) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122058542669978) (lf 1116999921246863400) (lf 122058542669978) (lf 122058542669978)) (node (lf 4362575921) (lf 9297996768450533867548) (lf 4362575921) (lf 4362575921)) (node (lf 131407143297191) (lf 135805658841168) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564759124410560) (lf 15972810832) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 3288702989) (lf 116561655914580) (lf 3288702989) (lf 3288702989)) (node (lf 1679499) (lf 9150539916047970631720) (lf 1679499) (lf 1679499)) (node (lf 8523735143) (lf 8707745983091911983112) (lf 8523735143) (lf 8523735143)) (node (lf 3375425) (lf 1062957271447371844) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1062958370958999622) (lf 1335429)) (node (lf 401455) (lf 1144030866671910996) (lf 401455) (lf 401455)) (node (lf 6376005711) (lf 8486457131592242069548) (lf 6376005711) (lf 6376005711)) (node (lf 8657952849) (lf 8707863076682223829000) (lf 8657952849) (lf 8657952849))) (node (node (lf 112711552868493) (lf 107212988088350) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466535) (lf 783720902826508332) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 990890333439754248) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 1152998479011381260) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033204142098) (lf 954848892238331932) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187741) (lf 7895918118056491204636) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838161) (lf 15839158380) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985919) (lf 8707908122574102265882) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1368103) (lf 878307492130979886) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9371972895929856196636) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 76974940848136) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326221) (lf 882802289357127728) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3244383) (lf 1062970465587003472) (lf 9463472261)) (node (lf 35737416622125) (lf 1035953267949748324) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 8265006135112823734324) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 8559982881516640485388) (lf 1007733) (lf 1007733))) (node (node (lf 11812348044) (lf 116561319952468) (lf 11812348044) (lf 11812348044)) (node (lf 8120705081) (lf 1026916382216585262) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 98415686582284) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 103364428267546) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 837756401438113822) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905906333) (lf 6641602571436743295004) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598678076773038304280644) (lf 1062952878165819452) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841345) (lf 107764756545596) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10920940896786848227366) (lf 1035935128759353396) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12027664488512300269574) (lf 8265006123018195828766) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 8117261021547782684680) (lf 16040960235) (lf 16040960235)) (node (lf 3293473) (lf 8560280138883256778800) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 8707908158857985982556) (lf 13356032135)) (node (lf 106114751766697) (lf 109961364504600) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 1035953272043389028) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7231916387398939181068) (lf 1859763) (lf 1859763))) (node (node (lf 14295441541) (lf 139651064135806) (lf 14295441541) (lf 14295441541)) (node (lf 4094124059) (lf 126457260146790) (lf 4094124059) (lf 4094124059)) (node (lf 123710025162911) (lf 882803943590625306) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792886373586534460) (lf 8707655920994969059354) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 783718703467708456) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 9150368772665060474908) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611204) (lf 135802974240838) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657838145) (lf 140750642741316) (lf 8657838145) (lf 8657838145))) (node (node (lf 8560118009301034123400) (lf 963877535526600768) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044945627757707400) (lf 9297969753449839362088) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639781) (lf 7305703361494888349704) (lf 139104127639781) (lf 139104127639781)) (node (lf 3359031) (lf 8707854098070271393852) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 1134992877669023772) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 9298185957018279116896) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 8191237151226128269324) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642899) (lf 1026927927625547800) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 7822131139562495524888) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338141) (lf 13289021510) (lf 6510338141) (lf 6510338141)) (node (lf 139104127525053) (lf 8117459189826991996954) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362330141) (lf 878297596391964716) (lf 4362330141) (lf 4362330141)) (node (lf 96718788228421268288241712) (lf 9298023790048298139676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870067985174806694) (lf 1044956071842349148) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162371) (lf 129757136912476) (lf 3162371) (lf 3162371))) (node (node (lf 7315234829) (lf 125357748478052) (lf 7315234829) (lf 7315234829)) (node (lf 1695883) (lf 9150611973642008690728) (lf 1695883) (lf 1695883)) (node (lf 140203773485231) (lf 8191246156226359771144) (lf 140203773485231) (lf 140203773485231)) (node (lf 3522881) (lf 8560280149878373056580) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 8707863109667572662340) (lf 548869)) (node (lf 103915728511117) (lf 138551888470140) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925259) (lf 900815594528817196) (lf 1925259) (lf 1925259)) (node (lf 1076488969238724782) (lf 999873890375827464) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098981675520925874) (lf 837756401773658142) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376104027) (lf 9372081032898448162936) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 891789697402585100) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 8265096191712208519192) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510338129) (lf 2023504) (lf 6510338129) (lf 6510338129)) (node (lf 9335178535360133824700) (lf 999883785980477466) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362313753) (lf 954857688331354156) (lf 4362313753) (lf 4362313753)) (node (lf 141300197728433) (lf 1135017067730141212) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121032807) (lf 1044957171353976926) (lf 8121032807) (lf 8121032807)) (node (lf 3547567) (lf 130856782774366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3260753) (lf 8781641079862801956934) (lf 1597575)) (node (lf 7449468967) (lf 1117010368419266646) (lf 7449468967) (lf 7449468967)) (node (lf 647239) (lf 9372062976718496792620) (lf 647239) (lf 647239)) (node (lf 7315726385) (lf 9445777875628221857800) (lf 7315726385) (lf 7315726385))) (node (node (lf 7527046286980775231620) (lf 107214061830190) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1368215) (lf 954857688666898476) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 1071931486091722760) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284712) (lf 9445723834631716569100) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6862900449933387776138) (lf 1026906486276390940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021037) (lf 6346436651858344083484) (lf 139100906021037) (lf 139100906021037)) (node (lf 17181712604) (lf 17181335680) (lf 17181712604) (lf 17181712604)) (node (lf 140204578693311) (lf 9445804907121590779930) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 11745435815) (lf 1116999921649516590) (lf 11745435815) (lf 11745435815)) (node (lf 1459221260487139394) (lf 9372062967922403770396) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117020816129425608) (lf 630578719991365640) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293455) (lf 8781532981377116962864) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1613957) (lf 3391845) (lf 1071978764487606352) (lf 1613957)) (node (lf 35737416605737) (lf 1135032463510175844) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820741) (lf 9371900854828492554298) (lf 6241820741) (lf 6241820741)) (node (lf 2056437) (lf 103363488743436) (lf 2056437) (lf 2056437))) (node (node (lf 1269907) (lf 123158389719136) (lf 1269907) (lf 1269907)) (node (lf 12416622761) (lf 1008908580776837178) (lf 12416622761) (lf 12416622761)) (node (lf 9298154428528259072156) (lf 1062947927746248716) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16846250171) (lf 122056126218266) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361549) (lf 963877533244899358) (lf 10537361549) (lf 10537361549)) (node (lf 1564735) (lf 8264916049926136627228) (lf 1564735) (lf 1564735)) (node (lf 128108474425541) (lf 990899682174271556) (lf 128108474425541) (lf 128108474425541)) (node (lf 8658083905) (lf 127555966140476) (lf 8658083905) (lf 8658083905))) (node (node (lf 97318121824393) (lf 109964250529850) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 9371954882630858309662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 96766150443016) (lf 1941613) (lf 1941613)) (node (lf 3457321) (lf 8781650074967428808752) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188972293469052932) (lf 3252619) (lf 8707908159957497610334) (lf 1188972293469052932)) (node (lf 797232803100295312) (lf 783712106733486108) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108007568553951382) (lf 8412724220483030745172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131109) (lf 8560081960708442816524) (lf 8121131109) (lf 8121131109))) (node (node (lf 954862087519273106) (lf 878296495538143256) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 855787295844221082) (lf 1144030863249358932) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699579551) (lf 1044933530176258074) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180221) (lf 8560136011600552755226) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778271) (lf 109964250382376) (lf 778271) (lf 778271)) (node (lf 12819325087) (lf 9297969746852769595420) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 1153057307581481030) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969537) (lf 129755660517446) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1342104577880981538) (lf 1035935129564659776) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 876623) (lf 963880282695057448) (lf 876623) (lf 876623)) (node (lf 1067481769849749676) (lf 8781442887394336833544) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3359035) (lf 8117459212916736180292) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 8781695121958818873412) (lf 286739)) (node (lf 103365905588364) (lf 1008922877850550356) (lf 103365905588364) (lf 103365905588364)) (node (lf 13758931085) (lf 7084387488397454164012) (lf 13758931085) (lf 13758931085)) (node (lf 7449976937) (lf 1152996279988125704) (lf 7449976937) (lf 7449976937))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123072213014) (lf 1134993977180651550) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 1112473779482869768) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 8781541968785162420236) (lf 1040503) (lf 1040503))) (node (node (lf 10268893321) (lf 878294296783290396) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311917) (lf 9150593950447406153752) (lf 68723839311917) (lf 68723839311917)) (node (lf 794717) (lf 16577691740) (lf 794717) (lf 794717)) (node (lf 115457138711704186634747998) (lf 1153006175592775706) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1297071879068287000) (lf 1026927928967725100) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1153027620231151800) (lf 8265105201110486532124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500738601) (lf 1112519965414375528) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227913) (lf 140753058660456) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3195229) (lf 8707908146763358076998) (lf 1597587)) (node (lf 1071961176731410598) (lf 1026943873429831776) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972615) (lf 8265006131814288850990) (lf 14966972615) (lf 14966972615)) (node (lf 8657903697) (lf 84671790792716) (lf 8657903697) (lf 8657903697))) (node (node (lf 148439304617990) (lf 107214867136570) (lf 148439304617990) (lf 148439304617990)) (node (lf 1515577) (lf 1035922481959714860) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 1112473779751305228) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315186360) (lf 9445732841830971326476) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618172539877081226) (lf 1135014318951071772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 7822176177757792567324) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772459235) (lf 891809491229130800) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099733975230) (lf 11811815472) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503515811) (lf 878307492533633076) (lf 15503515811) (lf 15503515811)) (node (lf 125908377215173) (lf 9150341752166807830558) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129196200) (lf 8707493781512778776584) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277083) (lf 8707755012281399296048) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3408231) (lf 1153049056546455632) (lf 188423)) (node (lf 11215908654132681343016) (lf 1135033563021803622) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832804051) (lf 8265105220901695832128) (lf 14832804051) (lf 14832804051)) (node (lf 2056439) (lf 120955675049996) (lf 2056439) (lf 2056439))) (node (node (lf 10537345171) (lf 126456924602470) (lf 10537345171) (lf 10537345171)) (node (lf 12953526425) (lf 1026926277821235264) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 1153019920293822476) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492573) (lf 140747824168986) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230797) (lf 1116979578335592478) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523358271) (lf 9371720694350722990108) (lf 8523358271) (lf 8523358271)) (node (lf 134705812644037) (lf 1062957276212330564) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889590849) (lf 108864805060676) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 128105521225897) (lf 1026927929907249210) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466157489704943750) (lf 900814494748737576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478821) (lf 9127460872) (lf 68726792478821) (lf 68726792478821)) (node (lf 3309867) (lf 9445804919216218685488) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 8781713156148537688168) (lf 110511187370119)) (node (lf 483379) (lf 109961632940060) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 9298194957620464107604) (lf 6510272597) (lf 6510272597)) (node (lf 8389566549) (lf 7231970430594467725324) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078618) (lf 1144037460319125600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 11812134960) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719037) (lf 882790194729222170) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 104464276209814) (lf 1026913083346157608) (lf 104464276209814) (lf 104464276209814)) (node (lf 17114325151) (lf 8264979100320919928860) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 129754385449040) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224555201) (lf 14898937936) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1342130966965370914) (lf 1135014321366990912) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1679555) (lf 1117002670025932840) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 8707709954294892953608) (lf 1957999) (lf 1957999)) (node (lf 3178813) (lf 990899676335702084) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 990900775847329862) (lf 1106053)) (node (lf 129754989961356) (lf 1117009268907638868) (lf 129754989961356) (lf 129754989961356)) (node (lf 1062970472097415308) (lf 9298023798844391161900) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8657952873) (lf 8781641045777941495816) (lf 8657952873) (lf 8657952873))) (node (node (lf 147337511141389) (lf 107212853870620) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515671) (lf 864783497096069160) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 882803942382665736) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 1044912086343876620) (lf 2089207) (lf 2089207))) (node (node (lf 32437673631771) (lf 878307490923020316) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714830349899919622172) (lf 7084261378811794538524) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8657838161) (lf 15570231400) (lf 8657838161) (lf 8657838161)) (node (lf 115457101795695841518534718) (lf 9445723842328297963546) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1297089473536032792) (lf 1135014320024813612) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 565315) (lf 9371954881531346681884) (lf 565315) (lf 565315)) (node (lf 128108608659625) (lf 1153052358504087662) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244301) (lf 7231970450385677025328) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3342685) (lf 9445804931310846591046) (lf 872488965)) (node (lf 130854635823270) (lf 1135030264486920288) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839167571) (lf 9298276001523035996206) (lf 5839167571) (lf 5839167571)) (node (lf 13577380159482921549904) (lf 693631313797922828) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 96766755176584) (lf 13422952515) (lf 96766755176584) (lf 96766755176584)) (node (lf 8120639541) (lf 864786795630952494) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 846775145632071692) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 8781713105571002810380) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241361947) (lf 878296495940796446) (lf 6241361947) (lf 6241361947)) (node (lf 103915996946589) (lf 9297915703657241051164) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876069) (lf 1112519961656279088) (lf 1876069) (lf 1876069)) (node (lf 70927023841401) (lf 129754184122416) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 8264925058224903012382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255283307) (lf 6936669400828223897608) (lf 8255283307) (lf 8255283307)) (node (lf 3211553) (lf 1044931877553176624) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 8707863122861712195676) (lf 11208302727)) (node (lf 106114751783081) (lf 1144050657881211000) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443482325) (lf 1135023667752697940) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 130851279847436) (lf 2056403) (lf 2056403))) (node (node (lf 12147990681) (lf 138548129792067) (lf 12147990681) (lf 12147990681)) (node (lf 16711622809) (lf 117661167124566) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 16577151002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 8117360110635189665818) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832607389) (lf 1144001176099864606) (lf 14832607389) (lf 14832607389)) (node (lf 4228243487) (lf 8264925057125391384604) (lf 4228243487) (lf 4228243487)) (node (lf 1062977070778040516) (lf 1153029268759904324) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 8658034785) (lf 127556503011396) (lf 8658034785) (lf 8658034785))) (node (node (lf 1044936280432255142) (lf 1144021520219095098) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128106595131529) (lf 8264925063722461151272) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389500973) (lf 129751499767816) (lf 8389500973) (lf 8389500973)) (node (lf 3424565) (lf 8781532987974186729532) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 1532083) (lf 1026906486611935260) (lf 1532083) (lf 1532083)) (node (lf 6510272537) (lf 9150593984532266614870) (lf 6510272537) (lf 6510272537)) (node (lf 7852433461) (lf 8781496932788888633356) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893319) (lf 1008889888743620632) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 1144052853481914492) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 13154803780) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527069) (lf 8781532969282489057306) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122058542669974) (lf 1135014319756378152) (lf 122058542669974) (lf 122058542669974)) (node (lf 70922862567473) (lf 9371783744745506291740) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870068535266394310) (lf 140749501890640) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124213952) (lf 17180917840) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 7315267629) (lf 117661167542358) (lf 7315267629) (lf 7315267629)) (node (lf 1695939) (lf 9298113868637915480104) (lf 1695939) (lf 1695939)) (node (lf 7449927727) (lf 8781532959386884407304) (lf 7449927727) (lf 7449927727)) (node (lf 3408193) (lf 1071964470836330564) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1071965570347958342) (lf 1597573)) (node (lf 7449485359) (lf 1008923977362178134) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 9150539918246993887276) (lf 7449747535) (lf 7449747535)) (node (lf 8657952817) (lf 8781650052977196253192) (lf 8657952817) (lf 8657952817))) (node (node (lf 6346382602072256233604) (lf 107213659177000) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466519) (lf 810742500590780460) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 999897532694511624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034793) (lf 8191345237617185357836) (lf 8658034793) (lf 8658034793))) (node (node (lf 10404369013426501156891) (lf 954870333855924252) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472891) (lf 8264852999531353325596) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490653) (lf 15838666860) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887647) (lf 8781695098869074690074) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3154452519) (lf 109964250431534) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 9150620974244193681436) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 6493884492663606050824) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162383) (lf 8117450194722365145136) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122437) (lf 3277151) (lf 1071977664975962192) (lf 1122437)) (node (lf 3288719405) (lf 1035953271707844708) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 954873084648259642) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 8707556834106585333772) (lf 958563) (lf 958563))) (node (node (lf 11812348040) (lf 117657408987222) (lf 11812348040) (lf 11812348040)) (node (lf 3825541145) (lf 1135002773273673774) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344076) (lf 135799081926668) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980598971) (lf 107762474844186) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093878285) (lf 878304192522305566) (lf 4093878285) (lf 4093878285)) (node (lf 7084401006900703232156) (lf 6862963500321660567580) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418583777378) (lf 1112518862949941308) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 8658083961) (lf 108864268189756) (lf 8658083961) (lf 8658083961))) (node (node (lf 10920940892388331929608) (lf 1116999922052169780) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12027736546106338197510) (lf 9150539910550412492830) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726115) (lf 8559982879317617229832) (lf 15906726115) (lf 15906726115)) (node (lf 3326241) (lf 8707854091473201627184) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122313) (lf 3457393) (lf 8781695135152958406748) (lf 1122313)) (node (lf 97318390276241) (lf 1008889889079164952) (lf 97318390276241) (lf 97318390276241)) (node (lf 6376054855) (lf 1117018065336205412) (lf 6376054855) (lf 6376054855)) (node (lf 1728691) (lf 7305703363693911605260) (lf 1728691) (lf 1728691))) (node (node (lf 14295670937) (lf 878287699444989976) (lf 14295670937) (lf 14295670937)) (node (lf 8254873627) (lf 138551888052348) (lf 8254873627) (lf 8254873627)) (node (lf 123710025097375) (lf 891811142845382682) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224768237) (lf 8781442897289941483546) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 253979) (lf 878297596123529256) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 9297942725255005323292) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 990900781685899334) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 13288210502) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1044936280432255112) (lf 1008911878976176192) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1044945627757707400) (lf 900822191330246696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 792708306576998408) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408183) (lf 8781641074365243818044) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950966136882) (lf 1144000076923781148) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120868889) (lf 9372063005305799114848) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 8560172032700990390284) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546503) (lf 1035935126880305176) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 7895918115857467949080) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 16577511494) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345131228) (lf 8560181047596826542106) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509813789) (lf 878300894926897196) (lf 6509813789) (lf 6509813789)) (node (lf 106115691421873) (lf 954873082634993692) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908841) (lf 1112516666074136668) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 130856648556636) (lf 3195139) (lf 3195139))) (node (node (lf 33538393350157) (lf 125357748936804) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794243) (lf 9150620980841263448104) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 8707754990291166740488) (lf 140203773452463) (lf 140203773452463)) (node (lf 3547567) (lf 8707854102468317904964) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230c4588755224644840c6818b1122451c44a42bb811a0aec8a6840522a6453c1c98363054a0b7c36683f5011a455c0989149098e115c05e86ab11a21cdc46d5157a2a60e44293808d02ae02f444a514fa2a60b7c16882cf229e3b6404680bd11a2224439b88db09b6455623c88bea29f453c7365153857602348a9914ca293023c04691491c62050476b51538ee21da439a914f011e023405e8e6d11b623440b38ed90d1e0d6c35986650a3e1c4c4428889110e21f443c87e922a6056c8748895115a0c14170c26f022e0b828a9c2f10db21b5c2eb88a106620c6c44a88ad026e454613782e0a29f0aec047808d02e213748a780bd117e22c41b0877102de234407a84791121453e15d808d1a72453605e88b0a297023c8a0c297052605ba69cc08f1a710aee04682bb05be1cf48a08a39017a236a8a0d1411cd944f61a4834f127a1f6c4ab42bb8e6a450489e808f011a02f47368a3902e2132c46d868f0d66452c1a78713112222140c382bb110e22543fa815b05e20df28a5c8db0d661a3c04781710996023407a816f068e0d9c45691470e2609bc17c8895111221f43f482e1229304cc09b8e62a28f023c07a816f068e05c426588db22761a3c3598713228b1fd48a1c8871109450689e8371011e02340ae834d22821cd405e911f220e056c17880d701b222a445d82b10cee09fc871837ca283149c89ed13d0a3e1d4c16f513da27a44fe76c8e6d811a39b276cc08f02ce057c76c513d811e023451c81710a3e02f416f873d11b544e6245816902393f3e15183929dc344b404a42df811a02f420383fd1dc2226416f9139114a08947e78a390c1144ee04780f501ae05bc454836706c222b483b88b0900721dc40151399dc244ae44c808f22553b86047815f1dc13e6604680ba9cdb02f444c42df811e449c16f88b11a730d841c9829702dd0b7e8938e6d112a023c0b884cb1a723b8420283fd2246236c274834f020205bc1b3836b115a229416f82dd044a07843878f991142221419b888711521fd483b5137872e44be01d912f012529562d28a54a26b0404899c43908d139b60478ee1011a04cc7365131872e0254897c3a9225b1e743f98808a2570dac11682a702dd44a640788670f45449e04680bca24b424405647fd8ffa1ffc4415123811e00b4015801900420ff4890817109ce0dbc0b78b0911860634448512191320614461511f9132060444847d790de1f5a3f3c8870fcd23860c288e0a23b06040c68948920728d40c68902a2370dac11651198976441e44a91071131445e295853ca22b023c19190cca22722c4468874311b544460d5857aa21f1514330510d8c6a18ac30f9050a1c31a54870510b86c20e4a84cc1a7045927a61b686068e831d044f449f181be13023adc1bd051e42643e047418e821d6a3edc36913e11e1e3c387da84ff09b413f51098d2e1ae4395510782fa22c271dc08f02e2023471d81671131437e25d808f011a437a882c88710d1440e87b81c28f8f21843e34a39811e13840b849f1811e09dc36282ee8eb727c43ad8a38a2031fe4436c86f10d943fe79a8f4703fe394a87ec6810e0543ee0c189408e831d043a189dea1d3023c13b90e8a1f31ae438050f78f8e218443841758faa21aa0b8c171054605d287ac79521e721dc3db50d586de4352878c6850e0543be3c387fca1db0d8c1c950eb9e2204cc75050e986ba0b9a86ac08f02024352873c6950cfe0b2c35450e58a5a15ea871c7f70fab21f43ea47dd8d8a1cba3c4c7890fba0a3a3e2c86f0f892136443884ca1c319e4354485f90c2217a86fc33502b5437632c82aca1b71ae433050d9865a03a286bc6b90dfe082438150d589ce05e2869c2770d2e1b1433050d184ea0a1a867cf3703fa3912119c6b90e5908c611882a104651c2624981288e0b1c243238704a19b09dc35f82eca1971a6c07c843908cd2c3634a867b1619432634087070caa1552863c27705cd431634a90c4a1631a0c383455d851e42643fa45578d2a42c21cac5570c9215721c8c39505260e42862c2d50cfa1ab2861c76906c61cba0eec2d303b9430606c90bf811a010c050438987120e0c156480590ce201285ec2a1071942ee209804302aa028285cc2d10d5d420e022908287970e741e550b78d2a295285ac08d008a103c0514a5585aa1aba4f4ca5514621d244f44b0f8c8e195c22d41df81f2044a0ecc1d9052a077a586c2d50d592c2607a80f309d610140194b07960e2c24586846f161d42ce16b86aea1630b5c3564b07960a2c2c2388b06960b11d423d8b04a15f19ec35347c990ea1f223c1c0950f2e1e0c40283aaa15b1e643e7c85710651e163c287cea157125433047cb90ee1f2a854c053214f088c05750a5815e422684487caa147126420450a1809a018a84fc5bb043e07a2012c6790d550076012801d213b0744042509b85a6075a405c8751015426644387dca12f1f2443a8792a12b014c057509387ce07a2848c793211f21d43cf508d90ea1eaa845c7ad211321dc3d040d5894619bc36c40cf819e035401950878d3206ac156508586d21b141755083881e0eca840c2cf022541fe34b85ff20fb06cc2be4bff8b0216345ff507b835615e283cc1ab0b3a0f042bd4c798b0214ac29f41cf81f2119a0e4c1cf03920ab2349c6910d2631e283bc2b105e60df283ac52b0ac5) (ReplayFast.packedGroup 6 0x14c1cc878d0f4220340308063015a02bc1de80f106ae067c15f405580aa1d6a8ecc1fd0129475e2af85aa8eb7015c15642bfa27e018415f875aa1bf07f404b47918736437a045c7f30f2102260448017011547563408700a3a71b4c25751d18216143c0cb51cf809a46da8e6c6810e0d472e0a380e2a393123c33051c7801e04823c1c03b0f0545c68b88423084a411a88cd1190bb547160ad8a64a387074c156519f827e467a3d8c7850f611f9614787ff0fc91eb643b87aca1e7050c09a8f04905f43cc41751c18b6216bc296857c9ce71a8c3bd4e339dca38cc09b8e729dcb04cc0a08ee4a37f1e343cac8770f2946f61cf8408a2a700dc8505085811e454a419c2772109201e4198857100d46ee361872ea35f0d848d78176a2e70dd48b942eb84ee0d9c17551b98f2a21dc3c691b78216018271cc13f026a050c71c51b592b6260c120897ca36719542e2857b0c1946c604d88b2a35f0a5c1c551ad8cc245ec1d08408a35700140f4485190de21428d4c4390cc142860dd90a090c7218c32151a1a34204828d3c043028e031c07551a581ea0dac0b751a385ba36ea8d0c00f03d9467e09a8e36a2c304d48b0519d87360f5c86f519b807614e43c151998a1e12b28cbc1610a06042c0c84067a2ba208a032c067000201928cac447226d464e84082cf23230a8c1c550bb811a42ea8c7c453089a45ea8c3c39b230d463622a84bea31703d484051898f321eec0cb5187808e0eda89ac69b226946160d3822e85d309dc17447ab8f5621d43da518385ba2c528bcc48d22f1460641487bf8fe61efa89dc8770f5a44ea8bfd17b081144ce34d9132a2fb431c365517b8b8a170c330517982aa13128bbc375032545d6162838aa2e708545515171a05a407c2149018a05b107c20e902ca1f312348ac90f909dd45be10e8a9ca2db1c7c304516b8d7e0ba28b4c3a10cc1459e167838a89f713ec257516588aa03928b1c20103fe3a328b0c2dd062d1e763f9879ca2bf04e404b47bb90ae1eea8aec877105d11a634d8468a2b3123438f9158a2b712348acc51f09dd455e0a184aea2ab023c0638708a2a7031c24c8128a29f00dc04a514d8d361a5c27951498d361a5c27451478ada181a89fc03700c5436686c80e48f5f215c3d7513b85ba047a891c041010d1bbe37186ef0cc1448602c83d30795447e116860ca23b0fcc1f6856d0c05446642a8834a22709ec13c8032a0b715b41e883ca8a03140488984ff0a16416a889c501208213dc82445018a02145c2869038a20f00a400d8415014d44161ce9087055a0f2c1e681a507fa10bc019843f08cd43ee0e98111010d437e023840b08aa0ec276cc1a120e9215642088549cdb103c05344f185a6044a276c4f107f213b269cc3fb080613aa52ac0fd08cd1f7634b83690fb91cbe34b872e850f09dc1908286940b1acc34787390bf21c424f6c08f05cf09dc1734957815a254e030879f8f3e21d43c5494f8096252604a879510ee1e3403049418f3a16e43f9881f903e0faa49cc397007610d41d489359006208a481c03b11ef0254476c43511b71e743f9882891530b2c07142e786ce0b9a443c36307191aae34a86aa910b1a5452a48538f2e018c3c7c8670f1d1abe34a86ae85bf08b40d9860285770aec89388d510a60b7c19a88870721214e429912705be22a44428887910e0b7c3b18329227d22a644382bb080a0fd48a3892c910f449c15d88d510a6449c16f876f110b34e444c4853a24e0b7c15d801900523b64442885302fe452446a88c30a3e12d41c8832f01d5221676c912705be0aec442832911aa0cd43b18390910b449c16f82bb21be2352429d12711291d5649c893503c224f2194c40507fa13bc47684e885bf0aec16f832911ee240a3a4d10511091d0643b885286531d54194914b05be1d0404680bd011e10140b883fd09d204040b78367068e132c46188b111b622b40c5818d0d1e1adc44a88910e26223c877913a8e831cd4012874085bf023405e82bb11aa1d24194808f02e213748a58755110e0b7c3b588d122aa2242443c7352226009634a80248e931d5446d8329011e03d40b78367115a1adc34782bb11aa0d1c152817109961d2416f87130a3e22148a48887112a1fd489d47498e6a277c88943298eaa0aec1948749115243ec4f648a985be0aec20283fd11523b642798941224e236a4a0c743224e1a6c88f88d113be2352454c95712a61d0c4a7869513be28123a4c32905be1d5420283fd09de3b644a489410e92255a194c755080a0ff419484ef227d0ca6046914d140a1cd415d808f011a02f489f8e6d220e235428f834d02b60ca43b580d901ae0bc445688d1117622a415e866920ee438e871827e940b023405e911e9207240c4f64755857602343aa8a39017a23543b090fa91ef235447b8a048eab023405e8754a1f7023405e91190a4d277e16b802491ef023405bc07b016d23b60478361020205ba470c8e113be447447b48e1a1f6238447650fb831a43ea3aad12311610aee15d808d017a230c3aa912122a62242890d14f01b2448289fc08f02e244fa8a9c08d017a023c0c18e6d06c205bc0808477117d453e04680bd05761b3420283f5112a451e2629148961300b4015801900420ff407c8b08a2430aec04680bd11861b3420283f5097e22ec25185191f651d5615d808d017a)) (q (ReplayFast.packedGroup 6 0x11842204561884a158297ad2a308114bce8d9812ea5e312240af811d0f560642977c0372373012c8dc52ed8912057c924811ca55f0e6495752eb82220152974c4f309d61c7c29351bfa37e473a95ac39d25694b9e0b3850325cb4b6c971c19125c31eec3d252df8f16423c96d51f1829647c296ec05d05594b6e215816701594b661d09278a5af014c213815f02664b56056909101254b4e11280b0a5a3104437b8457098d4b3e2de90a3811e428a966c4c7025a4b2e1b38848a5934a0c33052c787a6011c22a92c581ca03ac07a92c38592044a960c10b241d4afe01d8539257b4a9c04952bb83fa21ba95cc4c7248b14dc92251598862456295bc043014d4ad62de91e2a5671bc401252878cfe4a1a958c40d0a9a44f2957c447225d4ab6215816901614aae071868b01c94aa604a92a7a25a0eaa952c7a10f2a0252951c5c10b7e1982940c03b043a4a0484a52a181c6039494fc68b21a14a76140821b0abe181a94dc6cd09554a664078830a52f117c1de5295a39219842e08408a527153490352918a6e0eaa947c81510754a361cd840d08114a2e0dc8062a51316f48a35275885649d2943c2cb0d554a0e0648440a2a70874941909481db454c82d878a81cf0a048949094803703b400d80e6a50b453c8df913ea50700dc940c7a10f2a49fe0fa8094a4fb07c404a45dd881a15242a883af2392131c2ee8408a4f7126c33052798822178c8dec6f70dca47248de8660a4ef0d944245239808e48e293ac169015949ce8489094a4e31e5404c524f8082493a937c41124db1bc42f150778f361e4c3c2908f20ed49ae81692698f421e5404b52678f260262399c6b90e650da61b486c50e65443e2a5910ea4c349841d551f7885a47da932c3ed07f6179a931c43908cd48a62169228a4c314dc2f3525f8b7a179a92ed211105948fe243923ea4b71e7404952598752202c40052578d061c0a92ac40d0a9a179a929c71f2239494602180eaa49f0f4c02c8082a49b1c7c274524ba11e02b2924c7af0f4a02b2923c4430751491636685daa487084405352418ada0f1a91fc4f70959428e21990a2a47b0ec491dc6870aa948e622183b6a46f01640195235a1960f22919c21d00261e8405740138f9616e410e8013102948c6072868923d70b2486850a5843a42948f5522da45a07a2917c055010148b63e8881ea457103c02280a0a453012c85352278b1a018a912c03b088e0eb2911c793012d488601d921f888e0ea290ec489023d486e22886608fdb1fb4447521987d212ba90bc67b0b2614b42aa5215808201641e98084a423423424492110239484e3ef888aa42300443f045618ac20a02907c04b00c1483616c81eca417031c0945209806e024a903c40b008e11541db520580760ea2901c45f21f148062dc87e0a3ff0f443c851478862451a009c01303d147f602580aca3f7080c8a751f988620f228fbc04b23eb089405751f3809602ba8f8c0c701c947be04a8001015d47b610e80b0a3d716e410e81eaa3d313bc8d9c6c506d20ba28cdc223212945c60b4913922d7002405651598ada0f2a87dc1c7039a0ab287cc053077941de0579075801607a282dd08f205b087484a4ed988ba0ef2582c04b10fb087405742bf806e0afa43dc43321f121de07a811290eb193c8d9486f872e466a433c03f21f521963488ed890c7120458247178d2241d22b2c6910ac9158e348856287530e5c1d443ad872e0eb21d3c397074d0eae1cb83aa8d431a3435047138d1e1c4a38ac68f0e291c3e347870e8e231a3c38b43bf8d1e1c421ddc39907750a061cc83be84db09b414043bd87320ef2430c34920ed212613b916a908f45c420d902c8fff10c482d47f3886645623f6c7ff0fd9190e43786428fbf21bc3ef47d18fe61f423d9c7f30f651ea63f987a8902b21dc40a401590ee0052420c861109120e643e8862905721f443d481d90fa211a3f4c87d0fd11fc642087f08f03219c3c0481b90ce20aa407c867101d1f8643a87e08efb21d43be481990ea20e2321c8650c850fae40d83ea902f20641f54815902e0faa3f1c81d07d51f8640a83ea851f1f8c14747df8fc20a3a3bfc7df051d00563bf80148f031e0400a477d8efa00528f3c08f02e147961f88128a12b109c84a513d80820eca4efc69513bd39b60468e6c940b0d6450251118d32444252ac43f14a908ce34b8232a1cb1a6487250c38d2e430a384c08f0e1142ce34a90b2a15f1a5485750b98d2a42e2095c08f0255049e0478126825b023c096412f811e04ba1e7c39d079d0f1e1ce83c68e571a5c39542ef84ee0bba176c27705d91cce34b87328e5b1a5c3964129811e04a2220c39f0881029604680a4814f0234053409f811a027a356c6950d591aa634a86a88d4f1a5435343b187360ec2398c6970e6115ee34c857aa0fb1a6483e457d8d3215f22bbc6990aed41ee34c907a8af31a642bc43cd873a0f321e4c39d079114d61d08534876f0e6c1db43b587360ed21d9c39b0765066e13c819aa0f31a6c83c40a3811a028a050c08d0141073e34d81ce88cb1a6c232446d8d3611b2233c69b08cd11ae34d846aa1070d3489e4b0d8b422c32349c68d0d25215e1cd9082907f215c41f51e3886210228e4c4912391478622f83eb077a205c43b880ca3bf0fb41fc84c0a3bb151c2a78660a3b70e6c1f083b28eb7) (q (ReplayFast.packedGroup 6 0x50de2b983cea86b081479454339e6e07fc7a45429a8523952a18c6b327ca1b644158888a85f423ca16c421016102ce0298427016550ae49a83a6a853080c1008e46a84b080c89853318cd64cc2a0ac86d10b944e63f3887898c316442c48c60a26300ec898508b88060fe463bc6990d2e180a634c04b00c5319602d83ca98c716643564beba55a2c1e845913890c72c1c4318beb08ee11cc6344beb98ca11f463b486388fe218c23c8c628b9b17342c6859118bd17365f7858b17d512e625c8f5708163dec7b88513282a17347c19425081a3e2c2078e5307e60fc41f686290c263e3c7c6871f09de18240ae821b03fa108493480b0a84f18b479a541589723d5c20594151ef544960259124a84b12e47ab840b1ef65054a1284b91eae10347c5840f1ca63dc41f983ed284e3e3c3098f8d0e3e182410d85b903fa108483b8096a84f12e47ab840b0e6a149aa12c4b91eae102c29045cd89723d5c2058f7b090e3dc42078e53081a3e2c20e85cd095e4ed42eb80968b9b20b441b879d0126025c00385cd0fc112e625c8f70a84705742755421a2d60472a0fd0ad095912e621084b8a6a34d44411541d8c6a3cd225cc4b90262506c411879522ba4c9472984150826054c0a38f8b1ef63d1c764850b0da61224257541b8a3210d2a0cc4470955505609881411ca6103c7ab94151ee1505e4119388a82b108425c5085890e107440a487ba68e3e2a25cc4b91ef64e24411915d10f63b242448137233121ee25c8f7b27122084847908500024fd225ccf7108223e2c25c86291f1d12e67b8842108163d5c2098e53007610447c58f71282a1bd47a38205012a1e5430988231f1a10d425c84ff1f0512e62098e5308163d5c01d84111f161bd47a38205012a1e4c84786ed09720fcc1f6887b0e3e0574304821b016150562088f8b1ee2102c7ab84131ca600ec8ec94138f2e1e544028823075210d422184f50985504602982808993500c8a744c389860fc4264540f8f2a423c9fd8092a81b03fc07a8082a81700ec9d645ed807a17b2403c807096150260a38ec8a80f0ea440384aca80b105485f5403806e012c8f980ad227e01841ab80ef0476067c15f5085815a4b6c0ae90851f055006088828301c54ffe01d851903fa02543ca882327fb108421a47a78f361e9c04a93fb800202b29fcc5b903d94fde02683bca7eb142c2238435126a0ea2992c03b012517b620a93248bcb17941f985eca7e71ae426d90c28257126409546bd8066444c0d682ac8d771aec35e8408a7e30d641df53ef87aa01648ac53ed8736102c20450c5961a43141da4783872e1e0a9f5c6b90ec21bfa9f4c6b722a14f9e33784a90db14f9635983bea7c70c2c13f42eb824a0baa9f0c5bd0bd14f7e35c872e89f7121c27d53dd82d2122c9b480aca7b712342198408a7b3000404953d7a71e42529eac7e90f854e060a0938127114f4e2d986cd0bd14f4622092a2a5b316f496c8408a7971f1c3ec5329a652482a29fc1bd279614fa9e7c4030bcd4f3663c93cb903a1f0a9e4c40309814f1e350910106f94f1628f924ca787114495153c18086055405353bfa71e10d290dc45924354ea6022820b0a9a4ea29dec421086a4ecc41253bb89324ee60a3920aa72314640af9390a76f4ebc9dac8db27114ece3c792c0a7631a742d453af806e4eb60a08092a75714648e7d1cf270f4e1c21a53a9814e0edc25e85eca74f124c0964d398e3e149c69c524d88664932906c7cb0f2a16e40fe8815012a1214002920d02594e9634a85a8a7471e043cb53a18a9a497a9cdc79527364e7e4118434a73b17042df8453089a19829cdc04d0f261e5c405878f00c211dc1de5399a49620829cbc513272b057c9c9c42127234e3421a538f8f5220a29c6c821211e47f29c5c15f01594e262898434a70f022c41453858de212fa9c1c80f10494e0646d8092a6ff019c259537d91b602529bdc48910291f4e84787d2a6f30e74298852d00660f341e5842f14a94dde28f84c4a2ff0e748bf53758ae20ab29b9c42f07954dc6847935aa6df12640bb521f8072487a9b6c1f7084e42929b5c5bd0c114da63d4881ea463011491853678d124342999c44726654d9634f8c50a6c7111c8cc880707514d862968660a6bf125c24a931ea6bb14c40d6819aa6b7014c21380aca6b3203c40b53578372099a9aac16d05d14d4e0bb829701ea4a829a8d15d23314d3e2818167269b10ac029845f2697135c42193498f524b6a918c0c72462469a973c10b25cd4d1e2dc8814a68b14b40d7819aa5630f5c95853438e3e180a9a0c4d708ba0f228bfc43122fd4cfe11180b0a67b08740f3533b8b7207dc0f453398b7207a299bc12d259604a2999d3330751429e21690a6a66b104c0a780a0a667201c91f5331856e1a82997c22521294cb626284c10d061aec330532b86e209a2994c36702594c9e41586d6a64b02d4991c20b01454c8624e849b263f15242a88660a63b48fc96d931b8f5220da98cc46f07794c5e0af91fca62b4b8405852e780964b9a8ccc44723314c4e0d7853303354c461e98790a61f00fc22a920701ca03ac344811121a14c3624287e0a61705749055309820211aa8e1c1cb23854c1e9538098a60b113c951530388e60642980c43f08d14bfe0a592fd818e04b297dc409025a1b1c17452f98f1a1e5490452f78192) (ReplayFast.packedGroup 6 0x45e4c6808d1cb653dc12d89a081ab232406a811708920b2c47d89b90562263417a83490e6a02340c0894b29c628e2165c0d5022e26e44c695090e6a0b2c4a58b091f33023c04694f09613023c0fe887782be3b2a224ca2d022e26e406a898d0e6a06140c6894b11f60b2e15882f50692232404791e72296132c8d2887701ea268402f807902de08f44b7836f10c2067ca798a48822f03544c682f506921cd404782cb12de0ae4123837d0fea1fdc3f391431056045c51684491296479c26594db149243541b78a2102de11dc58488fa88930614516411785ea0d2439a8f991472252c08b892729b2291435a85d729ea1b5c22480e1142128e651c91e729c229227ccd3e929d64542165c0d5059626344648f9904b207844d054eb94921ad43b08a448597232403e89fc81ab2324a8494eb2a0e542c3fc87d710da545452286b50fee20ac39a95170472097c12a896f13420ae40cf951914821d9451680d5142219f4a8d857f05965476a8889b8aa371f140de55198cca16443505517811a084aa8ac735011a1d7c5209513067226e4998859112de097c1095513811a085aa86c19f0379541e17c82f305ee29144dc89270ec21d7c06b8a2d2a0e2902a85c3490e6a0234a878212a9d70d2439a88c9011a2924a758889111e1f54877950b124e0bdca8780bcaa170d24a84873511920234a868a2d2a16291417c950f042a0cdc4dc82b12a2319c413f550f8472097c1be82b912dd542e19e84bb2a1554361b89509011a13d43bb833d042d53ae35b834929d60efc4d085ef04aa08c2a84c08f080e0fd42f186f3219a2734378950913c6542e047808d02b6249c17b8e32aa13101c1fa85e71192023413080bcaa0f120447d55058ffa1b5aa81c66b04fd540616294ff8d0a4342a7ec76d05a20092a7dc8fb08fe284243bd14b10ed53e625d8526a9ef07844c654f58bae1d4c36d54f38ff21fd43eb87c5228609fc0e194db0cd615fc39a86af148153c60af8e2ea34b023c8d254ef89761c12a76d14327c953ae2fc87470d6e4fc2a64c08f299153a63598712a9cf0d9430451258842449490454e5811e0c9c86651c7a2860efa3e4c3f5003216642c983b283d71f2484681eb03ce0fa48e354e3911e02f4877823906f9538626594daa9bf1b64a6ec82b10d5459600c802922c9536e35b8712a9b3023c046833b0976056a97cc03700964be403154d78a6e4af2a6ac67f05952836506811c8d5b0d841c742cb85961ab2a69c2cb0cfe4342a68c4270fc5533e19c84c6946b1cbc3014a0d87ca02b2496c92d146a12a450654cd8de617a2a65d1430f8153261b290c6a98f1bf42f4526b83ea49aa496c92d094a129c50c492d923a128c49654c5873a0e7ca2b48c3918e230c01954c38ebe0092443c2d10ece221aa60c69f15d552fe33e8556a97b014ca5dd1290ac1210e3d48842a97343e441054b78282025aa5ac14f014d52ce410908f16091bee37d8660a963188480954af898a130420486fb0dd2113c8b454ad828e42faa55c147014d302e2158c0aa953108443e54a78cc245ec1d093daa94b0dd40a191d0a92b0ddca4a54a380b20212a50c821211e4cbaa4fc0530ac1019e03384aea93b04c404b4163880200ca027c04f02c602b276cced909e5526e40987a9265d526602c83caa92f12240af811ea3eb1e2c84791f4a92b1b4418b549383ea3a02a48c78503d9523e209814f28a502ae0af81930f6e1ed43d6908f016202ac1f28009023952360a19176a917031408780e8a15b42b404b53cf87e24f3aa44c04107691f9613783530fc9521e017812ca1f3109c87c53bd8a324ef294ec5bd08224f6c8dd84088fc7014c847880b253a02ba3d7c5b903f60b741f587e30f5e1e14090800f27f14d2690180532692204aa42c489026e0472a41c14309fa121c8e95481827e0262a3fc039075151f628b8434a8f70f5c89e5341890e206484784fd25b6059c0249340a1f3202c847805321f202b422e9422a8f311f4a225477809a0a02a3ac203012951ce0a0925b895e496c41b5471906251be40283a6a8db1bcc2f25385891a147c9c2541fa83e025a96ec2450325016e02d92dca8d7103c1d85469a2e21e4aa33c0b507b5519609c9170a8c701141db5461813608529bec43503e24df2a2fc7bb28bb209c21a53b3883a10d28f1c39d23c51ee69d987b8a8b704cc992524188624902a2cc2cf071d515e07c8468a8ab0a8c1498112a30346040ca5453807a02829c3c04b08424e1c0305451904a10d24a4c04b006e2522a27d33102ea09b2a26c40b076d512e1308390a893106ca0d53738816318602083b69877109c87c4c0d89ea4ff2605c16923f9218e0ab801a8dff12d434186fe8623104c0ac80a681bb11a49b9846681a703740698032861b119c4314301861a0c441808c3a967b302c5f78b3d05e62d025f7cc0b05ee0bf46064bed98c22fbc2c38beca88f1074a1dc4ff0869303e2b6822d0c0d302e59f8c0b0612303a72dce5b285350eca144e5ba88e07f40fd8e5aa88f50cc7344e738dda39ca07bc8330c1103ce07b80f30065511601c8060a88700ec04a5441884202baa1fc42112a7012c4a980aea4a309d413d9250a87b1bd4261543b840650ca8b8d08d211e10ac8b852718a8a47225f5d2ad17d61e840019270a57b00ec95e40fd81fa00caa1cc5670c0d)))) (q (q (ReplayFast.packedGroup 6 0x4dc97852c7a58e1e42852c1f72149004e0fb80128c034424300488f849a223a8f7c42123dd2fbe213934886030c045f754eb88364e22918d2311a114db6029936ca9b700e48db4175856e05d2a4bc137292d24b6098892ca98f1d2ca8c5203884e480aa40c0372901457e102915ea86b080ca1a5401807e50029d4c4152751524620a94eaa9170d84a2c47d78b021f5aa35c03f291550462139410a86f0d54a6d53e9886250da631c67d18c521961aa93e88b0b161443253c188264f02a31c32f2a01491e3b589de9ad30114a354d09881e518a52ac69b14a91f361fd85e8802b35a468494910b7a348c20185b3002a1bf4208803b04de09c411281ef0f9a1e14402879b264a04c492384c6a92300549d1c6fd082208242f4527d8b7607b284bc6fd0bc935a684b8cea99f7219c3554af795ea2b543a78af699e71044a634cd38926478a054c935075500566848015082233cc054803b04de09c467d8cd3011e124c0fc92b5012a348c3cd85bb29213426a848d088f030f542be92870b51005601d839704e609c4029877d0f2649f4679803b072e09cc13880530f021f343be8801002a10446b485b304de09c40fc81ec9ad300ec9304015802a54246b4533d81ea05da054c133072e09cc137827127464c943cd87930f0a423408d812101520fa40f7509780764cf484b927eaa3b208ca8bc51927f9545637e94f0802b09c401d839704e6014c00a880d0efa2084400842707524c649fe5513890e135aa87c79310321362a85c5f909b1542601d94f71a014e8e139827100764e8c99249e993d2180aa83c52d0b2e41eaa7dc03b29ef10849fa533d83ea4cf2a7ac513095939b60228e6ca2ab052c8aa54f387a644f299ec26f04e24cf2a22c04d288951de20d9476a9e3124c0a884c6a9d7083405154bb82ce47b2854c053084e52ec85454e385ae1aaaa70c8db296d427602083d72139536601d927ea8bb00ec9fa5417885e10229f5c421282d4f1e21a938da68e208a9abc447247d4d2e0688032a5cb107427c8434a5bf00e49de52cd80964b6a94bc487095d479e0a09194a3b7080c43751a5881245a61cf9168a297012c96f91b6a24f104c0aa80c709264b349dc51158c5a3d02874d08f262d424e33e86a6a107086c9ab4e5b8732121c21187e09c6713843974b09808e476a524c40d230d2916847887c948301344934a3d809a1e4c4058926947312b420e87cf28b928b6210813b276a4822510c04107a60ec2508c421271a4e224fec167085613f4243934a93db031c09749e388424e224e6c42b015926e610e909310f9268621c8464931b059c972460b864e49da302c60b07f618120bad50302ea4cc24b7c415014d252e0638126924f108c94b47318ab210342aa46018e621f741b183428bfb17f4300840891f71ad436c48c98cda1ad42e986d68ff7023c04687db9c7238ca3ebc1a30bee1c5a37fc6670b1e0cfe16086a085bf101c1fe82cb85be08c20bcc10102f1035619f82cb131a035420383f50bce1fea19fc2cb080e0fd42f3833f148203543ac874b0eae1cfc4f18a45145a29249f986b914421bfc2388a10867f0b2c4c680d5080e0fd494385e70fae2914a7e867913c61fec3a3875d149228b43ed86b927d61c0425d833e8ff702347c981fd1cb11f5e1fa84070596179c3eb898d01aa23241fe85d70ff623ec4b7826304b2166c4f189a1147a181c3a985f720e523ee3fd857f059626342eb80d5250e26e4338831307ea101c2f387d704722324159827f1f261f643a987c713c606f412d819f13411fee165898d0bae0fd420385e701aa42e44f187531f250b2e16587d7a24e2322165c0d5119209844f182cb148a53944e687d705e60bdc4dc8927250e035c07094fb14811f5e464826113c609544d0825f12de0ae411c88fb0fae29042c887590ff6171ca8947d791f60b2c52288c904c2278c12f896f057209544d0823901aa023433c86a70afe085c2e387fb0e8e1f5c52447fb86960df43fd822510be18e247dc2cb148a232413089e304aa26841a5825f12de08e406a801900520ce419e89b9111e29044ef80e2911f0ae42c8866b0eb24f1a3ebc0d5080e0ff433c80250d4e0a4c11986070b3227f2165c8c904c2278c12a89a10696097c4b782b9047203543a982cb06fa1fe43eb886d2a322904943951c8597101c1fa86cd0bc60bc4a8940d59192023439a950901aa27343ed8a4905965394522951704c209544f189a1069e281444790ef2a1e0bc410b44498c2a1b5a165c0d5139a0b2c87489e3131a53244d0823d011e4334522830f13da420c3ed8a490e6a11244dc82b106fa1fd48a18a04889303544e6808f05960bb432390c705264342165c98d01aa27343ed8a490e6a2324178912704720e1c4f1834f05964454522844912de0ae41be87f522864f942f788fb06ca08dc2fa81b3147923ee16588c9224e0e1c4c68265089303544e69115148a1f6c52495091192101c1fe82590c1226842eb85f91f210b2e06a89cd0fb629244649127070e278c1a7823905e21cd44dc82b106fa1fe43fa87d722860b2c12c89a10bf24fc431e827e859708e44f187db14920d3c39a89b905620df43fc87d7011e09fc3388a450d7e0bbc1b28264822f0d9411640d581aa278ca8488c9011a045c1308212822f03544f195091192023408b83870179) (ReplayFast.packedGroup 6 0x3d0409f80990f26423caf3935b255e57e47b64227ac3a21bc0fe93ff2496074401d80950f061e4c29b880b2c8e16ac2d8855f29a60a3c1138f74851f50447af4227ac3a07f4898844328d600ec04a87990f761e4c84787830a7600fc9ff81d10afe21bc02f823900b215c404388671e82340c6828d01020e04fc21682ad088e013c1a38f6d2bf2063c0588373044e0a3c3bf87c70faa06fc1368bdaabf305740af91551d85492e01d83d51eea3d047af95f917de10b496b8053012a3db47b78ec30f261264063814b249604a2b28c42708661f8ab27d4d30b5158ee114963aac9b109c21a564b885e4dd2b24c1492415591e34c86950b5d21be0fe886f0afe07f4b0e803b072e02543c9908f27fe16e4b008f752bce4b5c213935b1d861f840ae8149090a482ab00c03b2c01591601d963290df00ec437809522623dc43ca84430c5210844118f8f12064e2427a943d1ef5590e1c3826aa45f043c9175641a2aa05749ad563f804a57dab1ec805104a545ab1dc22b055958e6210915502ba4d6c28c93be91b7236ca0555c382ba570ab1bcb870ba62e0a965d15525fe4b2caad55d184ea5742b1ac5370756202404594daac670254b18c7952a3958be04a879510461e4c8478421129e47f4b16c18327f958ae87a8092ac530e1c943562785ba4fe4007811aac4b1dac9435623870e0992b0ed3ff2c395886898847d120505ee2108823104220943ca908f0f1e48248fe817b241d587e28c8902ac3b07f46e7904d8076042c4a746238c521844311904cac3729047b756198a723e3a32bc56d2482319430189e908ce195c39756178ab616b21f5c3eb0f9e12c2b0ac0590799255e0258956ac271a5c3025611890e12aaa01d08f0f1e500ab07c78d0f42500ab06d1551e19582e2b78604ac1357e481f431782720c5ab03c0950842014c3c989032262202c98c431781321e6c3f895ef05ba086c9958316ac0b3d043148f4ca55314dc95456038d2a1a5c3bc55f183fa453a15fc42d00961e4c3cb908f0f1e02b405782bf00c14566218856d22b23194af881c8ac0310b4affc22520ef41dc04a55cd812a1e6c3c98785211e5732afec7a3101e480aae6d5cd015d528e1ea94a2abf754a470255f98076111c896c145225957de1ab86810b6157d62238f6cabe7111c81f524b82ba492a8acc4310ada45642d78c6500ba1a9415695f184561c8430243578b6216bc296855a857f03bc1ab8227057d57be16e813903d6499aaafc13302c2557aaf6c03b097e13142218131225957ae24981510989556e0a5955aabd314dc95355e79ee24fbc7af530388de4c0aaf2c13303214a5e27e9296aaaf1bd4aab55e385ba07aaaf0c41d09fe240aa1ec1572879577e1ae831f109157761218a9cabb7084c55655d98a723dc2aebc6810ab557563a483beaba7147481455d1858a0ab2141c2830035573e2238807243d57360059338ab97185481f55c98bfe16a2ae3c44328fd571623484f2ab87117427955c18c4a3ef2adfc69b0d2e13b2adec6d3027a12baaddc48b268d4e36245938cab7309ec13a80e2ab6f069c0eb55b586be0e32ad9cf0b2aeb05748aa47ab826a54bc3d59574ab63041c00d55af8d0e116aad6c5b5084a1f82ad5d2ff0a4149f6002927cab53086c30254a78dc21bb4a5346c78d8e0bb2ad3c161091613628e7c5190072106c8e755a58aea0f3aad1c1352a5f0b74a9741df94aa03ac07282c903bd568616e813516d14dde2469376ab3f15b41e7559d867203aaacdc7250d9556662098155098d4bf60a392fcab2f188472b48399072213c2c2484598f21c5c4268844ab2b185474d55938c4e3a5aac8c003211a5212ac7c45b01d156361b083310715562e3e59338ab1309ec13a80e88f5f122c3d7558780065212ac2c1590421560e7e495818c323f32abfc153013d031601f810f018a0392abec1110506218aabdd5651cd155e600083bcaaef01ec9554bd7829204b211ec247047a2f5aabac161299d55ce31295719cce4fbcab4556f8c4a184c7e5556d89121ebaab5c6210c6641ba9bac3d510ce4dd41e555698c2639aaab3c6251ccd55963108eb6aac70d9411755618c663ac2a67c13522ed1c262448708a24f469c0a3841309264f04a6791268e1304dc25640cb81ea032c38454b5882652d2aafc37b0a12064a72dce5b2abb20b4a41555b8926131a26bc1610916135a3d7c1350f5d5566063814701c927b624c89ecaaaf0544261555586c20e2aaa9c14309fa520c417917699a7104c6695551898640ec0a184fd0da62e52aa7c13f03254bfe24992feaa9b1454772c379032538e60488e391dc9552e4f6815aaa93122409d84aeaa8f0e741ee88b8aa8b0fc420185e8a25b026489683a8aa8707e47a54e01883e106c7005541883610746fe553f8412425aa91c4110dfa548c9d1553d8d320f3aa9dc3d901094a562089294aa73050491f55378822178c20184be8f9b0fb43e640a98152511aa9ac48b0fc115860268560aa67107c20d9026aa6312242438f06aa5f122c0b0811eaa5b09d413b8344aa5709ec13b812caa53111c8985527888613d449c530b82924c2aa92c49d24f5548e20184c4aa43191c32a8558aa3f149426255198d36040415653a58d324e92a84c2c50d5954061c48264a7bb1a042ac53798ca24de29a4c42b27b94bb609b92eca5e3)) (q (ReplayFast.packedGroup 6 0x504410d855f04ca53f42d44fd9807602543ca8823279e4ff4a7b95d291c34fbc89888e1237257ca470c03b012a1e5441194fb1fb11e0601d8d05225a405a067c01500764aa47ee904d03a2104400a80cf0f0256cca9f803b012a1e4c84788e10b7a178c366901f084e014c9e787e31e8210cc18b92db1e0d407e01d96451e820c5c77d48e1807602543c9908f203e4f3c99792d71e191e0600a8fdd209a033cad9953f0822074401f82270076025489887930886202c3c0826104aa2384088807b0b5616c42af92b32822178c2de901e91c344c401d80950f2e20141d586730f26202c8478443274a549c2f788e121064254a0881a31089420e01d80950f26423404896451e823bec80c919f2a5d238620885bd0bc61b9437b9589091a10cc30392d90c12159c014802d2106198425d844121aa2382a93c03b012a1e4c847901f279e4cbc7ba501fa372591480f4781aa7e10440e885e524ca179c92f8407080216fc3c085ab0b6241f4a7e82648f031bc437b93a5007e01ecac49295019203a4a7f82950f01033e20881d1007e0e741ea80590b5616c404388670ad215c4898819b08864acca9b85e32a4e101c0675527ab62491ca9355e9852608da826c0152bd2591482695faabd33f7400a803b255257a404895b32c8a3d048cf95f90f361e4c3c2908f211a41346dd83e785ba057c1f39601a2d6046aafcc03b229e026409c8dbaa593104496884c70dca4b221f3c3e507ce4682af4c03b012a57a4a9f55f5807e0314075827b0559576620f961e89f71b4427d55b388224bfc8aa83672a7e0ba442485c10bc54e6e20d939aab63006ca6992872afb0824a3655278bc6535e20184c6a10756240728029019249e494a840325a13f7600a8fdd2106089cb22904aa3af14dc8eb53cf8076581a84bc35d04d1420e84b82270076591404a8793211e420c80e93ef20a246e62dd9600a12f44c411384472c8a40f2841d2d72b664d6a7eec0151fba3f8e1138dd69fbb00ec8a7894f22621e54411822708fa4ff47b94fd9aa2e3db271cd1b9012537be36884b2802b07e400a4d3f8afa16a249ac13129ad05fe37e953f274655142df92d10ab100560f882270076005449a817f1e823f8421094fb1fb6104469f813102964af40498ee70a6e1e4c0af925f211e4b4c7f14d3f844e3f84a7d8fdb0822108401d8d3f1dce04cc95e80930a6e504c92f86f12bf23f8a69fd4fb1fb610848aa92ff06ce146449c84431092556a0bfc17f2105341e223903a82ff05fc7b84c0d82be52120bfc03b1a7e05fca7d8f7a82ff00ec0bf953e926b089c01d89351e82341c69f81f100763034a93803b1c7258f406383ab0a6e4f3c99b85e4981b07c401d8397082237bc75e8133225e4af404984430a6e1e549e78823181a13026f7c41103e2124c8aa92ff06ce3f6429b83ab100a20949fe84f50a3a37bc2624fd990921792683d4fb00763f746838d3f8262549a683c03b1a0e3ba468fc1332a4d341e69e8d3f084200fc8aa92ff02ba0d9c28c8939086a110c41080c523e2423c0bb811126b60154b258fd8926b074401f81f100760e5c68f8935026205240ab912f257a024c22185370f261e542f2908f1016208c37983350676099410d90951a0e55f40748023010e0f546824d078842278c9fe80b10a3a057c78b4935872e24d468390972bea44baabec9df0b6216a41ea855f2822341284bc1411ed9341e0f890970dfa10449d185450a9654b4aa287cd080e1004263844f1a0e4a5249ac03b126a549eb188092926b00ec0f88935007e04cc0a08ec52c7a031c1d583a90a6e110c9e785e5025a548e19180ea9a3f089c01d83971a3e04c40ab912f01261e544119517088e40f268fc2271ee6089c01d8d1f2a46024c3ca882313c63df2a91c22702823df268fc42103a2089c01d83a3072e347c96b8133225e024c22194132afa1bd47b383d52c7d347e2109517007e089c01d88231042200c84783a90886031476580c722aa4bfc075815d05c60c8c056935b02ee130c26f84dd1ece012468dc3d5079124d684b817faa4614dc27a83ab126a4ff200ac0151e82024405c81f10076108468d817f257a024c29b87930f2e1e542f2908f0f1e208c68f89e327fa37ac28e8def8de23d320bfcdc902f7108401d817b02fe10d268dcf41044e346c6f74015812202e411380151ee6373c0f8803b072e012ca9392bd012644bc97c85370f2e110c0dc85e50f1e09ac9078335065e56c2a93c1411eda07c401d9635212d3436404808b236d00560f8803b0842587400a8d0d257a024c29b8795212e179441186f313c64ff428e8e189a1b07c409881411ba21bf420895232a8a549c263401583e20054210803b02f64edcaec93fd075605fc29b8093212e1e54686561d844e375c68dc421044e00ec0bd93fd1a3605fe0bf818912ad583e36f8660abf318747a655d990022024847808b1a3d420e1138f8a8bd71bf420885ea9a3f31a484191f29a373dcc21080930f2a347c68d960f1bad56a6410947c9a1b3744686960ea8d705749b853ff82ce4d6a437d08f2c81089e0fe822710de00ec9ff8f41027e02643cb88052bb20eaa975c03f010a4bac044524b8abe56a2682c447202d3406156963b04d22f6e1b186088eff1b843bb453b88de30ea147c21704cd089eb0e886f03fa4ffc113857f0076) (q (ReplayFast.packedGroup 6 0x55c48486530172322444d8a8723fa04649a387a08ca7057c210829d05360a4432982752bea115428c8cb9072e4ff449e882302324d1a484c15705360a7c08a816f02be2424530890b017201ac58c475595f6327c3aa8cb0927f32dc16e893d84ee24f45438bbb127e01aa3aacd0b02660a6c14f811502de32543aa81f1176758c404b475582be10840998277224a1e4c847908d016202b410d80090eaa046c0f08937150201ac5d95125812e07e467a8d1f82ae54b264ac13302be4494685829b053e04540b782770172298454382dd02ae3252685c4211a16347a9c3d08f211a3f72685c00100064bb46854c9f95f6327a661c15d04ee09ec6568167025e1264661536f85360a7c13b827b024e4dbca954d7b844a16ec0fc90769a2307e48dc4c9f84ee327c97f8cd4993f327c9c394971a223274672808f2ce6357ca8b8bef104251ac6bd4d118842278c0a0882310421e54847809300024b6c056815d04ee33544f68d10a92f108413b8c89195a330465c808f13c658f44108049211e525a9c3c27708424e1c6448cad1982023c4f19673104232ec8478053292f4b6c0568cc302ba27b29c3d4fb1a15327e64f8cc11a9300dc9de4c9f884209dc50893b7195a05740b389ed19852bee676820b0bda2bec6a48c9ea2274b6c0ae8d7a9a93351c9e08d0a9a8f144c01c89e3270e010c41181071006571cac44c9f88424f0464e89e31046208402187ad211e25bc7ee81471919325e16e949695f717b41058afb192e327c50893c11a8d327e13b827b02ba057c0b38cdd2cfa352257dc421008a02341cd91130092082c73685ed04ee09ec57d968b191a053c64e89e31042423c96d80ad2cfe327ab45c045011a0e6c889804902be02b4847882113c6055464e4afb8bda082c7368afb262e5a2a6bdc27704f63394b3e8d7aad17082c7369689828e335257dc29f05360a4413b908f1042278c0aa814702a605bc6728d3b0226057c16e810b15f5430601c94f6811302d41eb81d11ad24304044568788865622b42c43527062902b41c04700654eae20d93aaaa5b1bf4a96520988224ad2476c8ed241148de13c827b073a48dab3bc14f2ced5a06847882127f949460aa9250ace70e7402c9672acff0574b3ec499025d4dc60a8967680e7106c21a9371104101ae0358073222529b613b827514d629a41798a6cacf7010c08980e2acf308344b75677892654aab3ac09b017959ce01f9112ace3039416480eaacdf152c94a477f88c611842b485710efd59b63da8190a427031c1728bd69ce7050c9094385870a1aaa3bfc3890a3e39cc330871b0efd59ae3448660a9c353849c456698c32384ab33c6131b5d599630c8daca4e3152c9385663819203aab30c40d0736055c37e879108aa481c2ee965f87f2131a95cc15708aa481c20592b8a37f00dc8df91d8acbb010c682557d8a6e55f2b2dc2072169596630986191c45595e36684b2a75700dc9d555378de254da031c04d10462084412880310161e3c1d5947700c614dc2af81b90b5159562089526aca714dca9b539f89ea4e7a9cdd39b01294c8e20a9322ac97031c5eb53598732121c9ac8a40ac8b003c0f75643858206f2909c6d309653f8678e82dd1fc10dce1b99212ac83051c915563f8f2a208ca23563d87360104889502f8c26186481756358c263f92b19c52115b1587629b8c60ac2f07f4724560981f211aaabfc1f91e793416103957e907b117c0b084d7091604d441d883d0f5a203c682811cac0f523c76555fb83f6589a3d8c7b1023532be6578cad055957e61d083ef080217a49ee85e6abe704d473a55eb8bd217942df8558a34b1b9437b85df234957a60fc8f469a0f00ec4018d0682ff08240ab817ea7ab1234208851f27a9574e104964291b7236ca7555b18c3254be3178f94aa4f1bf4af553d58de257b237dc4dd08cd1ba637486fa84d704bc094831d064a09aa97cc6950d3219143289616a5b307f47b350dda7aa070a327c64f21b93f660fe8fd8a567113c06480e4a44f0504685519f8f421e8c401878f2107489c1d5411f8236047c00783e903d905ee0bd8227210545ae1bc851b03253ba6099813f1dd144be2c68b2ca25b4dbc09650d5866e03a2841c03b2c663dca826c62f1e993f760af916b290905ee7ee822700760e5c0bd8093225e1e5422188231ee653ec9fe8f7d09ea1474a1e8f9282f7089c00a817b026205040998f7d1d963dcc68e915525fe0d9c69080c7280201540ae82e5011e00fc210851912724ff42218821018a03ac8478177055a0a14191935b22d253c42618f6700660fb426e81af079d05ee6eb8f7302f64af42c692f89fbb089c7ecc1f91e91341e1d585370bc93416004892691c31af40d882ac8fc707e46e44781852a57a21f3c4110bca551449a84c4819f07e47a04015807600547ee80cf255244c41f396451a0d0f9ea9f95b3007602543cd87930f0a423c84696451e823c2409f83e684d347ac07240cfa09a3f7400a803b019e4aa401d88e11fb23414b228f41027e02643c981d10f02202ca08855f0b52423c2139095043609a4a7e932f2c1216f43f183ed0bc534167ec88e103a200fc01d8091012a44c43c984431016591468294110abe16ac2d4807b2b62056c063901fa9a603a27ecc8e103a20824abe85e5007602548988793211e202c7ec8d05212a) (ReplayFast.packedGroup 6 0x35a4892d18f19d143fe7b88d9721fe44947298f7123de18d47c751ef8b7a10cc82d84b90e3e1bcc30486030bd2178c0d981f121ca52dc1ce87932146423c8468fdd1d9143fe8928e531ee208e482d90ff29c1468682d84b9216a028c7ab803527e944967b88513094208e48b691251e8e0dd48d08acb0e3e16f421986030c1206cc8ecc35f04594686293916f87222b32892c4b9224a44d47c7516d9b2e3dc289ac20d0de64f82892c7352227149c56c505b88423dc26cbc62d1f15361ea79923b144136160ab84c49afb00e41d5412182761224aa4882d106e42343ce8cdd012e000400181211ee2423c21081e1015d358e8d284c49ac300dc04c4d5f88224e126a3c1af0a6615ea6a1c15f26b5350604b879b0f3221543e785dba432176a69ec6d3040a025c3cd879910aa1f3c2578e7307d2110cb0e85da9a77055c063952325fd349601f80e5018a4c049644d1d85a219ec3b886aa9a1751641c8835f28aa01ec1334b6984fe4f2c0e04b65856a09b241cc6910a5620e25b1cf2b03fe3cf259ec7cd0c11197e32f864d08b50c0659e830116d22d8c17a8b6496d30c1c17d8b6895d314045748aeb08e22b82569c73715a516fe2df85349a0b562c3d04cfda63e53ca67ac48d249a44d43f94ce98736102c9ed4ce7848e0df266fc4110de24f8266ec13b0125336e025815f25da000c4ab4cd588364eda4e6c04b13992a5e33e86aa8fa32a5c1228a928f671ecc3e891a0999301ac6a14cc786c60d743654cc58f2a10840fe91d9012e001c098920c823b1eb408e427b8c9a197c13a827b08b603aa65dc005213d32de10d8cb1884247ca64fc57f00293276219916c991316f49ed4c2da71e21f25f5c1f523712df62de841127b524d623e84348cbb103432e411982321f4a32ec54d07a20eca08cc6f3041d01ae08c821d00d50d0641188210f2a423c8f7406b868201ac08c865d03ee07d4663465d823208e403580bd053a0a6c116834104262a721a0ccb1191230b408c823905360a4431a86210c6619741c98d971b2216f48a38d6508360d046c293b5193d0d0613b82750942104437e83411269197608c8633196230b45be829b053e1bcc65b841126e232ec2de85e302de1fcc32e854d19ce361c10e813317d5197608c8c89185a32dc9b88cbb0b7a12843198635196219748a38c9d19ba3504661c13324d532ee08c86211a4932de08c86211a4a04643198c890b7a32dc20c841d0836182438f8d87228e358265bcc9f0f2a208c9c48cb6997301d40368032996f32dc2de81190c6632c46448d7d228e49ac6af4cb7a44e32c264fccb116fa327a658cc89185a01ac08c86350c4218cc6678cc9198a1bcc2de91470fa632ec65c8c9d198232b6a75905b1041327e9138096926b36446c28d570dfa1f4a1a0c5e3126a0d0264ecc2d0de616f45be806b0822178c29b8cfd083632c4646c03b257a025409894128cbb19743268d911afa1bcc20885590bc5322608c829d04720a6c11640638072018a3e9c40d0a9a178a127c7d3049d30b603581190472083c08c806b16fa08e414e829b017a08b48b74b7d80d62df465843e587ca501a5bec1f50231226e24684c680d7226c01e8c89082a2df408c8239053a0a6c44d822d05220e2c10e808d19ea0dd44ce8c2d00d62ada644c1191136194c536862d1ac52df61068ac182a6029a536cc952059226e536889b02322b040219490958318b468e4a6d99ea04641ba8119113608e414d8291071609dc13a8ac1158a0bf416e968914d92d9e1ba898295f709144534a839622026c5414a8782a639b244dc119047202fa3aac45524a1046667687550231194e046889a8233108408c8653150b057c09995170cb3208ca0788208ca7194c08c963119aa025c098936e8ca704640fe8d1c84f300dcb174119823209e40468a850ca600f491b865900a633f232cc08d007a48dc847842104ee09ec05692db02ba196466f967d1ac11966210908f015a057496d839919aa09dc13d812f090a12643f085b91b15194e542908f0ca604642108659193a012c88991fc8cb3046413c86530cb2051c08c82790ca619646748c8d1a8e3374022851305220a7c4f1882322ba054c66d81132d0e39ca32cd36f19ca323432c8d4719b919666728ce90cb2193413b8275245639b410382610e0e336c369814316ea2d9c1798b7c950b2084329827902322a140a3936e950b278c67246538ca609e608c8277195a330c97f808f0842330428993bf1982108405691fd00920004644963d29ee32e208cc421023209e4660893fa70e20844f1427985360a7c08a816f04f1226e01e923684f32bec046815f08421964326827904ee09d413d8c9f016a00f444e889b150e2a140198049015a1e846508d050e0e24fc69d4ca1a2ba10842898137091220542e584ae993f057c2108043193e3274289813709124e1c3da882d032212b40839686993f057c21091fd192b423c5ddc8212a2d2c66210815f23fa1e848ae804b0a2604dc24492ed095e00442e5881495f7057c6c08afb016a4e5c6504afb80861964326827704ea2a1c5428d051a7a1c1c49fc2ff151d04663298118927b081c9e046538ca6242605a90ba8ca70a4414f827504f60554b3d411985360a7c08a816f02be09dc6638119196e24fc16e80b9150d046614d829f022a05bc0af842104ee))))) (q (q (q (ReplayFast.packedGroup 6 0x42340568fdd02ba3b24864c4992c9114bea7981ef0a5e361a6cbcf711ac63dec82d805f2712365c410908f23fa4c5c0ae93bb1d91365e05c80a49ac73dc46b18e5317ae3cd400a8f571ac6029422a8791008e02e4988807b1eca47c464a8d431d91358e5eb8f35014a416c05a8f711baa4ef4a8b803910423d5c8478455262e449c7644d25808244f41d886870a5e1552689c4330c0d3226101821d2b992f5e0bf916c83d717041fd8059144233f421c83c882ff3dc40bf8795104607aa095d54b025507be24c808f073a505a0bfc4b902fe00140008c891ef6344c729803b296e3d5c1cd8d251d9212649678f8d2bd2031c82d964917ae057416c82250b7602b484481ee9a4b32247bd817f0006000482d92ec9a2705fc6448f7b0006000482d8d1325da3b22689c17f006a12e4a558c891ef605fc0018001000a029482d84b903e252dc729809b04163cd4976821d10fa3b243d084990f96427c0f381e91f1a0b642d99487214532260bf80a51a3234542468d1303e2358c7ab8c891ca600dc6ea84550f22481c988807b0a9252746924c899ac63d5c1cd84b9011a082c6448f711e6a18847c64d638002416c01d8e5304163dc479a8519277e21f2689c17f1a263d5c01d93c11ca5344e0bf8035014a416c9e08e53006e375422a87912622357c03d8f651f1e3dc48f8851d1d9210d464bc821211e350a0bfc17f1ef6325c6898e529a2f08341884d1382aa345c3788d129a2f12e49bb8d13a7823e3c7b8820b2839325e0bf8f7b091a12e468c8d15012604c409f81331e8e3b2496886fd2c92484c047952722d2556c26f844f25e905fe0bf93ad1ca52b2610692b682ff3dc40bf820d04163d1c79a851320b62b2410e8ec909324ee40ae9315291905fe0bf81531e8e3dc425c8043014e051c7648c971e6a17b49de8dd4992f3dc4289905b1593057c46bd4cf0f6e1ed4452c7ad211e3f7207bc14301ee08347a342bf811a4f040aa8d6282ff12e495b40f7897204c495b40a59ee203dc72982bf1baa02947c680370c263e2c2dd905b1a26345c11291f702fe41dc3d1927f2bd21e3c79a8c690c3a06e4ae98f8e857f0afc7ab80a51f1a22941e98f711eca4cbc847882103d5229615f8f57114a1e447bd48a5814a0afc7ab8041097244f442a8f651ee23e3482d850b294210d242ac42f0f4f01641e5950701090afe7b880f71ca600ec82d82bf27023dea15fc0f71ca602947c686131f1612343d395e902ae0afa3d3c0f71ca602947c686131f164f5430e8f8e857f416c25c81f12bd21bf4683939f098905fe3c9908f24520afa07bc0f7097204860a990be81ef02947c684b91e8e42ec85f81471ef63b240af80f70f421eb464b40f7a0b64b4a052c4b9014a04c407b90bf1ca503de07b8f7b014a229479a8d191a2a04cc09f8ec91e8e023c0908f8b2cc205fa090c0a5027e3d1c0998ec901ee3dec246964902ba416c09081fd0b723d5c3d38855257103de05280f70282394a07bc131097242fa052cf7101ee394c04688a51e6a10cc25c8d191a2a235c7c585bd2646082c00f925f014a4f8464486bb08121a0487f81530e05235e07b8e53011a229479a84330972171c85d8f7b11ae46841038f4721922b2485886bb07362c3a564d05b1a123d5c1cb84472ada502453848d7a0b646841038f470da6235c53e956d28110c5e86f8f8a845300dc3ca8cdc81ef03dc7c581fd012e1e544118f7103d7416ca0d4121914a089c79a40f7886612e42de81210bc614dc07b8ec9011e126494692bd1ead03de4528f350b7a12e409085e904123d1c219811505ba07ac45694c901ed07ae2de84b90242178c8f780910866346468a81eb04523dec6448ce92a4245a2114c4b9012e1e5c4028d97225610220f5c8a51e6a16f425c85e904123d1c16e81150c8e0bb453588af1912056a090d1ef114a3cd436691f304123d1c18b81eb0dee1bac33c8f7b1f1e025c3c982291d92433416e81210eae2b22114c5bd086612e424c91e329a23d920f5d1f3114a3cd41048f47062e16f421984b91a3234540f58ec90932428c8d291691ef61b7c11441eba3e6229479a82091e8e0c5c8f785bd086612e408a82dd219a22bc64486bb0e061c7c04b86090f26086c0f54317811e539445682dd1d9108a64528f3523e608247a386cd23de16f4219905b0972128486b8703012e182430186550f26086c1148251211e15ec057839d0002428c18b8ec8a3e71b348f785bd086612e468c8d1524be22844518a650d0210248518c890d7643fc7648f7b0e063e3c09083350eba2a8a8f7c5bd0972346468a81f124be4f84366868123e63e3caf486fd0dce3dec8b490a323de3b228f9c6f32bd147be2868120a257346468a853726be48947ab50ff892a125c20184330e3e4f842f386030dd64d826cbc39d07360f6445c48a59ee2365c8f78f7b225643fc21985bd114a0e741ec48a5891a12e44528408a3df44ac7ab905b09723dc49c494fb1046208472987ad211e42fc7ee94089a1b487c01c804b1a1944ae8958f7b21fe416c7b893891042423c8f783d3205a3d928f7d05b1ee24e2441487bf104a1e3c410908f10461e542898dd5275e042c7298065245604c40cb824123e544ae25c839b114a32248b648a58472023c764821d02be44ac45250ffa1fe3dec8b684b9116a22e4644518f811a) (ReplayFast.packedGroup 6 0x50ee35b83bea86b166c888463b8bea18ea235c5ef20f90f1652a8033078a040c235463b877e18eca19c85f1119425e02f81129e433d3416e8f2086cb431c1b290969593054c564542785420a4c0ea52f5890e10ac0259232a5e30e6c9af92f48f671ecc41b47b9826e4bc40af80030f72064249fc421127d507e01d8cdd0a7744dc3ca853b10465932a0ec131226d505e2de84332519504e28584ad0f9e209c9fe52efa5de4ebaa07c40d14415026023931f0765501e09991710f26516a910c487244255722eec3f90bb94faea5e8d4299d345ec67453d9a11e4b2620e8487259114ee29d8792a77b127424d91dc9593105456447fd8ea60be41be87fd119144e635a86d722724542880c2c729fd1b76838961920211b6e36d863d0db925ee13a82c705591cce1b6873292bb0df4880933092b32564124823f12b925664ac824312f54ed67ec8e46a73f0a541538112a70f01641e98041249e021486595072c294e1684792c6a6ef511c9c792da8b9f01042e74cfd881a33f29bac04107a6016404341bb837602927c6c40b1f194dc61cd95f8a6c318b4ab553418c5a55ba669c08f19a548c60a39230a653031c9944b658cee2d9289ac41522694bde24a92f6a67f0b04a634f3582023cd26b7c06b1add1d6e213875a981f10c4607532d82ae52ba97dc08f25f517761cd85dca20b016c882531d88064cb2919c1f724654c56287941ea61f057c287844709124664a03959110594c0622891dca13b103c0468059008202d484e85cea5bb4d044fe879327b14b260b392270be602c2963c41d104250ea95cc04b044a510229dc80b0a754ade01d92d6a537031c0a3929189320574094526382ba4ee291dc0530e3e10cc073c6090c06086c2af80e6a46b00e491a8421086a012ca5487a10f46200c3c79479075148d60258421185944ae210912aa44f10ac84787e1001a4b6a912c05926e948861cc95aca42304ec216815f24221e4c9d6800100064bb290fd48500064b0290cc79527d5484e2af8604868308941a0520fa9e652241f69234a41b051c04f48a5904622944104089881e02228f9c15f163d47c62a2966ea3df011432e45bf8ae616fa8acc3d122b147b602580ad2c5a483a8d0c7ff002e19728b6c65b0aa9416e4f4822c9f07180c4f491ba9ef7011c32e4f7186f63d327b2c42d267d253e01b81fd129d3d5e0fe95fe9e8f526ca4f4c6598ca498a79ac4dd24c53b2655985d31559394e8948c3a9bab07d404c4d3d891213dc0b4934c9a3350d4a19423586d608d268ac0531cf12c1672985391ca9093e10e824f10f921ee22a912689731e5c402922089571e848f640a5814a3dc20f2c4930296130207bd53902824c7441b80010f3a4eb2052c87b1ca634547b284ab09723e2c0528f8303ca3dec97280f71eae34f47368207284d12ae25c8f8b014a3e0c0f28f7b25ca208c8ae80f71eae121c27f8f470da612bc2558131028a04f42218e5324623b2225cc0a51f0607947bd92e51042423c411915d01ee3d5c82d887b1ca634547b28d3d1cda08341058f471e6a12e45828dd4897303dc7ab81e51ef602947c184b91442110c0a1923e9a2b02947c1905b225521ee0f28f7b10f602947c192e510461e549d6487b814a3e0c0f28f7b25ca2084405882322ba03dc7ab84b91a32345400089271eca21ec8b68e53006e3754a798a210aa2152422184510cc248fc09d81451d923d1c8cbc49d242545b6410908f01ee3d5c82d8d3d1cda082c43e8f349a7b20a43df882322ba03dc7ab81e51ef602947c184b9026248fc2218a21028e37548cb8ec890f7001c0528f8303ca3dec243882320b621ea2e7d4f307a601649bc8d8681ef07947bd80a51f06121c27f905b072e4fd49c484470076208c729915d1006421491f84ab074e03dc2e78f8a83cb45b47ab8397014a3e0c69e8ec90916416c27f843510462054410908f0f5a05a495680ad00120794091516da2da46840298f64a34345b4988804b1ba945b60528f831a7a3b2427f905b02d25a040564f8f818e4b1a7c6c041018e052c22a930f1a7734eca784d3d8926023c0528f8320b612e469e8f8b0c5a184c79a8f8d1f1e37548958f6523c6170c6c38f5702f6394c05a948e9f1f34f47c586291f1e184c7c680a51f0613fc82d805f086a45b441184311006017c8b6839d0926023c25c80c702964ca497d86f52ab6110c22a947f1ead34f6249808f014a3e0c27f905b097234f46ea916d256a3e3430e86211f1e3cd48d08f57007210d44118803252256ca8d0c6f109721154aad516d9baa02947c184ff20b65a147b24d97901e514269ec493011e02947c1905b097234f47298d971e6a18847c692b522563d926cbd05b014a3e0c6cb912b89fe10d49c192029b2f3d9400a93111ead34f6249808f014a3e0c25c8d3d1f1a4ad45f78f649ac7059c27c8487095a20b441b908f0f7e4b740584d3d8c2618847c585ed1e692f5e29b8d088a5f342473685e1098d135668485e308864a6a18bc0af108613520bfd545098902965eb8f3502fe029482d84b91ac63dec6cb8dd5016a394c0bd8f57062e423c8468d3d1fba014c764852f1ec90c5e0bf8bd71e6a02946cb8dd5016a394c6b18f7b02821e4c18b4d3d814a2f5c79a8d971baa02d4729817f1f16358c7bd81411ee2142c25c817b1eae34f47a3905b211e)) (q (ReplayFast.packedGroup 6 0x16a40524929851e0b241c1811300fe149c5ff8411042e342a48ec91d1251226e5b78b9519062d1a147c2c921a2192c32280df26ce461ca3194d301a2036c06b95ad1dce0f0c1c180d517fa09d444d838915ba044c03f806f18ba4624a5185a928ae317c0d78921051e06a420385e2a313523c00a91eb23112e5e02e84312b49226ea4582c921a2192c06f9367230e518ca6980db01ae56b41e1838301aa2b74afa95ff172e5164a2a807f2c1e528ca2b96050a4a226c293560fa022005475a5605963a13b47578015201557fe1b19458972f1d2c5cb55f587062b74a6980d7078629eaae3cb9120f5247648e847b124556b685f826101b6029a773cbfd01a2035c76443c3abfe0f0c06a8ee717fe3c42773c3c301aa3b9a774c0db013d0f0ead682c926ce0f0a1efcee907bd56b616495f48787593c1e1838318be2b741334d0187360f6a1e1c13117fa571c1f883c301a204b21e1d5c707e60fbc1f6825d04c256b41c180d5059209d4b028f1126ce4344a6993a50c9216a45c893131a0206a41e1857cac0b571c2098411042d571e130813101be535caff90bf0fb6131c1ff826129ae57fc12e95ad0262035406f82c904ea130c246811328a63b9c9b393a529a61494ae385a8abff04c45fe80d11d91571e5c88388ab5b10141fa808f011a04c406f94d7098e1f6aa6bc2c929fd47aeae38e3c9eaf10b42da8f569d9331744a54a6b87e6535a1c1c0d517fa0b248f586630d0a19fc34480d707064bfc5ff95ff1d9256b4131825d14ca29ac1818a7cab5b12845968b8516d62e1cb1b933f0e961ad4a6e86d49d9356b42f28f490c46098c76485d514ed57fe77385b12beb07440894bffa17609849e04383a3d61a2433f80d50706098c311c5b101490e0eaff80d701a2036c8f586890cfe1a1432280d517fa037c16482750c460e0cafc81128dbb0fb41e54623876a522ca2c894b05420d8c5ff825d0b6257d485f820b07e63c441f68d011702188c36e8b7097ff027c5ff8a6eabff47ac32282c904ea044cafc83830a4d57d662e894b2be957e687d92eaabeb3b9c53755f3ac0a3d22ad6c26114dd523e7798fd5291e56b2ae9c4f30a49573635594fd0ee2130a773cee72be638f2773c133027e3b9a7f0c6950d2e1dca790c5bb24212e5e5d2873f17512e065c087510e722e5a5c0cba50eae2e525bfcb7f170e128c5c04f119e223b9c09b8fda8c473c843118fe0ab8f0b74ad6c15f16293c460a181351e215646ac885910b0e2ccaac8cb350b122e7a9e8c5e92a8a4f4262ec36118b9562e0378112aadb131c29353b588821b2c330507b8d2e0d8cae84c5f86be1a640d995d098bb44b40b74bff86c2252c3ed4add80f64202486c5370b162ffa1efc1351c7d076e596858f17090356164936729a603545fd80df28c6076c1fa80d7080a131c13187fb1129035606f946303b60fd406b8405098e0b249b380d5080e0ff4868864929a615fc13a83df04ae421c5ed907a87bf035c3fd89290b1e24320edc2c921a21924a6993670afe0f7cab682c921a21924a6993670afe098c0ed93b500fe2b7462f858718b92b762c08adca76b0b240ed806d0af60e749da556d97f615ec1ce85cd07864ed698981a887bf036c06b82c926ce534c068827517fa518c868864507be06945c88bfaa25b44b40934b91835e2e421efc2a1276a421c87d839b073a15fc1ef89ff0b0228029dacbfb036610041f785e3051e09840538bff0b16273c4c78a4719070c0c9da4bff92ea1634521428fa17e0a3a5fec2c906ba55b48684bfb97f62ffc5fe8c82ab1312a42538a0e972306d40d44ae18952129c57049219242247c238892a971f08143698d40964b0d741744b1d963a2c945c784d3172d2c9626884cf17212c7658f8b1d099a2c92ab7c03711ed55b632382e8aad72b9453a84a314e12b9653e8ae5094a2bb2aaed55d1f4e184c7ce555d8c5a4d2e30a8ff6968b2d1c5a684a3168906a606d934a834b06a40d253278d6a0d549f2888903ee4c9a11ac1a70469556e0b49392aa734e0c61d552d88ee30ea9c3c15f22e259b242ac855270d4d360b384fd090e4d32a78c03b29e14a46948935aaa17059c24384210a261e8441d950b016154ae7a29527a9ee00049bb5523906e1efc0c854f182820f92a72c5cb252d53861088e6ca98f10cca5754bd885e52be246839b082602340aa920708aa14bc26095990a3e1aec8ea5423812202f2a0fc13b283d4b7621592dca75f423c3f080ad090a508a952c03b254a4b6a999c03b02824cca8c4c0151ce9413601c92a7229d039e029842701cd1a9e35390af0cf2178a7b2d3af02824622650c42102be4bb4056801119421e82662c1671ec91d2620d923b20991cae0638cc4834b069401947158bf21cfc1ac86a10e921c52360c6c10e550f9622383e527e95076208848d0de2357c262844328394dfe289937f27114f261f993c8a95719ac99894a9a64e21aaa4ed49d25461bac2a585e4a93b179c2f4854b0a8a583aa4dcf3103763742a4bc7ad0f96589a41ec423107952461cd83dea91f0b7477954879e7a0b7475f54858a62066aa3cc4dd261151c632d8655093d176e8ae87410bb512ce223947109654d662dc842326b12f2e32386550ab52ee65dc85f9179551ae32d864908b52ff62c48bfca8a3059c0af8f1897f716442c3858b17f5) (q (ReplayFast.packedGroup 6 0x31f45aa92c30a3e2d848a69287098e0fbc590857f06562c4402f831905e22a640b2837f2ba206745c885ad00f62acc5508ab11502299454886b505c20b0486e4165a50e0cbc2bf832b16b60c64164816495334a1c197857f06562d6c18c82c9047205961c980bd068e0d8c1af8a9d15662a845588a81156a2a44332873702c901c61648a7f25862d5428f8b61016e036c19780df065a131c1f78b2106562d6c5888c7d14ce2d6411c839305420d8c1af95d300e207d4a5194570cb629cc0378a9915792d861b0816e96b302dc53f8b550a3e4a1c19780df065a131c1f78b2106564b0c5ad8b1118fa299c8a685a9016e2e44ae8837f219d2d5605b832f14fe037c1968b2116224b0c63e8a6b0a4a1da41c08771157e1a649d2807f0b4d2afe05b828501a2036c18c832f059209d459892252c124ed255ecabf157a176472a435197262a741a88aa09533433c11d8a989643034416480b7065e0cb453f80df16222d5434d94c501b62c84a6a92c326e62d845ac96090a4a01641c080332ba206bc5c44b598a3e02945ac8bfb07820f625c9ca9d15662ac455a85f90cca1ce4a184b61859202dc197832d01be2c445aa869b298a036c59094d506fe57445c88b8896ab02dc197832d14fe037c63e831916aa1a5c5cc83f117262d8462e84f297270b2434a82a90d322e4a5ccc2c9016e0cbc53f80df065a2d5434a82a90d32131c2468b611727075c5c4cbfb01492d861c3852496ab02dc53f8b5506c60cb496182c90ed20e4c943827521f641ec19780df16224dcc63e8b6100f62dc62e680a496c30b2413a805525d60f641ce8b91079d2d5605b828516a92d6e01e831080e301c418880bc96b30e4c15081d70b992d5605b832f065a29fc06f8b11258631f45358319059209d457080db16620d841c095d316a712342924b4783ea433a598c3a104ea574402a819900652c860d295d106fe075a588c3f5080a131a570d1c9276929fe05b832d065e037c2614a79807a25ba539c19b035129c68758a71028238f2538c13721d5299e05b832b065e179248dcae12ad50ede20683b689db13b4574488d97362e242518b9281ab0fd41f781a4816f035416480b70f130a841c54649914e090c44f435388f6234a170c35305c114a618288fa87bf17e42fb8ba2816f14a42bf94d50a52192406b83df01aa0b243c49367016d1e262bf82c903ad163e48c891b006502de0ed80b70b1d19162fc93f08af31dbc1c84529859253fca69907b0a5203543b983908a530b249b3864901ae0f7c3228361068e2d1c83d80d517fa037c1c887350ee23b9c2948b5316222d845ae8b590ce61e24594833f10d2450ca7493e50996134c2f785f516aa2d6c0e796090cb60f042d885788f13509c03c8a668a530b2406f834726ce3b9c2948b7116422e745c48b9914ee0594598942700fe2e0a0b2c26f0d1a067c160833f10d2450c3c4816529d114a616480df068e4d9c773888d16ee1acc294488d8cda037c16486b50a522e9c4468b39033e0b0419f824310e21f1c531d09703852236a13807914fd14a62e9866d0bf22814444888b111a2074415885110be1b543eb86390486298c2948b2f18d629c2531ca7b166a01e4060452988e2111c29e8529017a29cc5318a7920f229ba773cb7517522d7c5c68b9b174a1adc33985f9077e222c436833f170f2cdc089807f170d320e2e994330c7131ae03c811298af167ca6a4a778cd219bc5d24921a28650da44dc591067d19261ef80d72586192406a80db1136084404f489b87be035c961864901aa0234034889b01b60fbc921464981be5014a69806918ae5314490458f94ee29ec2c78a6283b7076c5c143df8c8a0d845fe81311296037c77380d507221dbc098864914d60fcc20082c920f62d1c1ef808d0c8a4d9c85f889b07221dc4ac58069284e320a324c2c901be035483d8b471dce0e443b783df0ee204c4322864926ce3ba46358f4908265154a298add00f216c42e681351e393ba620a85e28c930b2406f80d520f62d1c77383910ede0f7c7748131011a0b2486880db0c92029c04f819b07de342e68581a89dd303542e3821087bf04c43ed8a6b18fa18241ef936724dd31f61f6965e87bf0f7c63e81351dd2185409f8e309dd304fc7204c7d9e52185477581331ced0f7e1ef8f4898d73ba40a18f4898af023444d4c5598aa12942548c5a98ab31542538c5698cf319c25284a718d5319e63384a918f93ba67a481351e253b9ea6b80d5072241eca6987729dc73b8c0a181351de13b8e7e981371dc5342e03480be990717342d88f1095cb44547a44ae182622b845724b6f87da0fc4277464585921914ae84b4781aa476244dc2c921a206a4324819a878707e4af7438386c205ca147c35f0362574206ac3830592562c16490d1051e0fd41f781a905924d9c1c18add01ae035433f83c31dd209749898b4687870b240898bfd01ae3b9c06882c9051e0e0c62e867f07ea0fbc0d4936711360f0c06a807f262616a48c4489b81a2226a322c64521a1226e1c180d5113624a61e880a491370a3c1f8838307ea2dbc49483ed17fa035c1648add18ba13ac1f9928d24560f0c06a80df02260f5ca318217113614647a0904b2aa2410a5b7c2c908d2192c868492992521dc414783ef07ea0b241c19367022601fc06a827521a219141c48b91168f) (ReplayFast.packedGroup 6 0x21c43e38ae11856317c62481a114c52b862c88249033e590a16fcaaf06a21da405b8735065e2b843f3914305c20b7c1c1c1e118710b7e05b832f0ed20d441248a5b06560e041c380d505be0b2406d80d1154e34cc14742e1816e0cbc17883550d6e0b844329437077e045426583831772317c2fa8bc895c32b7455783510e6a21a456f824907be02dc1978a5306561da41c0838701aa0b7c1a882c901b603445538d33051e078461b4adf8cd2226a56ecaaf06a21da405b8381070e1cd406f83df06320cbc17882c915ba311463a8c71049216441608abd0f82044c553805f1a66070c0ce95d0957b1adc3f3914305c22194a1b8abd17812b7655787690e6a037c1ef80b706320bc456e8c43188e199499f86b329bd2b7655783510ed21cd406f83df016e0bc435a8abf18e6175c36d88790fce450c1708865286e2af45df4abf816e1cd4178866511f621fc436889a955f03543b4873501be0f7c05b8319065e0bc45578bf517f22f845fb83550cca50c42fa85f917e6317c5ea40d586a202dc1c3832b065a0b2406d80d1154e035403c8abe81ab075406a80a714cd2b6e03f8112955f0d4405b838706560cb41648113154e2abc56e8abf8bb2299a557c0b705e20cbc18c83df154e2fc45ef87690e6a19bc35a88fb10f21f9c8a182e1155e300c5d78865286e2af608a84cb07052abe2388bad17ce13742904aada9ba1b6a1a8c351154f02dc3b4838101be01c4344832b065a0cbc1648a6b0a3e044c6798aa70ca215548ce855a954f02dc197832d162231f453580d101b601c434482c904ea2cc48e48abf0aa90d4605b80d101b61da41c0838701be0f7c038868906560c6419782f10592044c1a8807b00f201a416f81650b5e2fb46bf8b311533156439883b086a322841a888a315622a9c14784710d362aa22d6d4c50b590f7e1ef8771250d0f7e05b80d101be036c0388c570d121a54195832d06320cbc164827509864204a6a9287161a164c1c383810ece0b7c5988abd12ae17345338aad1532086c3028bcf04863b5c7e0813307bd2ab67318a990436087c3028ea4953326141478c0694cf393c0fa8f3092af2b24736855a911b2d4c727473b86c61cba147c35f051e1af22d6c39b07420fbc9e8855a83b70d8c3b38392839716f459e407181be01c203bc13723e501c605b832b065a0b2403b80db01a22abc0ed808d014e0fbc038888d0e76072c2d693131a15223603880b706560cb406d81db014e0fbc0468aaf00ee0ed4533826325f22ab2038c0b7155e01dc038838704c6439c5b84071816e0cb44ab8077065e01c42e6473b80f203540ea45cd98aa2dfa038c2c902260b2455780b700e217341c9877100ee01e45b845cd8702149a0edcaaf12ae01dc05b8071065a0cbc164827518d6076c4468527111a0e043b885cd153202920edc0db00ee0ed40ed8e4914ce076c58282c9155e31ac03b80bd0e7616c2557c0b706320cb4195807703b6036c4ab809f01a23b245378a9d826e38ba4abc07701b60ed405b81db00e2299c195832d06320b24727809f014e0fc4b2589571ffe3fbc54e8112955b01dc05b837f04c657445c885aa953b02d43168f9e92af027c7be81071eda3b14210815f153a374401c8956953b02d44acc62d1e611d360fb90ce8bb300f404f41db8bb20b246358077016e03440ed81cb012201c4195832d06320b2413a874d06fe2a642e6912d14e22d0a3a6d4230bb1076e2ec81cb00ee299c05b82c90e9a25640fe81da92b302441318b4683b7024419681db168e09d41bf8a991f151d360a08b548bb301dc05b832d0bb2050453745d980ee2b6c05b832f065601dc552874d0bb22b7a3a6c07114ce3df20e5d08103961ceeb1480b6839719fc03b80b70592535435581cb07021d9c03c806902ca16aa0e5c67f0d2a02dc164827529aa1aac1c081132ba2072c975407780e2299c05b832b065a0c6419782f1059201dc33f86ab29aa2b7439a83870ee21d9c2cc80db013e1cec5a3874d155a2acc5508ab5155e19b4490c3550bea50c239dc09f15c115ae5548ab315422aac39d8959156a21e4266892080ef01dc2b58add00e202dc1958b2080ef15ac56e8071016e0cac1968b45153a4b0c03b809f1c9e2d560388a6716a707f47be4b4580e2149a54ecadd016e0cb4197891a911b319c446474d968a1d3454e8c248e9b12a42538c1a8e771d3439d8c269643149c53f456b95ba01c453380b706560cb419782c9070e044c06d807f00de15ac53f809f168e2b8648d8e4e957b592c8cb927a953b12946104a7f95562ac423d8aa692b32acc5508ab10cca23ea2b5c0b707020e1c3b4856b02ca2e2216fc2bb05be25620b2c0b7050a034406d832b06320cbc13a869918be57440d7816502c61b2c8b48a7e8ad702dc14280d101b60cac18c832f04ea16a49d28c5f2ba215ac0d7816502c64ed4a628a7f972214ce4ac82ba82c7101c0b14165880a0ffc0194071816e0cb418c832f059209d453f80df14d64b0c5888b2100e20ffc2478491091a073c86180db01a20a14ae6816507022a6403f958b0b524e94019853315c12a662d890870b4d059653f8b5300e302dc18c964b016e0cbc53f80df065a131c1f78b11258631f45aa851f01b603445b0807100da01fc0d28cb920f6574c53993130cb60372038c071016e0cbc1968a7f01be)))) (q (q (ReplayFast.packedGroup 6 0x1540d7803302c60fd41d885e906ad06d606a80b7063209d4164832f065a0cac038868907be007403680df01b6034403a8c5d00de01ec1eb809f04ce06d40b181b70ab60d442f483f5006506d6261802b00620a3c34d95bf15d1035605b8319065a0b2403880d104ea0cbc195868907be007403680df01b601d462e80d500de01ec133935d065a0cac0da8689065e058c0db87310bd215520dbc31906fe0cb4896832f09860cac13a86510caa2cc4b1d872d07ea247419485e906aa14044c540d586fe1a2413a80d50552015cafc8165153214b429881b681ab1a24195832d06320cbc83d95d10d361a64adf82e1163a2fb46c4407589860e4c15282a106c20d8c1af85ad129614cc03a81b501aa01bc034805921ca2fb45388b811236418206ac2a10fd901d615082a500ea01bc3f440758b5e14b44ab80750ab60ec41f683f3017a1824a5191c080eb072c8e080bd294501b60388689016e0cac19782c904ea01d403c807f00da071c06f80d101aa0ec41c1859703a20e4c254855b0bd252140b144a986c202dc196832f003a037c261907b07be196c06e84ec870757ac1ca40d5838e01b403a83f507de00cc3f6853107260744398401d80e21a2405b832b065a0cbc164827501be03541c18adb01b6034425487e7258601e403681c72ada0fd43f683ef00660e4c298801d0aa91fb615285ad0fd3521401941c78542071c1c947e7895201c41c180d101b60b2456d80df0d1202dc20283ff07e206941d8855b0ca214c4ae88cb906fe509a254c0b7065e0cb419580df01aa0b7c29344498932592a1c1c0d501be01c434480b706560cb419782c90706044c03784490a4e14945358c7d162212349f6855b074206a629881a888935514ab684110a4d0b8634c86512c8e2fb44ab82e10aa90e0e05b832b065e0cb4038868907be037c1c180d50a4d0e0e535879119e60d5e1ab839486ab22340a08a9c86a30e6c1f785e90ab50b86aa2964b14e20b7e5358cf2836b39b4564839482cb0d7c12d839281ab037c1ef80b706560c6439a83870ed203540b281b509520b8416f869906a22f446118c1f1822307499f83550bea53b4434435189520cac18c832f05e2175c1c18d35026e5514b258cd885bf0b8406a8165036a12a43b480b707021cd406f83df06560c6417895d1033a4b0c02f83510bae0e0c09b82df17c2310c99f82c10b22440a16fc4490cca31cc16f886518da1fa462f8889140a30c2224c6b50dae44e443f835510da31cc99f8bf88707092411f8bf517f22f845ea866518be4c9c2fa8bf286a32f446118c1f18224cfc16085910d6619941aa886910e221ac8a187c710560efc22481c285c30b2408982c9016e0e0413a908701aa05940da84a901be01e457180b700f20b2456d80d502ca06d43b4873501be0c6417884a9026e2b9c61f82df86aa17d443287ed27c906d605b8381070e037c19782c9036a286450d82df17ee036c06881a52ba20754328806d14e50b7e05b82f1065e037c39a8165036a0c64622876918ea2af43e083df18e20cac61083810592092416085910226017c0e1819d0342574434c8c6e836b02dc39a83df06560c6419782c9036a304c62582df14c62f8a16fc0b7065e0c640da82c915b631020dac769016e0e041ef832f036a321c16f95d10d3611c463d42df855202dc1978a5914b60cac61482c901b603441478382836b059406a8769016e0e041c3873505e20d5435b81b510d20b7c1df88890fd204dc43242df87be02dc19785f90bea0b7c56f8c3718be321216fc0b7065e0b2416f8c351802069c0ea807915e10b7e13a8c5f210e2f620dac7e722860b820b2c2c9016e0bc41978319065a0cac1ef80df0e6a1da40b281b516962d345a786650d6a0d5416f886922860efc50285f51676317c5a442df9696226c5938adb168506d60da82c9016e0bc41978319065a0cac1ef80df0e6a1da40b282df17520d444348879170d0d4635b8355228607841df8b5f0bea317c5d042df8d6a175c36b8a770cca2e2a0dac2c9016e0bc41978319065a0cac1ef80df0e6a1da40b2887f110221b442f81b503720b7c43c933f03c22d7462f959106a121e605b873501be0f7c196832f174a2b7c5c6435184924cfc2eb8b9f174e17d431c42df96964cfc5a641b590f2450c13a82c9016e0bc41978319065a0cac1ef80df0e6a0e043b4816505be06d45a78b2706aa4f9484385f516910b7e59b8ba9210e0d5435b83bf0bea2e820dac87922860b2405b82f1065e0c64196832b07be037c39a876902ca06d459c88fb06aa4f9462f85f5166506d616480b7065a2b6c089807914dd059659f8b7516ee2db45b985d70d6629dc36b887f10da4cfc5958adb16d5035639a83df016e0cb418c832f05e20d4406a81b502ca2dd45b98aad1655059606a8769016e0e041c3816505bd23ee0f08b2885bf06d406a87690e6a037c1ef80b7065a0cbc17882df166a2ccc5978b39166e19a449042df836a1da439a80df07be02dc196832f05e20b7c53b8b8b157e2e3216fc2df113621a44359143105623ec5d08ba90bea0d54a1d42df973e2e944908ba6836b02dc16f8aaf06a20e1c195832d0492175c06d8aa71f7e25bc53341658d3257440da8164955b4cfc2eb8aac85bf2b745578351016e1cd41ef8319065e0b2416f8c4b14c709242c882c115be) (q (ReplayFast.packedGroup 6 0xe6caa34bfb93de270417989d497f327ec237847d13ee53144784a17941e285c5fbc39f073a120423a88f328ae282a1a9c35311852fd65f98a2708e624025f9c47108fe23d2182c917138a0c144f74bf18e7227ba506c00f001642348478a0c80e310340384bed807e02d49064be7a1f654025f1ce9d02f63fe25f0c2971f9d2f7e02c8d1a97a313d4749842117a23a7c3098ea527de10cc38f8e8900a601ccb26815d01ce2084201880b1db12f465e88ea50c263a4a5eec82117b3423c5eac22528592f469f78bef1d112f3e1f98d249793023c2499208864b00bc0948325025d2f062888dee977f108c0298167015a2ee69709176975f12fc07084c4975b52e49fe4a0d82be28325d3c62f1e752e960d990e50c052e8e2198602974308747d34b9f9e9a07fc79d4b9dabba2a425cdc2a10af627a25cccb1d081a0eca5c9c69f0a3631625c8c0e9164e534a115c22b19392e36215848724652e2e1e8924097133f8c6ce4717a2821ab2145c52b10a2190c1458716970f1ae433c875f0e012db63a88b6c97030d7c12d916696ff0dc412687d096ef1afc383474f93521d3c4d34817a8de205a5bac43b08b5251e16082b717b92486338827f2796251a12bc25712412dce3b894e28ad709fc2b58c7896e31f541364b6d89461b6a5b5c753049a0df237dc1010df52d8694784d896bb17848e64b5b867244025acc58b02e92d561a5837c96a716440ba4b4f858a0cac1c54a77859e459c1c982f114ed2d360d081c2928f08eca8642b5856a5442471c94712a211e44714b4b85a21aaa3f2c2d1152d03be07787e4969300bc00f80e2968f0b14195838c968b4504aaa41b38c0606cc3044b43881a502259fcd470af60e8401945f1890e1084289950b210a17cc2f888438162210c26c45158b7a180a22bc5151bdd113e22784572359150e36f85e283d3080c10e8c890b72001400081e9211221f22a0c5410c7e150a59ec53901492cee3a68b471ca912e601d84b928e92ce601d947485bf1bf416f48fb91f629aa59ac6291b890b7e67988fb05bd2cce3128dbe89232bb4575874f159910162058a21089a114ca79805907a601041fc840509220f1c91b93790cc12cc685790932899035622180d4965f423c2da87e1001a429a1e3c69b0d320f1a596c297052605da594c6fd05bd2c9e86a80e49643011c20584551a752c769af94169623123428f8cf5097d2b061038ac095e318bc00a4ae988020fbc1068ae295cf0fbc20085e695c71be42f44ae18d06116a56fc6df0dd645a256ec40107de17a237cc6e70df245a256dc4150086051ca568a67017d2afe0a68abd840e39b2557c03b0dfa33cc2f181f125512ab60cf82432c8517ee0d185fb0e2d2a9e1b08176953b10840568a73a71e278a40ad15d102a4f4c2574a67841625ba4c3ca731e863d044c380b514cd29fe21094f7271200049cc49879e82261c79e8a731e8610844f1882129ee24fc84780011d7a02b4a5680c7028e05748f249879e8229cc7a1898714cf299c6e449879e8202244c380a494ef1cd40ba4a739e8229cc75e8421217602d49c88dc894e729cc43d8f3c94e73d0485d80b525be3722533c04b127e28449bb8ebd25363d12531c499025128e627c848714712966046840f0b9d036e2da842103fa089483b80050002036c99c4a19829627362499155265205da4c9c4d904361c2c304498b80b20f540434855808221524c3c6330c4a3ca42f68f4889c710f4271849e92af0ae4673492d8ece1cb2490c2cd034e075208ec11d0f412476400880521f2209427a964c923750340bb48fb88064b44982488d8a3e507202ec05d0aea0f2a440c53724dd21e628588f690cb0e1c3ba481f84164f023f6c5bd27451fa634193c28fcf07d465d927e8ba3122409d850b073210d4411879522ba205404b85d12a911f662068cfd08a22882398c40d008e0edc97b80708cb707d447b46558b7a148464e85268ca30b443b88a968b9b0d8c8dd45ad8cfa538a173c32d2a11049619591668207049417340fd820603f22b5c8410fb1037621c80dc8a671b0488485e88a6300f4276c1d1294512a62218bd687d342d4ac2922a82ff08340ac86fd02fd0f7e1f484f728310eb60ae916a81ab14dc06a4383896e116a1c0c4b508b50dfe14e829b05220a7c657813719810d5e0a0813319c90d562da842d103d0cbea68879286531b4c25942e1890e13e492d428fa12227320e5c15f14c1071e0358d02836f208497241b5809603420d7c4fd2a25058e207812081b74224a2040d1a11e510205bc7ff002e0f4492083f30b8a0ec41d9843923b901c62a892f0803b0074961406f970a1644596406d83ee07f472e401d82c602dc0368381070e00741ef80710d120cac1968319065e0bc4164827501be50f40d481af01a2015c037806900aa41ec34d85cd01b506be48e892d14ce261c4c5847b132506a61d0840106a1036e533856a81a3034406f801d016e01b4a1e8163070e0f7c195832d065e246c5338a7e81a301c416480d101b600cc29880df00da1a24635807b153200741ef80b7065e1dccae385ae82c701c434480b706560cb404685d9007a029c03483ef0352255a06ac03b1dc20eb203ac6cb22d101b6164807101a2036c06f806d003a0f7c34480b706560cb418c832f04ea01d41bf80d5036a16bcb2395d10b5a) (ReplayFast.packedGroup 6 0x30e66018c1f064a0bf420083ef074200b41fb904f1c4e364c8388cd50bd246f48304c21873a0c94a484c1398263082601c90b183e0c941cd8c03237e37e2601c90b044e300a611c16725a9300e0c18e591e76080c17e8325030603044514325873a0c947b54be3884e07a25d6c7ad0f9657ea5b3c2dd023d0eee5cf8f3b05fa2d9c7a6432585fa060c1cd839d064a2eb41dd8d791aee300c79d801517c615fc1ec8c2298072eb419282fd003e00bc0fa8985114644c403d844311ce03a423f928713290eee1928bad05fa106c1dd8f3b03ea2614451962100f6239a1ddcbad064a0e6c1ce80150afe0f646018a03083600eca2485191046208449c8803101611c41d5858307752eb61cd83ff07ee3fe420d8519086a20848478bef26b6350c805815d1df22eb48aa852696cf0e445b34c37940611d44fb4c3591e212045014c03803e009c85990b7010d2ba61cf839d11a6120423a889328ae2302192c183064a30d4721432583060c9474e851903063a74aba8072864b060c753850f07fe0fdc5f78eaf1d3a149c5d642fd95d2060c1928ea70a1e300c223839d1d220bf41cd8031003e0e7c013802f1d3a149c61a91cf1186283c4fd8e431b66116c0a49576864b0bf40ab818315d20c94721839d1d2230d674e8c1d992e5122192c2fd07420e7c0c18ae919a2333c37483ff07de131427a839d1d220c940ae80731d392ba660182fd03e20ffc1f783a1073e0e745748d651ace40842108c1d20521ba448184f52bd930761ce8ae9204207c4601921928852ba660182fd15d208240bd4ae983e2300ca218793211e00ec17e8f3b25ae4d6c8cd815d064a3074793432587fe0c92560c0532549254e01b8952926f161c2c48974923b19ec2ac4717835615f2182c8cf0bea237217ecf4d03060e6c1ce8f7700d60bf479d87171d223fb409f94fb257a089c29b83048e2f3ddc0c181f11e9a0e6c38b8e85122704fc5d947178e2e242e0c18e588e2f04fc29d430588020e8401683f7073a359c81a927920510bf67a6818304720dd41c880bd1165060e0c18f7685ef46c44e28917060a0bf488089ae85cf26bc17f89c484bb25c42c88a4283070e6c00f8ae91e76097453385ed0416060c6fc93c1028e400c9cb8ef883072ba479d825d0bda0e7421081831c0600e4173880110122014847808b104a47b20c1c42115d23cec12e85ed0416007c533818305ce00e49e081471c32371445294ea8307014c9bb83ff07ee20044048805123a423c04588251c424d6cb26818328890b9e5748f3b04ba082c20083ef24c109765748f3b07de007c5608f4d04ba07ec7c9425d873a2ba479d825d016a0b9c1cd83db13090b9e173825d15d23cec20083f704aa026c8d986090e2e244417b89308e2f2ba479d825d04aa098417391b30e2e0e740c5817d00e63daa38bc3f7080218244ce89f305ef17e47ca42e79e9a09745748f3b07fe00bc1738717013604b449b82f7122e04d476742f785ee0be4179892f122653fc8a082c91216060446f4937805e0ffc096839d138a245409a818b02fa01cc781471787de007c0538717130227141878c3513a91c5e1f7801f014e0bec06b8c370e2e24dc61c8c3f05ea0be44cb4c3f93060c0c4f747178e2e06044c1830329de27ba17dcc3f13060bec4d74c3f85ea0bcc4bf4937926e0bd44a14c3791de0bd44734717830606044f042e79e9a0fbc00f944b04b6098c05382e70e2e30d41b2471787de007c0538c350e2e26044ea85d71f251c5e7a680ef132e07844d440ef860625f44ad897f126e067ca6980d7132a03bc47342e787de007c05382e70e2e52d4382868d86ca25fc4e0830313590d961b28981062627521b2c2fb05fe265a12ecae91e760fbc00f80a30142081c7a6825d020630fc45788b305ce1c5c455933505fe1c1446c425d95d23cec1f7801f0146081c7a68c41114e028444e8365115e310c459825d113e067c34688ab05fe30da346d4d301ae518c469889311b203be34682c1267e03bc4394c4383020bcc6224365913a2ba479d83ef003e028c1038f4d188202841b288b30302310c622c89301ae22aa1b2c3ef003e028c10391b311ba229c7a6840107ee09741ae860906ca21242fc933511b24194369907298872274018801f004e00bc0c2830b118653e446c4c4187de007c05182070142094c4598c3f113a060444980d711560bcc18588af0c16236261fc3ef003e028408188af05f20bcc46c88ab18731c14a7f814f228130de46c8c3582aa1c12618c9eb11de11e44ee4c2b8d320a941548697223d2eee1f7801f01460cc40504ae98c5a0e745dd8ae920692eee316862115d22eec8394ae98c662ba40524c278492260a574c23900d618846098ae907223d341ba89d9116610041ff83ef074200b41fb8f951856309c04d9279234a165418291b30a2930ae20083ef0bce260c2d1824912c930a645582f3115d309e11c806b0c42304c57483911e9a18cc20083ff07ee00bc1ba88b313b2026c48b813502863c5c8329061025a4cdc8d98ee90b2a1452612d4d110412eee20083f729a22eea609c40107ee304a611c985184307e460d8f4c8a7714ec9924c1f873a3daa60ec40107ee534260dc40107de08245714c0787360e7402f8c06982731dc6cc4c1187360e74603c3db1171300e1cd8f5c98030e741cd83d897fb))) (q (ReplayFast.packedGroup 6 0x1aa413d8233011610041f783a10736090c4ce88b301360a242f182fd0cf614f42ac428987fe0e6c017860b266e521c4e241c59e820b7477741bf838a0a240df46a987361444795453d93b2167c17e427b98861444045839b06e209ec29e8fa30e5e09ec354472f85fa167c3a98a068a7b0934119437788020fbc1d0839b123a178a17bc01f005e03a213dc27b01160bdc1b8839b19921be434b832485ef08cc288839b05ee09347cb42f786f2022a158c471143d08ce17b823304f719e434a840107de0e841cd801f073e00b41fb802f004a4a1c4ef8291237a563a119c72f05ee08cc1bb8c430b8e022c20083ef07420e743a7827b20fe179c2d4860b16b61d645218a4d13a626fc29582b105e619d429e427b811609ec192474f84f6022c19282f706ee0e6c1cf86970d723324887472f84f6259417b808b0e5e3164192472f84f60bdc4b2823301160db49ef872f18b227aa397c39b073e1d5c4f084db13ba11c44ed83818d060e0217bc27b06ee022c62e827b1736022a119c27b011608cc4b2872f0116144413d823312ca0bdc34a895f073619e43a3824512f234ac61c42f792ca1d644ba423384f60ddc04582f70f3a26741198ba10e9d08ce045874713561a5c20083f70df20a6c11986070eb2166c4d3479d85ee09ec288808b08020e6c1fb879d18be0c9434a86f90c1234ac10f8d5298bf0e6c34b8c568f3b0ddc288839b0f3a2d8a17bc27b06ee022c17b8c5d85fa2e8620083ef0b42178a5b1c22517410bde045827b05ee09dc8d988490d7e0a948b4867906490bde880808b0a220ddc13d8b6307360bdc79e82fb06f2271217bc511011631741bc82f698bb022c1cd8f970c6a3d0262cc2d500492d8e1cd820f16c631644c1875913291aa620083ef0bc509ee1bb86a904f61444045839b1e5631543ce861f1eb531561af90988f3b10041f783f70c0e165c2f1427b8d520b342888c55071a0cd437e839b003e1e7413d86f898b310041f785a10bcd315614d82a50df214441c846a998aa25e4354808b0e7e53f44ba4c5598aa1aa4288839b0d2e0d8c1c68c5799ee1be262ac6a90a22312e14c82910df20e42354c5110d52022a620c47911c91aa64bb874b0e7225d44bc82d103b50dde04586a906ee310416882cd188f312c4bb4c4181160bf46208b9b92ca1cbe3a9897686ef1aa46238c430a220e6c7d18d4b1a9a022c20083ef0742007c01683f7005e46f437c8fd506ee187c80786030d7243c492b872f12ca0b4c074472f803e00bc16780e88a7b14f4425878704fd1aa662386a90116310c288839b1f46352c6a686f91faa0ddc1fb83ef0742100401691bd21c231544f5861f064a1d5c80786b913c22e6c397925709b6276c23889dc98ab310c1cd85111f46022c20083f72b6a181c30f900e8d53310c288839b1f46022c35482fd18ae0a840eb8c5498af14441c94c5586be08744af4c4787420e74888857b052a311c4bb808b0d52312e3a58974988f157c621851107363e8c6a58d4d01161be46258fd506ee311a625c3a1073a1a642bd86f918930a5485e4c4787420e744f3911112c9311626d84648b1729342c58a3e973710041d083f7073a2e6a621c08b0a220e6c318862f1f39310616a86a8987f1a5c61cc6b922d130860f089d2924b128c49243dd87360e7403e83dc96c72d8c724474f8e9e267260fc1e1134d304e4d3874b13512e7e3ab89ea8a2314445cf80a48d5310041f790e10d5219ec2f14c03940616444b34b9f811618bc5c8c39b1ea1202663b8d548a230e6c288879d1992306a3cec39b19f11446045840107360fdc2888d4518ee18746aa451187363d44288808b0f3a082c4044ae39b2e5042404c39b1c911e761cd8cc908020fbc2f4839f0bce443c35c839b003e0fdc30e879d0c1214542c9832504b6028c724479d87363d6a288c51107363cf2288c39b199210041f7808b073e3d4428885e90bc6152c887879d11b209841bc89ee8f3b0e6c04580910da21e747a9475b806e453c3ca875a8a2310041f7839b074200b41fb86cd237a3d4c0a288090a2210041cd839d1e9e0ffc1fb802f012e1e4c3cc908f0f9e42549ad95490c3a086c0ae8ebf1eb64bcc3044809873655fa3cec08b07fe007c1cf802707ee0e7440481d10f3a158429282fd04c20204a2b945929161c9c27948098116007c01788090b3e534c35582d71722038c25b83ba921710041ff82d1198e0e3a404c0b901d91e762cf8cfa8ac31584519874b146d15863a8875714a50eee4fd8751140d0c9619287470eb2295a192c9f30e7e27aa17ec2fd13de1d2c4f542fd8eb21d4c52941838eb228ca076c8d30e962362045c40107de0e841cd802d07ee060c17e8325183e300c0458d571ab23a146fc90150bd246f48018cd51ff1022e1928c030116304c60f408b921600ec17e840107de179c29b92a71216022c20082fd07de17a401d80951a4e34a437c8b9e8117242c64f81830116300c75c82fd26e1022e2b08c0305fa10041f7808b1b22364c8388ae30775022e19285611e7600ec60f82fd08020fbc07685e70bd214dc1d588090f3a022ca2190a1173e32ac65486f881db0c942b08f3b1806307c0768e2a8ac30c946018c1f0ac2304e82991cf1c5515860e38c3918420c9417e89850076307c20083ef0bce14dc1d588011016304c2b086191c1d) (q (ReplayFast.packedGroup 6 0x248611c889f11b2268c146c8d3267e16444349143051a301c442428d81da1cd41d0839d051a067c0d08921114e233c46e907d0bde4f924d1c239046624b6608857f113e007c013805f010a167c2cc88cb119e19b42e993cd037d24861d0839d033e0684453907f119d247607687351406271c4d882ff02e922161608884921717dc52848a98bea269242ec85d10b221b48a1933f134e281452b484b86160be44d64845857221143fc87c31096274c442c1c321ee4cfa3e1c2b90f85212e15c828d03422dac17c89d0908b21b43e2933f0386068452647c386920be45b547c18afe03b439a83a1073a41f42c985ef13fe320c1df474f86920be41be473b87420e6c48e407586c601d2396c4f517b51b3e23d8bf68cef04cc50645438b82150a1bfc67704fd0d5e1ab837e8d57164455646738412533232bc03b075515860219558846b096411a453d881a4e8202ec43100b903b636680ec89ab105426a452f82be487a15fc415057d1446213923a877710c432b436f891e547a0f5c3f303d50d161f890fe865b0fcc98e430384164272177c137261d0b3e205852e8543147c67a426b828655320edc3a1073a50d2076c08b03b603b42b0425393a6307c4ca40ed81161d2c3e0808b05fa076c129836305de304c1358393052a0b3415080ed059d0a861d0839d0afe24dc2bd8a4c81db076c076808a84d7076c469808b03b60bbc60982fd04a61f0420083ef04c214442f485d704d60a8461042ef83b61f04177825b11a50bbe0ed808b05de03b602f80bf01d90bbe0ed87c101160bf4129836307260b144df8671073a0e8483f8a4d059a311c0d08937055e0e441788b68859f076c3e0808b05fa094c1b18393058a26fc1678901059a311c157839105e2090c0cf81c30f861f5415a42a186c61b14177831d189509ae8d98f490606274a129c74b14ad076e3e082d10d2a0bf41d0839d03b6242c1c7829b05420d8c1ae874f22d24a1c4e189d70afa198c33d82ff1412221429e41db865a1f0416882fd043e022c20083ff07de0fdc01782f10776300444285990b3e4a1c35585e30cc6191c29e836303b60dbc496860702ca094c0bd8bbb04d60bbc1a28e550d9e055c727453d92f2294452589c30ba60acc2b543bb85fa28243e082d103b60eec0a9853c87771f0419682f105a2076c34a81c718360eec33980b9117119ce168821f003e009c043808516e64a1c859816504c219ec2bf867302f6174c72a4673934625c44c789bb056624821ddc26311710cb604583bb0f820b4404582fd0ce6076c0e383630d2a10041ff839f07ee0e7419690b928ae1aac2cc86470e761cb4275860701ea58ea196c7c105a22a5c04582fd0ce60d8c1c7801f005e2114425832d01c9212e3a889b6908b09f417b47c1988a06f43e089af0ce2022c4ec8c01110a167c2bf859912ca27944f382b30342174c295853f0c3e21123e0d287188919ce3a88a3a8b0b068c453438d86ba0b1418c838c85fb022c17e85848c2311fc482407588020ffc152835d00e9161639f873914a50bf604582fd0c2216b433992870f82270433b90b91a3a161450347c18e72022a2c2c8850b321612339c739143516160458739148e27044bb8a4f056617d42c28b71109d184639c8745146d0bf60de8bf1011506f61b8808b05fa2d2c0de8a070b3e30020decb4b0116291c62b85ad143619cc5038c01110a15fc2cc8977149e0ae412681a10a5606f429f86110f8116b600f802f0b5a2a5c45484b787360e7c25b884a86df0dbc7194bdb98862f6a62bc7530eba28da625c3ff005e04b4144812898931a0c1cd839f08b50c8e34286bf06461c02622c2fd0115310e3ae87471475060e3ae8182987311fc4774bdb8e8a27ca5a3c14d168d2e6e1cf839d18892d2e3a9808a968f0e6c7ac8f531d7e07dc79580b51b964e5c7a8490d8d12156a308c84d0c221612425c67d08b520f61d0839b0cf6156a036c06d29263e923eed1d50b511e76b0b8f58843f022c1cd821f0c523d4210fc21f04f51d3e20083f706be2f6a354c39b073a3fac8048fd7107a3bda33ac5d3131d14f61f7801f0142098405345118e962652144c4e10fb909ee1cd8f5884bb243412e426d87360e5210fc39b1886087c354808b0c6a3fca119c39b003e009c1ce953b2a8d087e13d840107de08cc2f1854b169610041f782330bc609ec354851101160e7c13683770512087c887428985120e421bbc39b1991087e200839b07ee0a941548c771aaa08bc10f8c12851310041f785e906360ffc87686ca84db10041f785e904f6144400f802f059e0b141c8833101c508ce13d851104da312c13d86a904660924121897d02ca228a136c27b29fa144413d8333189208cc0dc85e11886171c04583a107ee0e742d482890afa4dac1af95b5168e0abc1bb826d14961cfc521426d8cea1504425878704d90dde4df873f13850a2611981b90bc24e9413d83330a2210041f783a1003e00b41fb802f06c61ae45a3838d05220b3c8de925701d109ee354827b046606e4045839b05121d3c1bb853d064a1a5c17e82430c3e1be42f0899d2b92354a29ec69505120e6c62b827b06ee022c20083ef0a7a178a1bbc2891886022c1cd8d4d1a961be41bb82fc8e9f1aa413d8c2704650a26354827b07360a244c181f31e790a262888289041d1cbe02f83da8513) (ReplayFast.packedGroup 6 0x1be63968c4313c1199e0e386ee88f7092c45142b188fa285ca62847b05610c7e146831f1125160e14688b286af199c2c186a086a70a343ae88b2810b00c4017801f004e230c03f83ff07420e7c1fb8c3f0cc223748a480851e890c7e03f8031003e009c01788c3298a3124460846f11790a3603f8353117a1a0c49088970e2e0fbc00f80a107420e6c1cf828d0666228c18f83570df20e4c15286610dd22c3a37cc2990df22cea1abc07f003e00c4013802f11710c7e490802f07fe01fc18f812d0e2e0fbc00f80a105220a6c1c986f506ad0a361d0839f0722260c46c866105220a3246cc299054a0e2a38bc3ef003e2484050835300fe10041ff83a100620e7c01383f7005e23643b1876f070e071c45e88c311ba225c34180851306198434c8c7722921c5a4c1c3ff005e1afc370812d0fb5236603f81c713061a0c61f88d893471d1439f8a3287030e6c1cf838093070d4c45e492d8d0630fa490c07f06a60e6c1cf88bd0d0612f422d490d87420e7c173825d0d32169434090da91f31cfc3ab8a3a8b4b0e841ce85a50aed0d4e03f83a10062007c1cf8027005e0d4c04588f90d2e1ae448688c3038e1d5c330867911a5243603f88f927e6230435c869707420e7c0e386610cf2242e23888d291f30d4c46cc08b00fe237439f94fd11a50d4e03f8031003e009c017876f0eda0d4a38bc3051b190216042871691731dbc3b689e689a317e4485428d85360e2a119c4cb09a213344aa8b711451021626584cd16e2230203fc28d010a5354119807f125a2362146c233051922761cd839f0d16116a443c5d3143519265218a230b4211c406f8a12859710041f793670bc508ce03f889f010a01fc2b589210c9209241af8b4f1145021646c80ed0e6a0214119857f11a622ac0ba888700fe15ac324835f11562364490840107ee0bc417f88af23660b2a443c085051b01fc44f828d11b1155e1988556846701fc119484b80764c1a2abc40107de17a413642e7926e25cc2c88a4c824b0b9c5fd408580fe0494425867b003e009c04280810b3e155a425c12517fa167c45c4125824a10041f785e31242227479b42b38ba625da092c07f003e10041f785e305660bc4490856b05a2221c17e8771024a0854050958d08020fbc2f1884b113b268c46c484b87fe0fdc27780270062007c0178f8511ba230c38bc4d11139049600f840107de178c49080a30cea04922d2c401003e00b401383f7005e0e740d98b3f0c0515ae44f824d11650ace03f839b003e009c1ce8c11010a0f642cf88d90b32227c45588cb1346233c15986710ad5020e888858a80ff020c03f892118a9020e04188d90e2e06ac4d1425787420e6c486408380fe2364076808308020fbc12b85e30356169239dc3a1073e09d4b35425792420fbc00f8a471242095c1f7801f0426054c050472393060c2c4bf42579242084412b42e790960b9a12bc3ef003e028c092c7231145020e03f81a712420b340eb857f04ae0d7c46c80ed0e6a10041f7801f004e1cec2f185e91742168c4698083024a22ac47c82f1063652ac35a88ae91f30d7c00f802701062ab4107473b859a0d7c39d8bbb07151cee1098a0c8e47346472a47218d2a1a5c3ba471791b203b403f85a5834e24843ba836d0459168652188fd08f2288a2c5c58b0b3b16042c38a4289471adc0d4d5d5266101fe1fb840100fe18242bd892111b2237445388cf01da1ce4502888b10a221b43eb88cb03561dd44698587266222ac13a8689035201d45a741ab8b421cea03fc07f06c606f439184a30eca23640d588b289471a5c03f829b07420e7c1b181bd0e3a198439088d90946229a03fc8d901da01fc3b4876714a115ee1d0839d0e2d01fe46c80ed12421004018801f004e0fdc01788b3114e091403f81ab03b61d9430388cf118617dc7dd85071f8d06ae4538245069603b439a840107420fdc1ce88d30cca0af42d28607035615ec2bf859d0b2e1a84a0a89b68b4b0af433280ed0e6a0da445782f90ffa0df446587f92a0e21b446785870d4101fe45981c701da1a5c1d0801f073e009c38f871b0cc2128c3b284e109b6234c44e88c100fe30440be8083112e036423888bc894722cc12280ed12420ffc1f78031003e009c017877b1186076c33e88cf097e22f42fb84a31f8101fe34b839b004e00bc1ce83d907b616948e1807f09c2136c08246cf835616742bd45a587360e743bd85a507b111f650b86cf08fe11f451946cf91f21b3c4804a0b941623d457488f29417282c5748477141d282e50f847d14152fc65ed8b4b97e22d2c50f8481144d2fc647c890108ea23d25edc3ff073e0fdc1ce846508d204042774b7386ca25fa5b8c39f073a04042364b698ce219944df4b4b88f211dc5194ae988e611bc47c4aad9776459a449c031003e009c017889294a300c400f8027005e279a449c8b3118606344494a478146283659d88a293cf2ba446141bd837a03b44f742fd81da0bf452d4675934a19d44cb49a58bae17545234921924226940e88c10936f15fc076873507420e7446585a70ba615f42f78638934b0e741d089212222233c4d285870b02234c39d88ca934b24841ce83a12222236420083ef0736007c4d282511146028c2f485d7201a005475849a5919e10041cd801f07ee229c30385f7201e00547599323072a41bc4d1c5d31195)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a44359143105628144cf835f07160bc436b85d7130a2d3c18d891c851b280c504873f011607741d0839f06e21dd4146886910d621cc42687d521de0b4c1788305138e09dc35f830913621a1433082a510910c2618289c70d7e0bc450484010062007c01383f7005e0c24183858f130a12ec3058b5d0c12267c4ff857b0bf62802182c2f305ea26c45ad898485a70d3c39f837d049626145ad95031361069e0d482d51406077418287350ec21da450389d90cca0af4350886b10e61f548778353034e0b1c16989b111e20c2c15a435380fe08e412f8259130a267c1878b5483bb0e841ce857f0b0e444450041a783520b5450183050ed2276403f840107420fdc1ce837f00f20d4c88881dd1402069c2c38607133e09142fb8fca86a706a403f837f00f20b5450183050ed2276415e8761140e199439a83a1073e15fc350887321de0d4c1c1854b03aa434c0d389c7133e09143a7438383520b5450183050ec2281c3b489d90cca0af439a857f0d4221ac3ea835304ae4f8c4d843539406199415e857f0d4221c442f835286ff0b5450181a9060a1da44ec82bd0ec2281c332873506fe27d41c1857f0d4221c442f846b06a727fc2e9835288d70b5450181a9060a1d8450386650ed2276415e87350afe1a84435882b07420e7c34390d3138e1ad417c86d70b8e095c48e4383940e19941d0839b073a444450085870d4221a4426838313fe1a1c2ac4383873a0e848888a010fae56dc4cf437f91e211fc501435387420e742bf85a720fe15ec4cf85ef048a18e2182c07f01161d644ec8263059a43b216ac2d514121d940768305140d0b560d482d506a6281c3b5802486a706a40ed8a010bea03b439c81ab0ee227fc4ec85d30cda0d3c9f28889103a31e20d4c9670352280c1a98a0701da1cd43b8876513b2282415c824d069e0dfc2d28a010bea16240d093e52a36222a1bfc1a914060d4c50380ed0ee227643b28a09069e1acc4b3824d05721cd41bf8b6b0fea450c50283bf133e17d43e08a0086ff259c1a98a070352280c076877113b21d94504834f06fe26c417894d286ff0ae4338830b21c62daa1a9c1a91406007c01792470ed616b4b1280e88353259c34e85910c4606a404580ed0e7e281c5048681038e30fa0d4c9670d3a1cd40d489d90ede1da45038a090cca4cfc359886910d6450c4158a0506a6267a1abc35b09a653a21a9c35f00fe096c5038031003e009c01783530dae171c2eb80bd130a026c1ab858f0d0e4f9c4fa435787420e6c2a985af045a15bc118435380fe007c01382f122ce021c05f41a98e6a259c160859107420e7c12681c70352281c340876114120d3c146887321de0df41ab8adf0cc21b841a9825713610d5e20083f70d3231dcb238d8f0bea28021a9c2f10d020bcc18389c7130a17845bb428d8d4219a41c089f483530dc4160869d07420e7c366933f0e421dd443588730faa43bc3e189c70d8a434c39d8687136227d4185837e810b0e6c1cf86870705020e2bf83a1073a19343408083121901fe042808b051a01fc45981a90eb2234c182c679187e0a44a61425187420e7436741a9810a022c14688b30e8e2372042c08500fe0e841cf87350ed61d842c182510abe0d4c15e81a904ea1a1423584a311ba0c141a7847b06fa0bc425e8adf0cc21ac41df888b10da0d5c4dd44bd853253fa251c55f07420e6c2bf85590b1511ee3fa91430ff221b42c1834f06a60af412887350d4218f42fa83be88d706a42c1807f051a12f20d4c08500fe1d8446e835304a2157c2c1808500fe1d8439a834f08d611ec49086b711560c142c381a888d70d4c128873508d622ac251888b10da161c99844a38b060d3c1a982bd04a2157c042807f0ec21cd418288af0b0e0efc998895d0c8221a4183884d1146158c305858488d7160c1a7835304a2157c042807f0ed61cd445582bd07420e6c179895d0afe4f742c54353810a01fc3b588d284a3021403f876b04a2234a18fc2750d0a1982128c353063e233c23582510b06021403f87610e6a2374455889f069e4cc44478871060e30a43e388a30c161aac453425188d6128c34c8583010a01fc3b0873508020e841cf83f70af6165c30481c70dde094445588cb11460c1c5ac42518b0601fc305825118523ca2251c583010a01fc3b08735051a15ac23d857b1242237445585ef0692128a25ec56b16b611ea235c08500fe1d842c186990d0a0e841cf82750cc21afc39686b10e6a0e7425e88692286237432283bf08d6229a38bc0e101be237a25ec07f0d321a141d0839f04ea19843708583057a1cd41cd86a10cd22c3c45e431f810a01fc3b0831e86a7021403f87610afe0c7e2d288ce810b0a344598031003e009c01788c306a60c7c03f8717097a22f41d0839f01161bb437089f11156021417988af04ee198434d869512162302042c07f063e1b8437686f501091c5e18f807f07fe0fbc44b84c10d061c5c04586f50dc227c44558309010b071c0424a0d860e26024f8c07f063e1b8437683a1073e09d4330869b0d2a2d2c1ff83ef01ae27c24f3cbdb1892282a4ddc257119526de1d0839d0c8a0efc4cd85ef0bea41f44de498385e621847a08f490fea184c8e3492180fe22bc3058afa918f0b7476a48b98baa26ea449c9d705ea2662396c34f0692275a0c1c183173e278238bc353118d) (ReplayFast.packedGroup 6 0xe0a19ac07f073a3cfc7a48f410a7618b472380b51e5107760d581c32c060e841cf8666835706ac03f801d00fa098c05f41ab80fe068c19a81ab04720e443b681c30522007405f807f00f62fc20d5c1a3066a01fc0e18291003a10041d083f7073a071c0d5839111b21db456f80bf06760e2c14a837d1e5a09740738d3f014906ae0e182910356022ca7e81dc835701fc0e3801d07360e74a3381aa88db370449f8e1485ab22e44bf41ab87ee0a440e183ff03561db403f95df0346070c00e83ff005e02e403d82d5025e2dc45a542d580fe01ec3b6833502b61b8437682d522d10cee03f807b03060ffc1cf83f7073a0a8c1b084ef08da2d2a11bc90f048624420d1c01d003e00bc11b834b064a1a5407181a30dc24a1a192c1c3003a0d2c1488bf085ab1a6c5a54237803a01fc1cd839d0616070c14889e68387007400f802f06960e040728237096a070c13a807f01360c9414c82d4864b12d40e1828d867253fa11bc4b52c4a070c148807f01160dfc19241c3805e070c00e834b003e0e0407241c3896a00741a580e129f21dbc3b584a729f21dac3b78735096a1a1407084bb00fe0cec00e834b05220e6c1cf839d0aa62ddc38386b107b20f6c290857f00fa070c05e823708d20a5c868423787fe0fdc279833b29fe051c8a041c38996017c396807f07fe0e7411c80b504ca056caa5811502da51e40e1888b0fd61c4c4eb889322a1070e43687c50ad60ae40e1819d04ae08dc2f7828d0dfe19222b5c97517e625a22a9c27508020fbc56f85e705324d9a29fc24704762672266c26524ee0bea25ac36d097600741a5801f005e312407444a793b630e44f544a380fe0e6c1ce83d907b601f42d4447b8e2a266a235c07b01c50e0e34a867922d10dfe199944a85f70bec4e28a0d13590df61d0839b2bad0db600e801f005e0c261a580e2852300741cd839d061224b414f829122660d2ca61865f096a2d2a1a9c39d1a010d2e03f831f87360e741854309803a01fc1cd839d06120c2e03d83da86131a5c35c81a305ed0c1e600801c860b0ffc1fb871b09d10bd64b6896b099e24ca16ac3a1073e2b7c377821681af0b544f780d7135d0b5616a89c1060e265a16ac30f0e450b4e8798f40859b0534b3c42c3849a309a15ec2dd13010ace14d8074851b295c4f5899513a61cb417a83bf228a255a13ec3ff073e0fdc1ce95c484b30a543c440f981f2294a11ac14902e107764d188f914ad060e0c187790115076e4ba817512c106ae5ed84e883530acc4b841a7872606f20d1c3a1073e0c7a0c6c39b073e56ba07cc5d71329035e13e83130e45020e33282bd29521a82018c681187d007600e89d9034e27ec03f840107ee1d7404580830ef200c4126824512ce267c0ed8603046a06144a24031834e27ec00e89d90eba022c04187770ef219e4504834f2c060e841cf81c715be1bbc33086b10d7e271c4c189b10062007c013802f031606342c780d711e1020e00e81a713f627643ae808b2c0610041f783a10062007c1cf8027005e020c503877b038e03e40d185c70bc606ac33d896721a6198415c89c70d620be43a787f710561b5c5b686db0ce227d425389b101c2163a0d1c01d034e27ec4ec875d0116020c3bd883d01f2020c00e81a713f627643ae808b0ef6281c1d0839f073a27fc2e9866d0346259c15c858d0352280483f899f06961ff44e390d30d4602920d4c9ff12ce163429581a10a7d068e0418a070ba603e40e3801d034e27ec4ec875d01161decb01807f03b628042c081a304b2267c3eb85f7109a216431c41a387420e7c1ce8fb91f923ebc351866122561c6c7e240f98106071c00e81a713f627643ae808b0ef6580c1d0839f047209341228967133e0db48c287190cc219f45fc89f48107071c00e89d9034e27ec3ae808b0ebe280cb0183a1073e30fc56f86ef0d0a020c4d882cd266221cc87782f315ca218200ec1a713f600740d181c701f1068e50481a9003a069c4fd874501161db450182d303460a6c8b3848111e1068e00e8a09034e27ec3a2808b0eda280c20083f7051a0b0c4cf86090bf2090c11f8967130a07742bd8b5b140226c40d1933110d221348a185630c821912161c01d0352069c4fd874501160b4c3b682c285a701fc1f7801f066a0ccc05380bc851b007450481a713f606a414682d307420e742f785f520fa2802169c74501161db420083a1073e0fdc16186ef18ee34da161c07f170230d2146c01d1412069c4fd874501161db41fb81a908020e841cd899f0c1217e469b8fbb15be3f349a0828d0af6575c2d3428d873657da0d4c01d00fe096c130899f130a577c0f089c681f31d8c61f808b0cf21d5c501401d80fe281c146801d04b60b4a00eca0701da0a343b381a713f630d40d48a0701da0a343b38a0306c603e4161801d180629dc4d842d3933e03b403f8261070e26140f082cda366271a0d4ca0701da0a343b381a703510b0e03f826300f202fa146c1a707fe0fdc5ed84e913ee0a345008a0913f6133420083f70c0617d428c9046851b28244fd8bdb13ee13341ff83f709d2281c20083ef035216942c989ff0bc6174c28c9044835330dc4fd41a783520b5450181a7051a0af416182b713b223c44d880df003a27d407c847113ed0a365018a090e7e022c0ee807f051a2764131876f059a281c33286b30d42)) (q (ReplayFast.packedGroup 6 0x2e6c1a581e0833f41145f7901c81070e840418687073e067c869839b060e15fc0458063037a0e7400e834b07b6168c2cf859500be1dec5cd81a1046606ac12e89748467018c61841ab849a21120d0c08b03c1067e183808b00c606f40d5877481e309344ed40838116018c0de8721060e0e841cf801d0b46167c2ca877b0eea0d2c5cd8693033e1a2439d90d30d621c6c129808313d625d44808a2713a6293415c80f104de1f0c1a481a10ab9020e12b85c7060e022c00e85a30afe018c0de8735046625944b182f9010508ce33282570b8e022c183857f00c606f439a833f10d620ac36a84a10a41067e017801d0696007c074412580c6022c09240ed88020e84195835080c7022c0cf801d00c6007c017823706120fbc200808b00c609f434385e3033e08dc11980ed04ee1dcc1b1844300fe04c489b82610cea0a44131825b2c463d248d9868c85230a440a98e5485230e748b3829122662d2a130c07f04c20cc4a30427d8116018c0cf823301da09dc3b9869707fe0fbc1cd839f073a116c26280d9038e45a438d8465169509de11980ed033e018c045840107fe0fbc1cd839f0d2a19f43b382b308b613140ab814b038e45f48b44233833e018c045840107fe0fdc51b827714a60b4400e8a9718c61d9c5278bdb14b613a430182330bea3e1a13bc08b033e28dc1cf839d04fa28a4a2b827684fb067c0458475146d09de240890484b30e7c1ce84e708c908de1ff83ef03830384262889c833f018c045839f073a194400e834b033e22740e08a53120a11e45148b9b08ca147c17e41c180c6194400e819f113a1284045868b05660e6c1ce807f07b20f6c03e857f073e03b43b4851f08ca070452b8975144e0964444888b1056214411b863f0cda290c2ca8a4d0bea06842b1423781da1da452b86b30e6a0b1413a82370db20bc49b3425981da1cd403f801f04b10706031801d073e0e740cf889d01da147c232839b00fe0f6c03e834b03820976620896a838319940318651003a0e7c1ce819f113a03b428f84650ed21cd4250868b04ea022c1cd807f07b20f6c02f807d0afe0d2c160933f10d221c443591430f8e20ac11b8595038211e438b890711fe14a41ab8b4d11d6238c11c8319235d070651281a10381067e04580630ca200741cd839d00fe0f6c03e834b04ba03b45b487350ed2067c4e188e912c226fc359889b08f221a44da91431e6a26dc1ad893a833f022c0318651003a0e6c1ce807f07b20f6c02f807d04ba03b43b4857f04fa0c4c13b823904b609844be899512b6067c442427d81da1cd45b4834b04fa295c48086b3056a1e1c44186d70db2174c250818d148509f6076873507360e741ec857f02e909de04580630ca200741cd839d07b20974076873516d215fc18a831304ee0adca27427780fe24acb3a899484bb0e6c1ce807f07b20f6c03e857f069619441cf8a53120a27044a384790cd628a45cd846908ca0bf452d82970546132c39a87151352096c0ba82f1071509665028357134e254412d8171017a2d3ca5a423785660b1417e873500fe10041ff93a522d21ac436586d5063219d4130838a83c328a45298479120905664438a12820b174c47e406382b2018c04581a7046e041407641a7869600720acc063011601fc00f802f0ece03b40d3825b04c226a44cb8159250e03ac18e81e113a9069e3b382d106c6069a129c08b046f14fc529415986c60b443b3838e820b1da423e41038206286c49784a5146d040eac48925123d01d603f840107de09842f4406387360e7400e83d904ba01fc04582fd0ee200741a5838300c602f403a810301360bea081c34b05fa1dc42a94075803a018c1a5807506be03be00f802f01d209dc8ba407581160bf412e8771003a01fc03180bf00fa02f41c1857f0e6a01d404d890f126224bc488823708dd01d6045825d003a01fc19a8063017e01f405e857f06960fbc00f80a700ea148413b82fd0676132c20083f70c121dc41d0839d04b23d242be84a307160a5c15782c504fa040c1a8836504a6198c23d89c280eb0fbc00f80a705fa10041fb86091ade0d2c3b883a1073e0e7428f8159029e46bc23288d904b23d242be84a3020a0d7403a83650d12270407789ac820b00bc0138105218e57441b288e9136611cc4da4063866a15fc12e807f01160bf43b8801d06960e6c1ce825b04c2154c031851f07b602d400a8e991d1a44ac755455381f214fc2eb898908fe239a29fc6111435018e00e839b073a01fc20083f70c12018ca33857f073a00547518e991d1a129ea5089e280c701fc1ce90512066418ca7588db00c63adc05a8e2888df21742fc8638870700741a5801f005e04c4072433b85460d8413e433580fe022c00e834b08020fbc00f802f0bc617a42a5826105662d3c074431f86a6007212ec01d00fe0c7c12e42fb9256237c23f891e84bb097423e4291852e464212ec08b003e00bc074869508020ffc13a867f22d21b2c18c825c84ef007c01790d884bb007c017901e84970e841ce858b222209720eec39f073a0ac450b847d146611bca2b8a2683872784126896c8357167c00e41a3a36a14fc125896481170a440e181ab03461be404541a383860a4400e807f06a601ec0d186f113cd068e0e182910356060c13b801d06a607740d194d3026201fc19a82fb0136085a13bc2770d7e) (q (ReplayFast.packedGroup 6 0xe6c7ac81fb01af018c10f83a107360e7c67b8f3d19f21bba018c1f108020fbc01885e90062018c10f86df03e20e6c1cf9371011633e4887403183e200c41cd837d1796095c07882f101ae2c9434640f181e207c4031839b01f23d62078c063043e1cd41cd8b531382175c7ac4031803a01fc01885a307b900c6018820500c6087c39a80f104ae076a078c37d12ee0c4c12b8960806308140f8801d00c6087c20083ef073617a401885a31a96353456f403188020fbc0f885e90116157c031821f08020e6c1fb803115be180c0788978840b07c410282338afe4dc2102c57f04d9070e09f8205012d06f65b19094835300dc0d3c1411845068626888a91355067e3709168830b059c2f8412580c6087c1cf83f7073a119423481010e36456a082c105120903c62fa8d548117018c1bb4083949e17dc4d4406380c601fc18f807d0039018e0d38063011606f4078877703520c1c0d086a307de100404185e30e420e7c1ce8d6f22d21c6c2328a0b0742022c03181bd060e0684351839f01e21ddc86981a907de100404185e30e420ffc1cd802d07ee116c5d7932d024a3d22078c18503520c1c0458063037a068435183ef0802020c2f1839b073e0fdc1ce84f50eca03c4221845b0a3e00742cc8603108e067c21a88231042200c84793fb0751067e1ce819e81e3069c0458063037a06843b281c3060e100404183f701e223c4482890711fa23cc2cc86b30cde1114301823711fd03c60458063037a06843b284f5038606140d483070afe0fbc20080830bc61cd41fb839d0466286c07889db143a1acc1a7801d0b32180c50a85f50c7601cc819423388e609720e1c185073a24cc0e1947912d608cc4b4801d069611cc472423380c606840e18965034e12dc4728187121d070e0458977010625c433681851266018c4b281a9060e06f40d086a307de10042f1873507fe0e841cd839f003a1ddc2cc90d304b225cc4b1896b0d2214ac13786b505f23d24464887f0c8610dc4b48d8508b506160d483070116018c0de81a10d460fbc20080830bc61c841ff83a107360e7c01683f7073a057411982530eee434c13b8465038606144bb896305ea25a417c8d8b08b64cb47a441c3849a094c03189e1034e11dc4774185849a09dc129823303520c1c0458063037a068435183ef0802020c2f183ff07360e7c0c2824701e2070c898845b099e13140aa8eaa830b0ae41d0808b00c606f418381a10d460e7c129877721a606a43908735038e45a4358827d05160be40c2874f0cda54120c2c083030a28ba145c08b030a28da13ec18513950936183808b00c606f40d0839f073a09dc23283a10d46094c3bb90d301062774514896b14462724126834d05721ff213bc063011606f4129877702ba0c1c0d086a30e420ffc1cf83f7073a13ac130c71b08d20a7c8b44253846606a4183808b00c606f40d086a30afe0fbc20080830bc61c8439a839b073e0e743b2801d0b320d2c1a98d6f00be45a412986b106b6098423284cb0a3e1c4c22d888b12d203c44ed8a150f8a0ae45a6426180c6098400e834b13ba060447a42618116018c0de81a10eca0ffc1fb815d08ba13cc27a81a9060e0fbc20080830bc60e7400e85990696180c12984d3205641ac82285f927ae5932129c06313e6060448342338466094c12ec08b00c606f40d0876509ea06a41f784010106178c1cf839d088e0974232851f204a40f4a9c964c84bb112c222844703520684183857f0106022c03181bd0e6a28a45118a2b0d1e1acc00e86d50b3221fc51285f50515094e221815d03520c1c0458063037a068435183ef0802020c2f1872107fe0e841cf802f0eee12fc869812f088e360478991690e36058482b4233888e10dc221815d03520c1c0458063037a068435183ef0802020c2f1872107ee08cc3b2801d0b320d2c3018d6f22d21ac4239844b11ca23fc48388fd046f17d46918838846711740d4808b07de100404185e307fe0fdc1ce84bf09d6409422f90568353069c045830700c606f40d086a30e4201fc1cd839f07ee0e740d4846508d20a7c08091690e361ddc8ad845b003a0d4c1198227016a2f4411b8447110d08de041806313ca23f40c0894c846701fc041808b0cea0e7c1ce830700c606f40d081a908d21a8c390829f22d2119438d83f7003a0d4c1cd810122b6116c05e809b0189078612a9562835307840d4808300c6174c4f241a983c206a40458063037a0c1c0d086a301060e841cf8233069e0d242e98a4b21a6273a0d4c083011606a2119c08303c2041412683070116018c0de81a10d4615fc39080830e6a10041cd839f07ee0e740e391690d62174c511847708e600745178a13074e16643b2845b100a28fc3018a4b0a3e209431d8847086907860458063034227bc4828a2908ee11cc51b8a1b030e12dc49741a18106022c03181bd003a1dec3ba834b173616840d085d3060e020c2d4855f03c208cc11b801d0116018c0de877b0eea2e6c1a58bf524b2504211bc30703c208cc04185a90abe022c03181bd0ef613d41f784010bc600047b9841b2c9a4e0c1404233803a022c03181bd0ef61dd45cd834b09ea0fbc20080830bc601fc1ce901d1bfe10849fe88231042200c847823317ea0ea449c80011d1a02bc05a82451f5d07861ce801d07361cba0d0c08b00c606f43ba801d0ef6) (ReplayFast.packedGroup 6 0xba018c01f0d2a018c10f839f073a11941308bda805f009c00f8695003a018c10f840107de0e6c1ce859f0d46178c8b483051eb23d3c7aa845f005b28a42e98a22804f018c1cd8cf7003e0074031821f0ed61d7c5ed869500fe0e6c1ce819f0616282a00fc01d08020fbc1cd839d00fa0c9400f85e30b2a0f6200fc325003e018c10f877b006200741a588ff149a007c1928063043e1dd45cd84791449007e03e8063043e007c3b786f1005a1a64013402d80c6087c00f876300fa1bc43b7807f005a096c0d08125046e2b7a016c063043e007c03e86f30de21dbc46c8027824a2b7a00fc07d003a01fc20083ef00ea020c2f1808501ae03b400f825905cd007e04183ef080201f4031821f0bc6021406b83630d2e01d41d0801f005a009c017839d0aee2cfc38c829d22d2094c077836c81db020c1f7840100fa018c10f85e3010a035c1b187690d2e01d41ff83a107360e746a580ed0aee1c648b48253097e3ff408180ef8aae459c07740ed80fa020c042836300ea00c41d0839f149e26f407682f105fe459c4e890d304a603ba076c031149a018c10f873500fa02144de933110d61f5415b8a4f0cca09fa06bc07d0b8e00c400e8063043e1cd41d0839f0afe152c2ca90d3149a293c4de89d10d6a0bfca554083803a0d2c03e8083010b0b1420083ef0bd20cac165408380fa018c10f840107de007c01782f70bc61dcc04280e280fb00c400e807d01da020c2d18251132228fc2ea80f8810703b403e8031003a020c2ca899101f2175c1be8a4e810701f4031839b010619d47ac408380c60e6c7ac807d01da4e94031821f07420e7c06b82750d0a518c37790d101060b241c081db11ce262423f899481af01f407693a50b5203c42bf8063043e1cd41cd839d05aa3d3c06b8cf702e645a435886bf0dc23d4c0ed89951332260499882db10d2450c3899221077d05ce03e80d705e20b54076857f0d0605cc266807d00c6087c3b781db056226520b9c063043e1cd403f839b1e5608144ca895b13124cc412182c310d625f45c087d516ca239a078c063043e0e841cd839d0ec641fc0d182651e5503b6136824b014903a65f78f5480fb00741cd839d07b603a40f8806300fe0e6c1ce807d013603b473c841b01e2203c412941a81e303a403f807d01360e74031839b03e203b473c8031282103b60988bb280fb007403f807b169201f4074c0631721020e13a8063043e060c3bd407d81f2095c00e807f07360e7425183db0d32020c05a803100fa13d4074841b15c503a6031839b073a18b47cd40838106018c1cd839d1e9d020e0f880310836020c140880f104a10d427a807c8107000420d806307360e7403e84f511ee345203ec27507fe0fbc0ee819f038101861cd839d00c63fa410f807f080202d47d28bef0c42401c2889012806300c4030855f003a095c2514031806210041f785e900c603c41cd8f3d00c20fbc20080310bc601f439d8063043e03c416582c50eea1c6c1d08689073e434c3bd95ab00fe00c4031821f00c203c416582c50ef60e841f784010bc61a241cf877521a606340d5809b00fa1cec38d8719003a13d41648293052e0e6c2ac85a304660e740b980e904aa0f6c354805f010503a60188063043e1dec3ba8b9b00fe030402f80e9186200c407682f9030224120d5c917122a0be4497418d80c20fbc20080310bc601f439d8063043e03c416582c50eea1c6c38c83a10d120e7c869801d00fe1dec27a8293052a0e6c2ac85a304660ffc017839d026204b41ed805f0d52020c12a822e81e301841f7840100c6087c00f8673066e59e405e807e81db00c42af89d50356258a041c5f70062157c4af808303562672074c0310abe25544a181ab126501f61f784010bc61a24031821f05321c8407682ca8063018413a8063043e00c437984bd15bd00c603082750d0a30fc07880310abe018c200839b07ee0974301900d202601f412b8b5b0b5101f62fa899880c303c40188063043e01fc1d0839b073e0db403e80e91a9e354403086ef0136051c7a48ef5219a0af2074c07d096a157c031821f00fe10041cd83f70de21bac379812515be30fc63b8d552c0603a40d041258736091a074c25b11b101f603f836d04ee026c030801d003e00bc12683ef0802178c042807f0136018c10f877b00ea0cc4107406186da04c407880310abe0074031807f0736007c0178d4f1aa20974740900d00fa16a40308df500f603a43438085031a45a40928b4a80c3157c078839b00c60974806803106da04c403e85a9073a3fa41d0801f005e013401b8d610f2e1e3c030810701d21a1c2ad407d87360e740318fe9003a01fc0dc807d1bea013401b88531ac109de078803100c6087c39a899512fe265c3358add04ba4cc40ba887105e21c8c5b9884104ee445c4c7427787362f2c592425d873615fc1ca859c846715fc00e807f046624dc12f825980fa0762129c40107de1a0c34385e281e303c42e3801d07420e6c00f802f0ab6095c343824d869603a2078c55f01e1060e3428c3f0305067e031821f07360e7c341819f08b5091e32f81dc846f018c200839b07ee2022078c4a3003900c60f8803115ce03c44d280f8840b018c1cd8f2b04023cf20edc063073607ec79e81f107de007c031839b0f3a029c03f8311168d03e6031827a81e300c40f88ae700c6)))) (q (q (ReplayFast.packedGroup 6 0x2fbca6884331cf903d672480a50182144c2de853d0fa60c5417886f306720c9c199833d0a4e2b0c5668ac714ea061c1a4817d14be2a2c07a89df09e22bac4478a9a862b083c29e4311862a0cac20a8cad17de24fc188432b8b7a106c9589389104232b45f794d108663e8218ecd4302be1e943dd948c862b029404685130b7a106c9c4882322ba0c74022854d0a7a1f4c26a83b7041a1b3424284870886505c9bf81431e890bde0de83071c9e0bdc18a8519082a4ac47cf8ac91fa60cac5f78ee305a23fea17bc08d00d60bdc7fe8d7f03b2526c1f08045173214642908be885ef10542de8f530fa6153429e86cd1a1207c41068dd11e623d0c085851906ea0bdc76282d10a423de44d0845f189e464c58542f7826a45840cb87f10f7906f618382f7037a0d2a0edc14326fe1b343e941bd83b606f495880a4837b106c9c48821211e06f20edc0a508364e24411915d0a26076c79580450a9a0edc221870915b63aea0edc41b271220a43df882322ba144c18c80450a9a0edc2218709069a36d40ed82cd1b91076e3848db5028652340ed84ac869b106c9c48513104a206c3c788211016042ca3b80650906157c0dc93b0867f2b6c766430788360cfc2de834d29d62084405830727ea0004184c92706110c1e564841529d6208440588231006457428985bd08364fd42238001074e1c24493830702863d141688ebc869b0d3419f434f80a64ddca6884331d3d0d36a2488210b7a014c9bb94d108663de219fc33f15920d2a141c0c5055a0444141433f85ee0cfc1a5ce570c42391219fd4eb1046200c8ae8cad1e52050c20a8513088e4d5c8cc83a70e122f0479984850a6e3aec79d93b925fa150c9aa433b8a325284b2642fb85f6416219bc3751ee10cd68e78dd0866310cc63b90ab05610cae5df8ffb05a23bc46a1815f17710c96366937e863f24fc768431d883653ac41188210f5a423c56d8fdd1d7d0c663108f5a862b3ef4029937720aa079c31a906086233f0c1688eda8617014c9bb8309a9a210cc72843078a6e0e94b2b8ee8860b050c09b8db685fb1584a6b91a685f705740af93bb1e290bde7bf86211e610b8e171894a85eb082437393e085cf278c2198c2485c31b4c17042db8e3e149c87c401d803a238207ec01d01f9069600e81a481e7007407942d5803a0f12168c01d259d0b3e00e8b7c859700748f842c7803a4a52161c01d0bf9034e00e80d28583007494e42bd803a1aea15cc01d27b50ade00e86bc856b007497d42b3803a428a158c01d081100ce00e8032855f1c7c29042a3a92e1e82148c6fd05210a6624c930a8523106c14881f12262240c646844309ea594a148cd071046593427a83e685171e543e587e6850f16f4b28427f8fb6471213ed3130c0d09ee40383a684ef2c1c93a4275843a003a139c2d925f909c6223941284db114c2a78d0884c31e4410283e084bb1c7cae1412385421302007c2dd091605a495687a10f5a1f2c007812284b346cc3024257a2e220820f3c5bd0a21019e03393fc801f003c0f34253a4924872128c7b127f1093636482ec8497121c27c84ae848f18940524205a176481c9e087910b2a0954b0982048467013424687f30a3e08cc9264237840e2a1a119c15d08ba02b489493f6845f1a64b09421f840e0c42102c2072752104c0aa90bb240e1e4422a82550a9e151c2ca8605040a472426386b90ec21c02102c4c12792477ca1c91c883c3082c29e41dd809a423c4059441249651da078c4f501e1076e0ae84852771070624693c4835702fc85d41a38f2211540aa92070bba0b3a0d0c21b0e3e484a0cfc6330149063601b81f52735060e38f8ba2830318640524173828a474a0acc7e90bc904a605c8a64824b00740639682820b17fc399410384e209cc3be40f989ea01ac37885490aa23f8420891c9231903c6378841107ce07c4af68c8d08062202077d23d227903b634391a881af05549e084930105022e2219488810b1cd42924083818e010c97e8129265205dc59680f525560a1c071407f8e7a1d0c579407d80a6109c976800325ad01d600e814b0926031c99b932922aa104c02192fb098a137c9a940638822545496540618c320052018c2c726cd00be1cc848723c100b60998027a4d2350a00fc5892821007600f801d00c6087c20083ef07360e7c1fb839d004e00bc3b283d90b3e16642f186030062132c232802d1fd2404c22f8a250bea28aa016c03100c6087c00f802f08021d941fb801d07360e741ec85990c0600b422f96351fd500c6031821f003e00bc200876507ee00741cd839d07b2166430186a3073e0184018845b0a3e40243098ff0806300c400f801d07360e741ec859f004e0d2c030810508e60562030c063043e007c01784010eca0fdc00e839b073a0f642cc860307de009c2cf85e309ea3fa48098ff5084a13449eb84348063018c10f801f005e10043b283f7003a0e6c1ce83d90b32180c1f780270b3e178c1a984f5005a3fa480390131fea109428f8061086a3ffc7408823104205043ca880b2af2024a016c063043e007c01784010eca0fdc00e839b073a01fc1ec85990c061a8c2cf80270d2a0ffc1cf8675005a51e4232846922b60a7c15391690d9607840d08feb1fee4004a9c89e2805b007c00e839b073a0f642cf8027005900be00f8063043e0c1c35180310116) (q (ReplayFast.packedGroup 6 0x1e84212c7ad0f96047a1a6c34b069a3cda1bbc377081302441dc84018c4a01321bbc34d0696028c85d8377016a307476e437786960ddc051411f82be0b7409a811e87bb068c79543b382aa010c5338c930346376a1a6c3dd033d0d2e051815507720244026804314ce0234319805326ee186479982cf1e710cfe1678fa082b318d471640a3881218941a6840902b2028c1ee8043011a1054564833f14ce17b40a383b91ea62c2403586191d8a350c3d087ad1e86343c7bf8b1d2b463de219fc15907ce102219dc6331f3d0a0649f8ef482b310241a580a307ba102419d80530c3201ac20a8043011a0ee40ac8a67028e4ddc49f828119ae0cfc7638b1d16110566319861900d6105404683b91e5633c479c8b09163a0eca051c1590802028a0acc0910772056402685ed07ce10062008409069718941a5440987ba0292200c15906770ee4048804d0bda106c9c488211016014c54e893f26ee527c0ae86330c5e0cec79d81e71e650ffe3128f3687ef18cc6e343ef83ce0e8438143e98086299c05f940487cf18cc79843dd81220ee42bf804c878b079c7ae43bf88660e840be87030ace4d0a1d9d12b1e650e8621983a0874f125c15843a58c2618b479c423b847630ba1d0c4970b8a0ac21cfc6131d490d6e2548e7286773b7c9dd8fc6819302fcb204073a0c618847df404d809a0324039420585560a940b7914c80e71464a248821211e01cc6a1815d037b455471740c9809a0cec064835a834702340d140c9837a0324265806b014a0e7c102808d059e01ac1cd83d7231e18b4678439faa2e20848478d4326b60c560ae8314819306f4064439d843e52ba1cdc0bf07d103260468433059e01ac064426d8b6605549e08455240e29ac0f89244819302947ac8d2104da33a42268045091a05549e094af01925674acc41bd837a0d6a1b6c7ad0f96047a1adc05326ee1464039815f01ae3b1a0dec0a500d60db41ad83a3083642ec9e0838f016a081c27a83db00ea01ccb2681bd02be36d21adc05326ee0e3c27a862d00e605740af835a86db02341678a6d06d90e3e219848d2292104c04682b90b8a055422793c8870716f49364381816a514a1bed38d288d0dde02993771c3a1464246807302ba057c9dc8dc086db3cdc28c91cf00e6375c0af80b52c0d0d460528f5b2562376219dc33b06a10d6e1b28eba86a3013402993771f0e1464246807302ba057c9dc8ecc86630cdc79d83791e5106862ef88fa829b14742838f88809b01340a6833106a20d6c0298ca11c5e2fbc4f18e51104210cc24c908f101643e484a94110342149a1adc331009a05340c343538c5a55a216dc2db09e50d46026814d1c9d0cc6026814d1ca9061e3098e56829b061c051834d029a24fc20780a507ae51ec1a9862d1ad2014c207851300d616e4198833506ae2afc6788f33277a184c1a88f38866b16e40fd833486af261c7944353811218b475d4333a40220b20a6c34d0146061c316805319420d4c7958ebf029a261c1ab83331ea90d5e0298ca11d7e05344c381430da602d424c835686a7014c650851329d601cc9bb882302ba45741ad8365029a0d4a1b2d3bb1e650d6e75d80b52cba0d4e1a9898686af051c063933714f9053605a814c86a7111c739435186a2057454e43518a8e01ac15984330b8a453407692e8869f051c15194e0869b0d2c051414d840e05342ec434b80a6144c0399377127e0d260ae831086573d24151c451232e4772051c0a3030d07760418e6c83b704d47a240a383b618b4798805326ee3de405a803d0c263dfc3148f810a220fcc051945303e2081c0988f4303ba52b476241dd9a86057c15141db80a64ddc82b94491042423c6a181db26b5061e0ac818703ba0caa19cc82308862f5c2ed43358da601142078d690766110c29b91191ce50cce9ff931b29050cc620d8399090e4da49ff432b9b96375c0298ca11b6a18b46e38abf130e16e472d8a9d02ba03d20eec05314224e5c9bb815d0622184c02994eb104228440ae882326ee4e5c20d839903ba0574192d3b9090a4d1a0eec41b10164fdc22e8ecd1d8e10cc0ee8d3929a10c5675f93bb1ea90c4676593bb1f090c2e3699156860f051c15ac0c726520ad217bc4430e11076e94d8f12830f014c20d83991ba23df49bb8f790c263dfc21995171042202c0ee94d127ee1c7c2d9845d0a4e4eba0acc33500a64ddc49f8a9d02ba473c07acdd3277636d2026c0f502b201342f694eb1042061c2de830a830f17b4183404d82b203d40c381db1b5a0134a758821094e3acc2de937729a210cc75441db81ea05640c3841b05ee0c1c2de83111b4610342a6853d247208240ed8da0862316f402694eb10420c264058308860f53ac410908f265e395a17bc0f502b2061c20d83a329d60f6c0de8d9c830f0294105841b030e0a04022854d1cda0edc2f2813108860c920c3c41b074653ac1ed8187037b20943c7804d00724a2c0de4281927e2b6c75f4187927e2b6c6da415981ea05642f68053030e0cec75241bd90462084401880b0756475c140415981ea393c05281bd00d6082c7a98d0f008a153492a8159076d06f68e7851900e6057c56d8dbc830f16f41a7937710423a7cb2681e70a3a3a9a0bec433057a0cc207ac307037a0bdc18880f502fa4ac42068bef127e3aa41688e3c82fb106c9c488210b7a) (ReplayFast.packedGroup 6 0xc262a585430b7a0c2404684151592082c1f48adb24be4f841f7c1310a6e1b3434083ef004e154c3d0915d10064a5c1d580391c0d154e029802725b6350c783430980a6009c6d3803906121e2c40090828a97150c01385ed1c990c2602983088a87007c29fc0271e5d14ae0af82528a23103492f401f804e007c81d802700a6109c43e87a3101e249c81c81e70a21007e00f80a4863b009c761850f0639007e00f852b047213242068053084e009c43e926b0f4604ec4078ec3240614ee1688f6e8a57029411c8027003e1324294d2811ea1007e0138ac9003e3d0228bc0271ea1007e0f98375003d1446318904089e7050498a44f1aa421356a38849f0c961562269c08f018e00ca264c0271d2e39840138053084e21f43d1880f24063a540f384c8803f014c213887d049e1e8c407801e89a30f6455244cfa0b6181a266c08f26420ac2264c6311d3912de25b8dce897b10546848ee90d060af438144b783763cba25ac1f31f65036e06d8e24895b184c6f244a98c3218bc71644a78c264002252c6251f45128e30c8fda8903051479442df82ae0b7a23ec63320b911ee319905e88ef07e4b0f44758c662e9a237c1f52c3d11a63098e8288cb1044a8a445b96424b2a225c4472855106e72e86331cfd0e9e27c961087071224ade40a38c4a3aca026c5c1074d009e051804d004e0e0c3128e548707009c051844b070510263178e5887ff18cc7224383804e013405186191cad0b9e30c8db085b7145ca6042598fe607040ae845d1ca64d6a0f1c6251cd1009e9d5841b0732009c16d82e703c6507c09d848904ae3d5428589e3081a208c40a879503e2025a0f1c2e705b6078c2de802713c644ac4108ec7018e423c40594d1212a4d6ca0883f9043605742af964904b204ba173c2db03c616f4173802683c7013430c802708360e644f1882310421e5484790950706078c7664383809a186401389e31042423c9ad815d10461e548958f8709325924aa194b685b7009c20d839913c6208c4108795211e425416d81e382764dec0f1809685b7009c4f188230f2a20841ff8383094252dc16d81fd09323b2a16dc80b18761174847935b02ba10cc16d43ffa256009c20d8f8513c61744411872b1d8d0e0e02686190c4a3e4219fc1f11029009e20d912b07fe10242de80271ef210cc0f394d12b523e02013c3ff081216f41c1804d083610449d180270866079c168874929a207e43c98821012e51f409c8ece804f0e0c1ff84090b7a4e8c895841b1e8a07e419f8139004d0cfeb0f833e8813013430c8f7f183a013430c96391d990ffe02683830c4a3df46eb81031f1a3074765433f9ba60cfc7aa4383809a106c1ff838314da142c21a8821211e202c30c9095282244ac79c821b0abe3ccc2de8d1287ff013430c912b070618cc7988f391e660aec1674383809a29b41ff433f9f1a3b1a08ec40d01f20e0a081c17b1eb103a608e935a809b1024026801527560294074841b0a3210d441188210f2a423c19f912b26b6350c081815d08b6375c6da840d05a24cbc6ec445ba56246747be8ecb296e1264b248fd8867f146420d84351042423c411879501d2070c895935b1a86057419f8dc91ba643246da433f838602948ce843705233d0c7bc90c91d8903a620d8519086a208c41080e90f2a423c9ad8d4302ba3afc8aa84991ea65924abf94b68207374c9588f84809b028c0818e450206013420d803b067e116c29d8291027e3ca222dd3f51e610cfe02680a316764f3a081c103067e028c3108e57089716f420d8053061244ac4108e5128fa144472c433f8206028c19f418d8e164daa081d281009b0ee4026818d02063ce40c6844b2756371a225c44b031a029495886131e6d112e0c68f2a86a32d8c057418d8896040c310862d1f2206341a8444b8206028cacb443783fa52da1e2c5bd24dd0cfe3168e5484bb1bac2f14233806e196a081c0a5020608cc8ce825d1e560cfc31a83c51eb10cfe8958f5484bb040c119919d1e5610dc20442338206028c1dc80bb04660974225845b07b63e9445a912b067d116e6e38f3719de33ac3ad81f10a79112e6e38cef19d607f43ad425d8466028c05d8103086e09741dc83db1eb244ac45a82cf1ea9097605193ab0896375a119c103014609746cf8e5d046639a4225c5bd0a7a1f4c37e820e8467028c20d912b0c5239941198f3a84bb028c72481030c5a028c9498e548207029412e840902063d4c79892b1086e3df212ec0a5195a1024081912b1e564ac479b83d70146106c79984330a16278c2e888211d76423c405849926b630ec05e825d222511162de8c9c886f106c0f4440987720132045c53701150dde445871082330fc424a91dd28f5040e0818dc7020632b46e8410382320ddc08184091f7e3e7c7de853d03e209e2204c0531efa3d4c052853d03e24a148a7824324e5040e20489e3006e014c20d8399104620844128795211e040c3c78cef09911026029840193c6208c41287950f1e453c124913e8233028c7228377014a028c72486350146395472c85bd023214f21bbc3770c5a371a1bbc41b077201349db89588247147c091434d83e6047a1a5c6252b01095e12b92e484ef014c13b40a38146010c1a5834d043e01d21a6c40906990d2e04883b908020ddc1a580a3278207c4021841b069a087c7a48ecb262e))) (q (ReplayFast.packedGroup 6 0x4e04410800101a104ae18e806b052e144c20c84210862016473789e30286208441488a5211e1efc71a84990a960eb423382d10b7a04ac012c15d09ce0094a16412b89322dbc8d9812a875b493427583ad1d09152e210831d13c6229471a843100b2149c38f851508cf00fc2334419886201642de840d00822884a7983d303de15248fc83c70fb6056c0768b99112a248c05e85270caa1b7c12a93e0852f106418e8f5300d60a5c3fd854a88330c7421084190282152c2abcf5513c6059c32c4553a00a151478c4419863a1484289842100d6278c41188211052457440c87bf0aa639bc73e814302ce106491f455387a627e414b42f5863a4fbc2188059081a2884a7983d30a9247e402e83c701da0bd405e924f21364852233d31309a50a5e21880590b7a10340208a2129e60f4c94691f9078e10ec9908a55039e119c0ad82972541152e218805900820f4c89091f926260b541e9806b086216f463b854502b624622a2c40d099a53ca18ec003063a3d7a2a1cb2d0d590c7618e85ed082a000c796821d2a2e2084847942d02be059c76082d11ec513260b3821d192a50b218ec31d256215fc0018e4b1e9e1084b0f801503ea3cb218ec0031ebe132418e4541a85e2082166c03d059914fe7d5893f1da514f679681f31e7d14ae09a9171258d13262f6800309923d7c3f680030a56392c7b094fb1e9d14ae00185bd081a19cc052862f1ed513262f680030a1a13247af450d9c9607e479f44c98006392c4898f3e88334c0c0d743e988222aba1dec7ed08e90ee63198fa0876f4fd4410800114890e9e53f8e4e868b3cb40ff8f3e863b000c18e432f80ba432c9ba81d7052e119a18ec0a5061318cc79642fd87a6493c90a805d2135095e09e825684a70f1466f853703e2212a0f3c82322ba0e9a0f0c1f3027a5254af187ee839b1b341d341a98b7a10cc1a282b080630734018929f076d05f60d281d6804b086c306401f807e48ba001c0250006082c0be93c1003d05f60018ac9000600940f080271ea2000c01281a90bda2b6c0138f4100061054012820b27c2023492f8681038e16f42a2817d0a6e17b42a987a1100635f401390f31b76079c70241a98006207c012400387d200942de80032746082400f857f0a7a009401383088007009c7268253003e000c0138f41027e0c7420692b105a2033c9118053084e009c84781a905f90c761298027003e15fc0128309802a3d4217ed2db2071094e12983e8850f142477242538006009c0128253019e0a1c24981312b664bfc994806305d21154a904287804e0a1c43787931ac23e346e74287804e0bf413bc86f0f25094e0138f41027e4a4c0298003011e16f420884930562106415c80271ede3d4401d8c228007009c0018ec283cf0b74073c42700a614aa001c277004e000c7268027019e10cc00f80250b7a094c92a854d0fa6011c1db845903ce435c0734253804e0a1a001c0271e82000c74a8e93084605a416e813d00a6094a13bc02704ee0c2472685bd091a10cc63b80271e82071c1dc80cf063a481c22a85490aa22e9439286612506109c029845d077a1094406431d804e0cbc17e430984ee009c7269293004e033c143c2fd050e1e4a17ed4431ea109de0138ec3004e09dc001c0271e8204e406780031edd09de2648e94800709dc8b8800324cd00960138f2f0a1a009418482fd0b7a10541598ac906390bf601382fd205a1e8c407961b1b9d0bf60138f2f0a1a007c95885bd004a1054564853f028e0b449b78a790106127424d908b221e3ba457082fc8a7f14340128ac906120c76013831d1e8114ee40a87b6804b00941f4450d8822009428682d1004e035c726450d8b7a104401283e9011a0ae40138f6f0992143228bc1f304ea3b0a106c20d19e514360138ec28993014c26443ef9d8649d47b740d58822178c06a84be804b0fbc0128091017a14ec29f850d0a2e104401383b90b7a0ae4159801903ea228410786fd1622150459888d10a861a7c7bb454399863c22012c091017a14ec2868517004e00922a0c4110b7a0acc6618eee8a77143428b84110076009c96b8bef0a763b0a294caaf041d1436294853e804b10442de85c70bde15fc28685e324de1bf41988391159e22c42a082b9103a149442d8acd0c6e1d5c3a28ad115aa009414993de8a53009c8a98dce8a2f0c2400f80272562145c7ce8141255d145e00f8027256214a2286c54d1ea11326afe9274803f007c184c0271ed906a66e781a91edd007e00f8309004e01f476143098612103416883ef97de132200fc01f07de014c213802709cb39347618ac902be04dc7a082dd04a513260138f6e87df009c56d8e4c803f0c2420685bd004e145c00f85ed1d2e38dc69e8e950866079c0738e9d0d4e143434f852702be28c45e184e5282d007e184840d003e071c0138d311f6e13241f7808d15922c740f38c612126143c79d83310722149c9b245178612103401382d107de17b45f78e9487df007c0138bef1f690c26184851700a616f401383ef1e82051499292bd0f2614dca68843324ca07c49528f6e87df16f41f7908f29a24d6c1fc843302ba59242a943ef8f26502a184c543004e0c247f98e97011a10540218ac90bda082c92f93e114ce2b6c1f743e9804e3932184c54b00a6109c01383091cf62b241f48adb02623bbc0af81c504a5) (q (ReplayFast.packedGroup 6 0x198423091f9088211341f1413b804a05340018dcd086237446ce81a71b9604ec6e989e3090e13e42068c9100d616f4411882122ba04ac0b48db5099a07348c3413b881a16f41598db50a16108409d848927fa208c3ca8cdd012e001c19f41a79b3a00eca7b8dd0829b05346a48e4e829b069c0a6822980964dda0a6c0031c96394402590c11c9205344f18821211e510410d84450811069e001822905063d3c210804b006e0b340d38f62859b10342de82b3145a3b02114c28305fa08a420e93b684530b6c052863305b6029416685bd1e5610344f182b3104608a475d42fd806e0094285842113c60bd647b8821104a07c4847878f04cf32c4634821b037202e413342dba512086c5398cb0859b18cc7994297809641342c69284850700dca7b41cd8bc6110c0e6426388c2443a0a6d1a1086216f463b806b1d52012c4f18821211e510410d86070c1215cc392921b25ee4c7c524412b8842423c40c8993285900c67cd92b11f59009618e802500622f24095808d0bda00f468b82cf1e823dbc28b8f2e82570c740188bc9004a053409542539d2e1a7c74e414d9d8604cc726412b82560c740188bc9004a16f40a682cf005200647618e4d264a057c95e8253226e1e6429b8f7708861eec28d916b03223d040838b270bd50536095831d00622f240128ec31c9a501c7b7412b806200941418f5080e34fbc17e4031804a3db4018802500e20bbc761407982be01dc04d8bb480e301c42f684150062009416682d11e82050c7978f6f02ce13f48bb87b722ba4d5a038c0251eda01c4018802500f200ec0a08ec309124d8a03cc0251c9901c60128f6d006200940388079232a393203cc499011e009418e843100b216f40988141028632fc7a09649007e031c13e940126524c4c0b583cf056e139c30640718062009472693331edd01be989860c8063009418e80310ca605347a84031863a4fbc052802502563d4401881c705e900c618e840d144201641e991f9087210c41e394f327de1f6c0ad8031297e432c0e3806f00e201e444a4031804a3d0418e843107a60f1c02c91f9081a53cc2a48a210082493c9ba80bd0062097c13181c727c20c0435f80ec8257009418e84310b7a3d440478059081a58f4095928c804b0c749f7802501490a463db87b50f5a423ca10418da8be533a012c31d031a2f24012808d059e00f468b85ed0c663ca4799944710423aec09a9170831b0c749f780a5004a17b40c686331e6206be49f8eba831b063401285ed063a16f420a808d23c6121416686331e523cc44f1814326a1063618e85bd004a105404691e3007a17b49f7818d1792345c1678405035e3e8c7798fd5200a514409a850722e21ed4a6741af8c6616f420a808d23c61014167803d1a2e2f242f68fa11e5214ac768418d884200942f6806b063a4fbc0a6818d1ffa3e8c28981af1de6057c31a9011226a235c7ea41af8a264fbc6a685ed1f46105403584310b7a045416682d10aa63f540b3814322ee1eec41389e2831b0c74012806b029a17b40c68633063e3e7a0c6c0250bda0c74035814d082a16f404691e3086210541688519035e20848478819077210842428167285a136410d818c835f278c19d414d811a00f40a6843107a60f1c5cc414d8b7a105404691e30bda4fbc02c8a2107a610ec19791f8825753cc1e983c72641009618e802517924fbc2de812b035e053414883e9084257a4b0f4291884222341de8a8508ee3af20a6c1af02560c740128bc9082216f455784210522057c099865904a605349fe429188423af4763813f02ce1964a2341af863a00945e493ef035e0b3c0528297084238bc7238f99026a0b74a8b882310421eb48479600835f0c749f780a5063a00945e481af0fda0ffa0d7ce511c5e14ac723412b863a00949f7812b035e0b3c14180a505220a5e3f6863305750a46abf9631012e04fc79e4283a6220c720d7c31d004a04ac0d78bc908423d5475f8167288e04cc32c41af863a4c44012412b863a0094095806b1c9210c45e4848d040a0b3c2088a2129e60f4c229844d0a9222d433080bd0dca1c949f0825526d504ae18e802502560c74012806b27de1fb417a841a82572f249888e351cfa14ac7374025863a04ac14b81af05b6393c26582f1084201ac21880590b7a343c28c95171272208c41084430f2a423c992945b02623b14148827d02da0a0c9898025172d0b6e28994f1127e0e9c14c8e2e835f0c749f780a5025606bc727829708420c749f785210a324ff4481882303e21e54401932528b6195c90281310a6e110c762803f018e51b4a0080e51f021abc5c9807b05b50a5e095841908ae393c14b951c88af144ca7889e31042423c411915d29ee111c72380010286510422b821b088a396220cc12b035e393c14b8823288e3de214bc795264a04fc7a141af825653ec0d7427d807e134a0d7ce5102ce0e9a095c06b02560bd47a9831d025601ac17a81af04fa050421089e3127e196414c8ebe84fb0c74095806b05ea06bc21880590b7a278c49f88211c6a423c864815d285a086c01f827d09a506be7a98431035e05042108556835f108402c8e7d13c6059c49f88211c6a20640d7845d007e134c98983ce82570c7414b812b1ea601ac28c841882570c7414b806b27de144c20c812b014a0eb410d84450c5e3d721d6c42113c6) (ReplayFast.packedGroup 6 0x82c9f081c70d9a00a40988f6d2b9e3d42068c067004a373c00c8ac900ce03447978f6d1e82009425b81d90032023420a92b502763b0c09e8ec31e8209340f982dd0369069e025842b18d21e7c057413b804a2b6c00c40d180322b2400c81c700ce012c7b6820b012204ec7b7842b024e1392033c019011a000c2de8067059e03441068f631e7e207c79681a71d8214f413a41a780ce006404682cf01ad034600c808d00ce0b3c03584150b7a10c495a848f01a2083c63b82cb0789034600c8ac90b7a009400c8067011a334c03580cf059e03446e98db51b8e37240f9827481a3006404685bd00ce334c03580cf086230ac05282cf033e01ac79982790096069c1ee40cf811a105495a8431059e16f410593e118ee337c8de85731f05019e00c8ac900d6006420a808d004a000c2de80671ec233fc6e68f3f01a2033c796812b1ec610cc16883a105623b0424a910f043a0b7477481e1077e1bac7b5412b8096108461692e4819f012c06740d18006019c0128dcd003202940258309019f01ac09d93771ec5019e0358019082a019c168813b029a0064033806b0276029403581b108e9019e00c806b004a019c6e980d1019e00aa068c02500ce02946e9801907ee033e6e884f9011a105495a8485086201ac2de820b00524f8409886cd049620b40b3812a80cf00640468415256a1214218806b0b7a019c944856d041e086c63b802b041600a49f0949d02621b3421e849b079e012406785191d8a556c7bc40cf8a2612bc068882c805700ac0a640678032023420a92b5090a10c403585bd035e033c2888e6d0262019c7a18d0f1ef213347628c0b02d244ec3d04067835e033c00c8e6d0262023420a92b5090a4f84366851300cd033e00c80a504160f9c00c820b035e029403580cf0c663ca479982571d7506be00c824f014a0f9c00c8025049e029456d8633035d093e0468415256a082c92f812709e1083e21885bd0ada3e0a09dc4150b7a023421982b10742082c63b813a83cf079c97241c58416049a0dacb2b152a026c5e6414d811a105495a84310b7a0532015c08d082a4ad424d849d086216f42b68c771f06443c0158ee8835346cca7382e880571bac0159524827706a409d41b1886216f463b808d082a4ad424a83a1088a1c7c30181b30ae608b4330835f0dd61dd433d8ee8829b4a242b6814d0362133a0cec3792b410536218856d0a2a0f3c36184e28277179c87e9544824f010c0a3896e823b1084025824e819f10c42de8c77011a105495a84cd097a0474015c4310ae614d40cc84ce8053023421885bd18ee105410592b52a8a0af42f386810e0606a45338e6d220e005c014849f09aa10f4acf40298d0210c463b95250a5a4fa44f48849225a04040934019804a000c00c8f5f1c9a373c01b813b17923b0c0148f2f009600ac0998dd51e5d00ae761879b0f261e1484781f50cee26e2014c01900063d7c09d8bc91d8639340128dcf006e071c3f68f410056033c025813901321e4c84795e300520fba09dc0191eda393401292ef1b9d00ae218856d0a2a2f2441985bd13d24684944857f0032071c0e6802b04aa22b400a81c4823b1034266825d2a49006601280030b7a04ec00c8e4b1b9a04742bf814d25263d3a0a6c04b082200545578f2d068a453c9428793048606d208ec003003200946e6813b014a05347a78309014a392c3f6850d229e1e5441193fd0c5e04747b5414d8006009400c8dcd014a04ec18480a51c961fb428682968033009400c8d9d029a4a248d0821b1c9200e4210804b287e02bc3d0908f1006208449a947e829b006405283ff004a00646ce80a5196604ec035804b033a069c724814d1ca20b0420441a78072467a0cec02500323674035813b00962f24717927528823944014c21b034d006609d841100d600942de80190afe468401580291b96005429440298b8e01ac09d8019005610c42b685150b7a27a40e691a1251215fc20884a1004a000c2f78037005202ec11688cd033a1594427882b041e0bc437e8aaf11aa0b34795402b8ada10c428a85bd13d2073401083cf18ee104466f925f27c21b9413193de80534a2410d91a10afe2f243f680151e7a0f0c75f401982760094052801907ee2f240128db5192201ac3f68dc9027200a46e5814d0fc6374ca348096805300940358bc91b6a1fb46e48139264a4af43c9853722e200ac6e9401982760064014427998163aea014c0a5050609e200cc431082201ac01285bd0fda31dc17e831d03e2337c9f0925f0dee1b94abf814d0a924c7c16d91c9089a00a400c8a9908820f044f48a34863b10c42de8c77004a01ac052914f0f261e548478823063a05349fe862f023a511c7c4431d85fa00940358bc91d7e32c4605821b034e3d5217ec431082216f41d182fd03e24f8492f86f70a6e156432b852d1002181c8478cb685fb0a5c05242db886210442de92b524f215448e4414d8fda16f4167848d0056069c01480210aa21524a64814c859b18d436d414d829a1b94acd42c189962f241e285510a92472490480b902e238ec0b08898850707c466f8474839b16f463b841105620b0493883c4834f00ac16780210052123421885bd18ee10449b586070e4a15cc0a686f70aa21a1c1f184bf09b647e2015c2cf0056008401484310b7a31dc20885e30dee1b942df814d891a))))) (q (q (q (ReplayFast.packedGroup 6 0xb461eb82cd26ea0b3c8658bdf2c2a0fb42c9947a859f010451083b507da485c89042cd80b20f5c586859b0dba51ea157d203202d0a9621581e8851f0a9c0cd42838e3a1de213ac2031c99098e0af94ce84bb10840f4425ba19652220bfcf3302fe3e1212bc3d10ada10c46328b8a848b012c2004243a8f64fbc11d8a2082ff18b47b7413d87064c64258413b8f520d5206ac40d29e608eca07409383f223da042c093010a000c13180930006021412e409381aa207c06a808502763a5409e8f4506f205fc28d80931fe105fe042813b1d2a3fc409e8f45027e4c943c9908d0f361e14783815f03f22d9a09ec085027635b414b80d48277021400180d502761cd41528f45050614741bc861d1e8a3ab4049c03b027e0abc049413b810a000c28e813b1e8a0de4141861d1d5a3c6ca2d87990f76057caa7413b8006021406a861d0412363412140d5810a1cd4001850101aa082c09d9039024e17b47038003208e54c4783813715923d1436884af105a10b4874413b8416049c2f6861d1e364e5470f40d5800602147b7861d20123ab4a7d9058810b091412b813d010a035403a8f410a12000c9e081f102761c34214861f1daa231c09a81612b4e0db441d413b9f761eac78640d58e6a05fa042c25b027a095c28482450e6a09d4386828f059a3d041c883310276187c73081f10e6a0cc41c88493010a000c06a413b88221cd400185331832187c09d42cd810a5952147c24504ae04f412d82750b7610a438683970a120a3c30f8ed484eb142439a80031f7635cc6ba8e9b06f60b3478682d104ea0b3a06acc530d82442406a42cf8822000c29982cf1e820e440ff8c1885a3000c7dd82cd1e1a0dec6ba8d730a121cd4168827583e2510c3cc87bb054a09d47a042d186f61cd41678f41072204fc0ff8c15168212ec39c8c16859f104437e846502a233cc2f2836f0d0e4a8a166d55f21ea516a09ec257103e04f2157c7990f7609d6aba954e827b000c122825704b604f47a082750c2e0054726427586f2142474d813f264a1e643dd954f02ba0584b06413d8e6a000c28482750e1a149409e428f891605845b0413d88221cd410485330dfa5514a9f84bf19021a1c3a5813d070a31fa13ac20904e9096e1228f5084af091400182af1e82095c168903f0c3e3eca12bc257048a0abc7a083790e6a148c2848003051e1054105853304b640fc3868c5302ce150c5e3425b84161cd400184150a660e5c7a083790a12121c0a184fb105a0b34386842918a61f842f98c3304b62bba166c1430bda000c7068167259a4b8414342af95920a3e12b824500060a3c157850908520e5c2dd82cd1d26121c0b38b60859b10a40b3822501623db43d0879528150abe001828f0a1240fc74d8487028210ac0b3950f26490a3e284870d0e7240fc74d8487007651ca12bc24500063fbc2438ff70e1a14242148167044a210a122c635048905fe292817e848b095c12280030c3a0a3c73585050e6a059c9c98de7007a345c79483910662035c0aa81711dbe04d458b428f903e0a3a0bfc41102fd0a3e001862f0c3a3acc2828167272636c40e8828f1cee0de40138e8f272636c401f898b020e4604a8b428f999a0a5a12bc2450006187412b82af1f8239ac0b38ac9051e3ca2157c3970c3a141415782cf059a17b47528e7705a3059c147c143051e09aa167c41d0a0a0b02166c41d0a0a37c46d88e1706f2050c20a820b090e059c29d8192855f0b2c15785ed2a4e3a92165c41d058310d441082bda11e4b32157cac91b61095e20e8e8320023e9c0b385ed1bee47f43d287bb04d62b247eb4245800618741228256854b1494b2a424595e2091214ec0031eb50a5e1048242851f20bc27d426384c6411a141c61d201109eea98848b1e0909e60138f9a84eb000c6ba824284c7187c7da425d8c3a18d47e342578c6a3ce2127c28f229d0916001861d1eb508363e88b7f0419073e0e78c15048a3022125d3412b05039e09b80e68233125c08c424982664e1a121cd1f05bd04f63a9813c847f18cc1a540ed8d3603b2092c08f024908f62e3874c84770ebc42a422d8a160f920f5c3d303d5083e15482a5045a08ba106c243156d07868978b8282b7056c18041cf847a08ec5f241cd9cbe12047d541b5978e2f1439b8bc28363117496e41af973a069e124823f1525068e3bd82af0ee905e65598a9f05fe2a82033c0670eb21d1c57a4169958e2b3417c8aec829b06cc88d86088033017400c413d8e721d44629407f95ee01fc5698ad0827707e473040cf8d3654f2033cad10e7e2b5202dc1cf23f100ae5bc8759170900a657c8b1b08fe2c8a012c313061e30f200cd51900b647e2001c01900ce000c7af4019803202342de8431005200ac012856d0a2a27a409e81cc804b00645648067004a0064014802b096e07642de8cd3011a0b3c20a92b51e82033c6dd8e071bbe05a412691a3175608745e9911b06d605e45cb40cf805216f421880190056033c61580d18eaa068a067c067004a0064014802b011a0b3c25b8f2f1ea23dbc01c821d034d00ae0e380ce805300645648019011a105495a80d12342121403380250056082c92f93e10276071c29b86cd1c0a37cc0148131088e09ea015c14d086216f42b689e9011a105495a8499005604f614e8c0e8277019c00c808d082a4ad406891a1090a) (ReplayFast.packedGroup 6 0x26428381510582367a0a8c0272ae6397a04cc17f0182004c04c84ff2766208c3ca95f11b8d04ae1658de0813305fc0098099018204ac27f80bd02a24c441e9963282a3009c27f815102c3009c8ce81c282a3059c7d5852102822a2c11a8a74825710740e380bd03aa07dc0ea815704864fbc15d812b02e205440b0813314c1090e25281d50c4a0aeca03812b1db507de3098625049e07dc9f7945d1f4d07dea7d8fa283ab009c79641cda49e01641e9804127de090c1f6825b0791070e3128fac82a3184c76f412b82a2124c01f9155018e0b6c59681f7034a0f540eb40c180263cba04cc01302fe026409581cd0386030415581d50452367a0eac1fd03aa09d41e88219154907560fe8027083a07546ee42ab883a39746ed81fd03ab00dc28388f683873ca401381d52622397cb1f81c284eb107427f86252ade378a119c699079908361fe852d224107560138f9b0c4a3e8c9f7955c839b04ac7948f9d1cc207f40e68ddf057a52020e6cf291cc204fc0fe80970f26423c0b3935b26223ea20b9cfab0277184c312824e825704ac09d81731cc639740e680271cbe0f44243841d01764e2441188b7268d073601381cd1cbd05ce095817303fa3ca4119833b1bc105ce09d812b0afe3ca401382331f560516309824e827704acab38f2904665702095ce6103fa3ca47d9848709ee05ca04cc01302fe0264095802703aa397c2838167272655cc6cf412b817a3ca473081fd025604fc76a821902750266009817f041a026479481450c2618941279571046707f4119424f9f7a4fbc7e04233890e13e40b9420d82fe004c04c81d51cc643046cf41d583fa57820e6d3ef06a505160138f29039a397c7d5803b05c102661cb8f291f6639842438145007607f421589410131004e11980131eb218b400982331ea104ee0a58a64825751943c9915e81f718cc7114013802600be264817e80273dcc00980bf005e05fc07d8e0f259a1e843ca91fb21763a7207dc17f005e004c05f90bb017e0e5c13a80fb02e2059c54082190dea2a3c2e5812b280e4d240258da6825738dc1278dba81f709d405f8167025604ec596820d054e03ec0ea8213035e054408b93a6841b05dc5539427041904ee1098a8082573d0410c8375154646bc540401382fe08cc017812b02ce004c31380a527de04ea009c42b0556122c00942ab97de3bea095c0d7025508361b5820c83ef2cb49948177003f0aac00f412b817a09d4095814b02e2059c5408157043104ae13a81f7055e185409593ef1d36501c78642af83ee02f424982af07aa0b6e01f920b2652246a157c275025509ee9059329018a05da0fbc275017a0e5459e95da82773b0c245813a825739345608f5e805f08cc0bf802f03ee04aa036c06d229d04ae7fa8fff04f604ac6fa427b9fea009c7f48633201a4fbca5841f7805e07dc7be42738002429a0fbc17f03ee10741db92e483ef3dcc017c62d005d07a6218959e805f00bc11981e91be63fbc97a817e83d307dc017817f0856381402581e924664294242827304f507de0bf83970856121c2dc81f7043a48b40058b8c805f08cc0bf802f055e3fba017c02f05b6189c30a903b27de40fa16dc17f055f10ac24382ae82770e5c7ba813b198900be7b6802f1ebd0abe0b38013802612aa152c77b06c61dca017c17f0846014c01785cb00a6108c901802f25320f7a0f4c62d054a05fc184820303d20a940bf94430f26202c15784b903d30a94119817f1cf63f9421181e8854b18b4152823302fe0b6c18093ef2b2a09d4a2187932b96121c2158b2f1ee90c06ac98233054a0b6c59e82750f050b6e16d93ef26950b6e3138ff2854b05fc15283011b4d08ce119832f05b60cfe0138f66867758fc8a74245804e4092119c32f02fe0b6c119824514b24c449f7840f1442110c1e9913d1ade107431090631b2a358c0a181371e920a8c791424584660cbc16d824507a235a412b82de848b05fc16d832f09fe10743198e23296610d2119c233262208cc8ff833e846708cc12282db065e4fbc16fc6211f21091619782db2ac20b6c197847d05b608cc1e9805902fe0b7c9b04233865e0cec72a82db065e05fc20e824504663852122c2451bad0cfe19d82db065e05fc20e86331d6208cc711433b85b613fc0bf425b8f4e096a198cf8f22a90cbe31682da863f02dc1dd41058ef604143bc41dd828e54940ee42db85b63dca18ec1d915210c5e22a840b08b50c4e1f68a208603012c1804173828a42b40b9430f8c9645b2184ce8700a60c065c68e9285b70b6c31380a485ff103c51094f300e208ea17ec1672aa50af615e879285f3042c4a442df886247e40a081b085b705fc16f82db05f20f4402282fd017e4cd40b8816715110bf61e88d6904ae1484ae584f7017e590417f42f985b60b7c0bf8dcf05fa3d7c17c84231482140c408883f10f6135c76142fd9b9e3d7c9ac8f6c85b70bf40bf82db060247fc7494301997e32f41e8848709ee185474d924108621ffc2b680b708ba01248a386030856086c385831685fb0b7c0bf8dcf1ebe0bf472642ff82e2059c54542fd947a47ea16fc17f07ae0b7c42b8d6905fa194c9f782ff094213dc29086151aea059caa98f41054608c40b8821d176d0bfe9f791ff2b950bf60bf82fd269a3d7a17ed19d1ed90be622f8f5e85bf393416dc2a502fd)) (q (ReplayFast.packedGroup 6 0x13fc8354267904a1e3c410908f006e099a1a8c1811f2103e67bd842106a200dc07c937d0de203e420585e50f9a17a4aa28121098e04c44764351ab620292114c22906873adc30c91ff1d6108a67bd81811cad0486090939c80cb108403282291e9101967bd8e4f068601948a743438f26423c65883430c323dfa1a1c22520bd0b8675286191d4109e61b486010de60d0a114d0631d4600dc6bd40f989ea1bc407c926f1fc24e74a9b406388aa018a0f7c4c718fa033c8e44121875e0f1a032c1f900c9032627f9066815b13fc82b406589463f7a01ac03500ca02b46ed80031bca324c0e380271bba10c406486290c4a3cec6f1871f0ada02dc30140c980a23792056c065006a379c2568065006a376c0138ddd1bce3dec30c8de2806b00d4032812104f202b40648003004e3ebc58c8ed2815b00d403280ac8243019401a8421004e34bc6968e5f015a000c7d780370a16278c47b8821104a1894a0140ad804e0b847d8406d826e12240fd8228806b00d4032804b0842278c4118821104a1e543d6908f0f1e02b40ae81ef000601b429792db024101b60368e5c83df0194210804b13c62084847835082433e849dd8ed0822b103c85a8121042100d60328115006a071c0f780ed00060d7c3128b191db50d7e49f8edc80a318a4028411580ca04540f78f370c262c6476f41ef819200d208ac035017e103c8f7893f295a04520f1c61d00a1045676f86191db500d605d8035022a000c0e38cb51cd2144c1b1835f1cca078c73383d1171602dc0f78ad909b644720f1c00303c50d7e265835e86c74e5c71840359a9200d208ac421276d00d67358115009639ac30c92b91cce1e8c32e878f006a46da1afc629013104563098e6880cb019408a81b6860f1264219830686bb18a40274359a43252da0dbc0271b99045603281b702290d563ca87ad2b0e4eb21a9c431008a103c0a3964124620c1c05384590806126412a8c770c0e15cc0ee434b8372029219cd4e5050106de0e381b7067237640dc8349848e375a1a2cdaf067718946d643398006376218fc291032106de18f81c7036e184c6eb41b7836e2b6c18a893f191d06de8f786191c3606dc84792c91c350cd63c0801c863f0b3418f432f830a387218fd6671ef65992032c2e100c90c56105840f011a10bc026873108b21144951931f0bcd0c0622892f6853b5904780421b804e07263128e8a80cb019408a41b9839210c41e883c70371072621983d1171615b41e3846308c202dc30189e90e4a07248ee85aa83730f448ac831e80cb0a7405c8301062a3524001804b13c6042c49f8a1126ee208441288291c7e0574755908f0f1e1efc063944100ca298c10d81b902624cac8e84301853a0c0418acd491cad0c0614e83010627352411a4301853a0c04210803703fa21e2180c1c70c4a18a40528cb322b23962114c22906150a7649f829d06023b340018eca86030c0456d8f908603000c0258a1126ee0d22076c3d110ae151c6b4840f011a2e2c12b83a101d90a7614e8513004e0c0419a862512523b02180c237130d0a76210829c85b71264183429d853a1b4c0fd851302864dfc19c9388853b2afc4c341159b960b8408a8dca8503121c913422985ba1eca08ac29d045204547ad800305b60a0208ac29d04520c0408a84cb062a2842184c3f32366180a180cb191d7d0b6e24c9263142108a61148f54853b39246e582e1053a1e7416d42e194e647da16dd219229d0b3611283ac8597189473f409b980a2d4404d8ab685831cd402842bd885e0f54a4c82af80b2119a13ac14309fa09d2155c1ff04023a62145c35d06c227b213ac16717723312139c0271f5503761e980592242585406e831284b7009c7f3424fa2c63d241018e7084874aac5ba80e4846b009c7254161808205820e1c0271fd100c630c803082ff1884319903082e70e5c22383ea827b1b4c1cc848926f61f84406882d0279058616690c4829f18647de413b844610b42dd81f5051641dc3d082728167204c3d480b280a3004c0288f36813305fc0098051013204ec6f282291f7104ee7dc8e69004e3ebc283841d26223e94a038edd0257124c49c84430183052c13d4099802601447dc8e6902fe10747df8099276e379204cc051002639a47df8fb9004e3ebc0bf852101320f4c7dc8507017a2b6204ccfb929f63e92028c09900a2004c0bf80c1025606ac98881608257140c5f78fa92622377c05f810b245604c40a793871da90306009817f0182009c09d8173025504ee060817f090e070a028c051002604ec7cf817f01323cbc06b8ed10916070e20e944726ee208c0069346827705fc009809900a23cbc0e1813b03560e5c20e862501ae08d49f7951726ee2084000861301523b7c2e49534846b10741be8eda827704ec09540398072452a095c5070255070e0e18279072e107401394471f56208c06b95bb1da5070e7d982350916035c76a405182fe004c12180512a4e059c3098fa7094a4fbc5088dda80a33e746868ddf02ce10ac2238397090e01447dd93ef1f6e14e40e14243890e08d401395271f3508d69a78fa880a30d543d492d2809f10ac27e84872906013c41685b5244d013e0b384872906050c4168837211e206491387bf25b6013c05884d90b6e064c02893f106b20dca0fbc6131e71070e2dc88168133004c0bf80c1083a) (q (ReplayFast.packedGroup 6 0x2c6f481392be5002e04684130006009c0058db91b8204e459a400b811a104c15c85b30006009c09a800b1bfe10840fd800985ba0022005c135091a10cc102802a8013057c1b687a12716002c00487b103d904e62468433040a147c0e087f30e3e118c230816f294e0682015c413011a0e84219848d00060e8c85d815517fe4f041c7844f045e097c28f92f72b320e541f1917f0cf207840158e26824f005c032811b1b6a049c6f8815f17ba545a093d3c103e2376420f8519086a109441140db81b60ac208dc11b000606dc00b800f04ae000c1268d9b1b5e04d4093411b801e005c0db811b1b6e36846f8811fa8b6057c5ec87928237047c6cd8db1026a0b740af811a823f04e49928793211a1e6c3c281d503f2047a0e2cda5044e37fa032c0171ba201941288017001e0714130851305c254ac2108143072e08b49fe815d064a208a170c00304db549c70e4261801e0944032825ba77609560ae8a7e838b005c00781c504aa096c7148df1194e32941ae8e1e84b70e5c1304255801e0944032849927764bf40b682e92776051c063804307462c3c962422d8a264e24411882910061efc0c881070ac2110c1d48001153907161288065038a06da032c1b7002e003c1168da900ca000c13640659b5237ac0328e16845b06dc00b800f045a000c12a825782f6368212ac0030286093412a8dae849b000c0bd424b883a092a116c1b7002e003c116824d1b4108b600780170286144c12b8db1044a08b212bc1432329094600b825b1b7a37ac16e82570842057c08d8e17000638540fd820b00160024128411b8b7608945ea87a10f5a1f2cb22811a84b7005c12b800f05c2000c236825b04ab1b4c210825484b7005c12d42e1801e005c12b893f1b860894289822da7fa20848479441000208b213ccda904db089c70a42618c260cba12dc93f1b6d095e1828deb026a36f212ac44726fd093603094fb1c2d04e609c8db48497121c6d78397278d076e0308e1683ab366c0308dc2838736c401d822d1c2d06de00b8dc683430d843bb40db82aa06849e0409f8086051ca56809f07e2020a036c79510064c941d5813f0a6e54fc7a6406583f25762031c0031cad00d62dc806c802f4b7c007c00f002e371a010c6131f4d005e0078f2b001e005c01a802100060e6a010c02700c63ec430980211f5d018e8ff824b004333c40684017801e00d40318003002e3524734401783aa071c123840b0ffe2e2c1e8801700421a6c1d8912504ad018e0078035004e018c0c08f3880c747fc7964035806a3cc4007c00f00ca372a007c065036e019401a81c700c6036c00781b90385049e09395168387000c022821f297a21ec0e18f491b8214ac70e41c3a1764f0412a8045043e146443d920708aa0554a5e843100061084a8b8823104220a43a088190f7e09b430486070e1615cc2aa86890036041c599815f2b4e076c0c8400f80c601140e3803500ca036c10f94bd278221ec1d981f1038638a47a48e1d1b82089400741c390f6184c6f88e1f0a56370a093c15f175a208a06dc1c31c2e184c70a91ef2cd1018e03281c700c606e4001834880c7071c0328035024e47fc21080db01720934130825b00c609e40998db480c747fc0314279aa2e19640b38dd284c347fc1738dac84b75964714424d82960cc206dd1ff0676189406d4127824e070e0018e15037218947094127824e385470b8f7b2cd1049e3098e1680cb00d403281270006093413081c30086096c10f802700ea3f44210804b04163bb2130c1c704c20322126c03500ca049c12683131ea508be2b684130862023485d804302aa4f0410f825f04aa451c1178605080617142278a6b27922e1c3b087dc815f3414057424d838e0b8413c8003008a087c7a4843106a652bc76583151f0908a612686c723c5082e09a815f27162eb43d0412780ca00d4093820b04b60d0c1af420b841608a4013804502aa299c7b3420b808a54cc01390270c264094105896f02621464085834b15b63bf2093c065006a0c041a1812706bf010c0aa8a671eb1049e7ff820b08422b240938ee30a323bc4085834b82be4b8c98b4343894e0c4e021821f00ea1084a8b882121d23afa180c1c706020c4c022815523fe299c1a84315826a4b9a189c0450626360c8318a6702624b9c18a9058862706048f78f7c86030c04309804b26ee3e1a180c42f008a0e7404942f5804e189481140659a920192170c625038e0d2a13cc0031ef9019603282791c910b1e3128ea084f308d40e381b90006099e1238e54846709e43bb406580ca352472441ef804e3a32032c065062503260138f6080cb00d40328d49038e032472791ff01723954031d20708aa0c04023848d081610bc0318d5f0aa215241028b3125460b1c33080211176234437281ef08e211fc25f8157117e224426d945522f9019603283128453009c3098f688243009c7b14065806a071c03280c901260484309862523fe41a2090c421006e511c27f82f48193024c309862523fe3aca049c6131efd019603280c9012503e634d8232819304841a191ff006e108406488f703e203e2090c209274654fc1fd8121015b055c59440938842024c05640f984ce10d2056cea3006e415c05682f5288d024e7bd82090842146421a826705c10196032822901f247fc7a480370842024c064c0c90c32) (ReplayFast.packedGroup 6 0x3c40838513001a024c03580f90082219c087852105a203742b8861d0022013483682491e490136156854f0a8e0e24152810505060994146921b23ba1c1c19e96628023002c1e9805910ce03e40e89123021e03742b882ad01e2023c2c9800b008202dc989838900660a0c06691dc801b002c007842101f6024c03583d300b203e40068ead1d6e503c2068443227a152490d9447114a28e47208143232e39da006c00f001603ec2898421012601ac006800b07a6103489e8549281e110c958806b00b203e490d86191d52121ca85915d29ea050c53891971ce9003600583d300b203e475593d902ce1ed430c81851d62003400881d113fa4bb4891845d1c7e041c0788bdf03220fb40a1832b1441003e0518f7f0126028c054800b07a6016421783c908c2448403580f90282034c2068b43227a0134a839123001e2462069c09301463e42054c42f001603ec03583d300b203e42108eb703d615144f188a51c81028e30c80a500160f4c02c842f224202a41e4846100d603e42a6854f23ba164c005842f224215c41e980590792118c07d809300d603e405180b78c3a3e4a054c00b01260f4c89e840d06a20f4c89e83f529120164217912103a2448c98980d281470e2438d80a90eea1b8c5bb82bd1e92085ca7f815a812702dc2e38051012602dc30980a3048e002c1e9805903a2448c0838513028207f4a5b87990f7606440b38f868147002c07d80f5014503ee1e980b510ae08ec6b440f58a26348c035800b07a6016407c81cd03a202d48918ead1996041c078816706ba39dc07a81910f6e1ed48ae833881eb153c2a38131026e3904151952504f503c602c83d3241d02de3098f7f016e002c1e98059085e448400b85c7008207f498980f1017a084c92787a71142034ca4440f1816e184c0fe94b70f26423c846862501e203d408d8f1e81eb002c03580b703fa52dc3cc87bb0a260504217912126260f4c02c83c908c2118c2e380f90232074489181070322065c0ae8371244a03d416787c901a503d62d8853723ba350439386cd09de1dd429340f1801610bc05dc2af224102de309800b002e18b47358519001610841e98059085e448402093130c4a3acc0e89123020e134c720815f091204dc18f40a983a210bc89085690ae20f4c02c83c908c2118c07c82930f021a945f385b1042e4774377871b10c9005e1e98059085e448404688571ad2541c891934501a5003e02380d90761002e00b800b0c5a003a04cc6fb0659019611c8114802f019419f802700ca000c00b8f6880cb02a403280171c52002c6fa8099001e01ac07680fa813302a4032800b001e328c6fa806b047218d471580171c5203ec2b680b703060262054c065000602ec0328f7b015102ee005800f0c4218cc71240a98006002c00786211bed019607a8065015203c4005800f00d603b416f40a981e2002c00782390176019459d821301520f44552411d843a2ae2078c06501e247bc07ac00b033e003a078c00b001e08e405d800300ca3dec0dd81d9047208c40d38b7f023902a611c8b3b042606ec18e406580163d64005800f00060c6200bc00b0c42003a005c00b0c5a005c078800b047202fc054951710461e5485d94d91b5d002e00581b7015224f403240a9802e374409c8421002e02a408f8435104216e41408dd28153132c054893f002e095407a4139802e03c470a826d002e03c470a80a904b611b2054c0a90c5a005c0788daf29f63852093d1f903d20f8a017c239005d047e28385131c2103c600180f1002e3762078c62101e22b2400540f1802e000c08f8db10272049c6f886fd02b2387c20e85070076005c9be80f082b3000c00b811f1b6201940fa8158824f000c00b811f1b6201940ff94430f2a208c093815980ca000c00b811f1b6204e400b800327aa056209cc003002e047c6d88e170282070a08fc62100c9005e91a801680cb002c0db8017001e01940548b89023e322c14b411f8dfa0824078c0031a0e208ca238e1f083e187421a80f11c4102a6032800b036e005c00780a9023e36a46d585130495047e0078017036e002c03280a904f253ec00740a98a4202a46d484471b56000c6d882090c3a079c51c8db30d9a04c41c38232815300ec001811f1c2e1874054411f80764e040a0841f038502a67088e192afa02a2032c1b7002e003c0328b890006047c6d895171042423c5ea815d02be45546cd411f8006005444684a8823710847ee4065802e003c0db800b00ca09e40bd82ef14fe0a646cd40658006019424c964902ba29fc0ed8da880cb000c0328da91b7a047c70b406580060754244813704e1002e032811b00ea002a08dc027036e005c007811b0006071408d800b00ca06dc00b800f000609341a284310ada4bfc184802a8237009c00b800f023638046d284771bd1046e00b811b027237c40d08f448273003c00b81b7023604e46d88dab0343059c9c28bd4827304fc992879510460184093d4471c3d046e0058065036e005c007811b02f6599c6d8411b885e1044015c49302960ad2005c02700ca06dc00b800f038e046c0938003001600ac6f48f490c4a08bc6f6402b8006009c1cb802b1b7237fcaa087af1bf900ae001802b1b8218941178dbe805705c4209808d026a057c11481552305002e0938003038e003c00b81b700ca046c209808d004e)))) (q (q (ReplayFast.packedGroup 6 0x840058059085e033c035800d014a03247ae40f78a3e1bc48bc4051891a18743108619004e0044035800b014a01442f68f3b1e5a33c428f842f057d0146035800b1c8a32cc11a80511cb103d684784210022000ca5d905881e30044077c0031e71037e21080110006002c72b8f87007a345c28c81671e96063403a8ecc805f00bc00880030462002c05e821d1d660f5455c40db802210440358003005e395a06cc48d00221044013806b00063ec415d8e6b1a6e10bc06d40d39d7605741b240a981523cca028c3d500b20142017c08d01b50046210801101a611bc06c401181b200bc00580df01e24fbc07780112aca0362078c26701df023406f842f0842036407795172782104c2468823104207c415887cb211e087443e85b320e903be00880ef1ef9037e008833e81b3034c06f842101b2024459d961e81bf034c0bd80d980223cdc00880d901be3d22077c0d3002224fc53f815d02ce03ba06fc0df0015036606c814301a6111c00882ef14fe28e40ae80ef8622395206cc0110016036405a90bb1ef9037e06c80b52cb903660088e5481a700440068f5881930f54028c42f07961dfc1e44041a94e113c25f401180220974020800b00a2189407780a480a300440bd8247004e184c0644041804e3cb4008817b0043009c02040118022008402840c9801a002c7a793ef1eb502a60b38bd48043008412380110152034c0b3800b016a29fc85d80c881a7002c05a803d09da0482054c027001602d401e84ed008300347a740218152091a008c62d00820044123802101a6036406f800b01df4fbc0fb40df804e29fc94d853e81b301040a8800a81a715fc005814504e50086316800b001a009c7cd93ef004102dea00817c8083002c02080b5007a091c27681d10afe0044064800b016a02dc00582390996017c17886d30286034c24c80c7028e4bf4994933723660ba459b8ba90d62184c31481bf29961c3a064c00b016a00f427680c881a724fc0138ec0816f08e4b2e8356815b081c4c34041815a004405b8041001608d417780cd857a38ba020c027008102de0568011160a1464163844b27f902b6013800b001a39e405693ef08d102b600682ca8153009c005818727de392a020c00b1d124fbc1cf40118022010401386250c5a002c051c0a31e59010600589090016004411a93ef04cd00461d2800b1212061a006c00d002202b2018c3d728f64c046b44011801a18b401380111e590036006800b086244842b993ef07a60044001804100e203bc20780bc802302dc066800b01520f4c0068431224215cc00193ef008203bc1f880110062050421089e3114a19640ae96491d9503360068011016e000c4f188230f2a3f64a5b40b780620034001800b01524fbc0398f7c815b0034001833e8153009c006803100063d9a018c62500160034051803100220034001802725b20d62018c6250016003401880a3a7de0292018c02700623d8202ec15f2bc900c6312879100160f5c0524011801a000c018800b0022003c02e8ea3014601642189121127e119c71f40a3801a000c0058011001e07bc02ec00b001a0174008800f038e028a02ec00b0022003c01881c7001a000c02080a907a60164218805d23f22f3c07c91210ae6361c1fa931301fa00cc16a843f0c4a18a475a838704561bbc87d82ad03460b5c9ba40a980160044007821a802300c4008800b016a42d40068003060602240548245004e24fc14e40a9801602d485a830305ea002c05a90b50606189449f80272c823bfa008c00d0006395400681c70022028e0dc8234802300340018011001600c428c82c7001a000c10d805907a647e4020843122424c4c2b98d8707ea0b5407e8bcf038e1b4c05183d300b203e464e822b2c7643ec088937481471c142938c5a8063002c988800b233a002c0138909001a000c0e48e8c80233d243128e74801b028c00880270746028c01880a90146002c2f6800d0a32107c2868e4b068210d2006c00d08aa082405640a98152028c81740a98016467400640a380164c440064073881653cc2e7820d1b0d00c6310861300623eba007c0b52cb50036007800c809b05fc7d8403180161884018400f809a003c006c00d0023009c7b4400f8c260cfc006c01100164ac4006800f00e6024e23d8fc080e7002c00892b1001e0034310814e801f004400583d3081a44f42a88549281e110c06a92b1001a003c035805901f2010405e804d012604dc0394093812628e47e34093884218cc6b1906880e704c40a1967903ba3baa008c00d001e024c008802f1f990046007800d03c5003e0068093002201cc049800d001610bc00b83d300b20f242318011001e05040518fcd0a26002c02083d300d6016407c80bd249e48543d384210222058489e9489220a0fc406f80d9265229a453d8f23221a08fc0ba848902be0a44a4640a38126003400580170022144c007814100160f4c02c842f0792118c020806b01f202f492792150f4e044489e9489220a0fc406c932914ea188426e81cb1db9003e00780118016005c00680bd01a9003e0058017001a024cabd400d801a003c0268f7e801f00340498f7c801b003c049800d0022002c051940f088603dc7c340a3828201641e9906b01ee110c51083ed03620f22008c011009b002c95881808023024c1a8800b001e0f4c02c81d12246) (q (ReplayFast.packedGroup 6 0x7ca07dc00b03fa0144a5b879b0f0a07f42da8f57044a46aa00ac0b1014a01840058015233a021206ec1e325ae0582058c0dd0162002c04291e700a102c606e8207010a002c21682251a2246e40ff81f10dfa341c3d080b102ba057c8aa815881bb081c07d811500c2103402c94f30a9205cc092931303360a9c06e4173801601447908158822b03ec988806081f73d1c07a408987da0ff42e7400b8112002c07d8d0d01090226006800b085a042c11b81ff01f6143c0a18089022a4b9c0ae8159277601b20b6c20b028904f624c91e913d9045697191fc811304dc1a5400b8016022400680fb00c2094c05a965d03fe050c2f6850f088e10b40f380f50b6a05cc7398053027a121441a883102b24bf43c2880517da0b641d481f124f903ee0d580508017022400581f7022a03ec177812b15b6183c0f440fb83560332005c00d0bda02d4b2e90bb03fe002c287814303ce2cf419440b3826e057c92e87088113097403081c7085a17bc01f8089005e060404685ed016a0684b2e85b503fe050c369818304a6067c0299221027a061c0ba84992776051c063816d02d64cdc19a822516bd02260598089001902ce250842d0bde00342f680b5046e103c07d94ad03fe08a4287825f00a602cc0f5824902f9097e0f18035024102ce11280b284bb00340d5818d019a02242f6800a82e710b42da86d302e5096e307811a830717b40d0860f0305020e0a3808284af000c160401f853e007a123d0b3048d004e11c801284ab08e4a144253816a14c2128cac900e9093609d80a8849708944a942498b6a04f2123d0e72126006a103c60f03cd07ce00a808483570034004c1f3001242ec9e080bf040e01d2004c1ab0086087c0ff93c103e200220f9c03d1212091c12481f305e201d2124c06b013607ce0ff8d1703cd026e0f98008804f0bc40af8135004e2d1404d4009885a00240ac424792121854035424582ce053a11fcf4701b508ee30d80db27d6047a11ac06b215203d2004c5bb001102ce30788770166527a089c42d009608d2079c0f3022508d68fa94da801304d400440c1892603020dec15d02be06f2119c61503cd001e00382aa845f001c25a422d800e54c2115c00704a508a600382d2844f001caf3421b800e326210bc00720a108360038ce28413001c6b841ff800e3d020fdc0071d3107e60038d5a83ef001c6d341ef800e38da0f6c0071d3907ae003904a83d3001c70541e7800e3dca0f1c00720390786003904483bb001c82941db800e3ee20ecc0071f3907560038fba839b001c7d941cb800e34c20e4c0071d250716003903c8387001c6b541bf800e40ea0ddc007208106e60039038836f001c74a41b1800e41220d3c0071c0d06860038ff4833f001c7f2418d800e3fba0c3c0071fe106160038ff88307001c7f94181800e35120bfc0071fed05f60038f0882eb001c7774161800e3c2a0adc0071e1905660038ec282a3001c670414f800e3c1a0a2c0071e0904e60038f0e8257001c6dd4121800e3bea08fc0071da9046e0038fb6822b001c7044105800e410a07ec007209d03e6003901881ef001c6fd40f5800e3d7a078c007203503be0038e8681bf001c80b40db800e3ea206cc0071ab9034e0039020819b001c70240c9800e383a054c0071bbd024e0038c9a810b001c7a8406d800e3dba035c0071e5d018e0038f7680c3001c6e74051800e3db2026c0071ee900be0038e7a8043001c7304011800e3a5a006c0071c99002e003903b0c1e40f2003c02100c201440108421000e003431a804d005e501c28384cb0022000c0058f7f02563b32026c01100063e52017c051000e008400880031efe22347c3402795062ec2010c02700a2549c01080070022000c7c340278042001c00680272a2e03d44104027800e008406f400d8022003400380ee804300840038027001600bc0088003127e0af47664027804e00440018f68805f0034003819f01e10086265800d000e004400180210afe013401780f11d4a545c10e82fb0a8100be217800b00b2033c0068007002201ac20880d9091a00ba026c00d000e009c00880031d1e409c7d884150c6a03dc81b4021801a001c00880030126009c003800d0042002c02c842f019e123406d40218022000c026400d80420034030c141232a0142006c02100221084006805100c6018404285190076004447b843503e2208c68386f100d9018e003801100063dfa030c021000e00440018015111a54ba028c011000600340038f5a8043002c00885ed00c6001e01080070151008602882cd004218840038f3080a3132c0288007004218842108f311c8a4e2453f88a501a5014631080c9000f1864028801500c20144010800d1ea63d540c293d9000e1e4c9d640618c32014400a8051001a00840058619004e3d4c0528f4f0b76484415e8ebe80a3002c00885ed00a20e5c03080211c9e06147284061801600442f68021046a002c30c84211c9e02949c488a50199008607e80f900c2146407c80210c32009c006800b1eaa02947a7816703a20f5402c8bd50f4a1eec01f8087020e043c12481911d7e04c44e640f981f203f601080a98c42108479980a90a0e4efa07cc00b002217b401081a11ca1014600580110bda0034724402180a21874310801100423cec446862101930034795402180a2186400a861d0c32) (ReplayFast.packedGroup 6 0xa9c0eb801e80bb05c4010800b1516014e292804f8e6a004a025c1b7030e476c082404997c6037a021c5030a1e06e201ed11b022e04ba01cd26b03c500de0c38bef033d004631380108053080c17c400b80d6001400581c7009200a4046841307422ffc0218155071e087c28f81ff060e0bb40ac819d00c500a6005804900522424030803900d900ce0478433006500a6005804908262ffc0218155043e0e04042807503fe0554021808d08aa481ca6381710042077c0149455273e431ca4280f30592056409a8b17162a0bcc589402983fe006ca698029006e04d4085812a806f2c0457e847115fd008e22a815710c64acc8b2828519d100262058008801701ac028800b006e00040248023042e02d428783a30002597401e804f03fd008e1d18023007a0bbc0b0403d816a597401e80c7028e027c24c9329025a0ba43238b0f04d2469a011c4470a1e02d4b2e81ff1ce620c440d882d1016050c36982ef096614dc59e850f03a24fbc01185a90abe504407a4023816a597401e869d0906041c040802302b2534c8e5403780a200d668680608017002c0354031881e4fbc2e7400f881e00c2005c00b006e00d40e281c9031a02d485a800f060607fc06f842700a659040b64035806e002c01a81fb034202d485a800f060607fc0f1964102c20b7407340358a1e00dc02480b50096017404f965d02ea00d40ff405d816a143c85a800f060607fcb20822d04be0c2c1cc84270665012e2878001009605fc05a965d03fe10cc01e803502ea031c24c94ad028e4eec97e83f3265205ac8d981a903662c3cb38864e809702d400796410095013e01a815a809707fc287803502b10126005800c808b4b8c9ad4037806e071401b800b03f606840f4810b0096103c00082170a1e1ee40b08abf03fe050c4c6830703c100de00280850092002c01b80cd03ee143c207823703fe0c1c01a812a806f0144006840f008a013c0988036809f103c287810b046e07fc183815902be548c1c14049801614840368049019a07dc10d809302ce08dc0ff81432906013c41782868093014496687a125ce04c42158503090e050c0ff8abd017223149a34037814e050c05640338742124c047844f03c900be099810b006e58ac02e4017806e38e2005c00b0746005c08181da802f00bc005803b0002005c0bd81d5023e04cc96b92bf014500be005803b0002005c0bd81d5005e036c0fe9529012a09dc0e6402fa7de4aec08d4017801605ec00b402b837e4fbc06f400b8016079a013c15f06aa1edc02e400b8056002c042802700a23e3403981fd005e025c0998158805f1e4c84781591a8603d2013c14121be001401f8793211a009c0ff802f0066056403e80f48067022402c91210ae64c4c6c383f50066030c6068158805f423c0638149005e16e4140806d252203d2017c0890175009e3cc87cf0282143c5c78e73004e14dc22183f318c1009e3cc87cf0f2605042878027171e39cc1e98537088631841f694d101e900ae0f3806b0016071c042919d00ee00ac8ce81070f261e643e78051007e0f5c0e880870092423c96d898b000a591c2bf802703fe00bc08c822700fa4d6c0ae805e805f423c07c807d26b605740174077a33a00ac0e883d7038e591c8ce87930f321eec3e78051000a4fbc1eb850f0282009c02e819103fe05740b3802f0232017eb248158805f03e40a785b90732109c9869648805710dc0284027827e143c5c7808b1ce5005e00b80a8804b04cc0b040178216253a005c061006e4b043c687952be2079a004cb21005500160268001804a002c2f780171592001400082310012073411181ff045e05141ba80268003002c00084470a1e00140128017159207fc04d842d005e047a002c025002e002c2f7825104620894028850f028e0944564841503fe050c5ab85212776137c002402f8b7602ca012c02503cd005e000801717d60032012c615002f002c035400595920b6a000c001004a00bc0428223159207fc1ba800501224ac40d580170c3606fa00bcac903fe050c1ba82230a1e02ac13a84a1000a4ac42f780a5215201dc00b805f024101de02f814e800b2b24002800b15b601dc09583050a1e02aa017c001004a034409d802e81a3002c00280d12562186c05240d1849a07da03bc0bf21760332012c233000100860af8244802b0bc4003821904fd000600a800100160764010800b000a02a40e580d12562046c2878ac91e52050c02f811f0912057c676842d0bde08ec14882ff002e503c3ec826b032614840b88f3b06e201dc03c86df01c200945e2405f801617bc0a38231044a08d45ab80170a410056000800b03b20054010c00b012206ac0e640158016076c28785b5000a02a4216825b081e072c67683d728f635a422180b3069e047a000c001000a002c2f780a903b202f495880d5047e046a000c00b0042002c00081da800b044c07d808500be002c05f800521760032002c0050216017c216800d00a22b6c00a400580be002c05f811524521e843d187cb0f1e4b040028173216a07c484f4173a4521e843e58223267607ea08ac10b00be002c05f842d039a008466d840f295a047a00accdb02b1002e005801501f7042c216824a8163042c2878f64815f146c28781ba800310b41128f5703fa001400080ae802b005405880610016029407d81e72562))) (q (ReplayFast.packedGroup 6 0xcdc8b74033807e500418d801d00bd008e24c84330e3e32740d9803c803f0f640a3803f01420fcc2ec9329018e023c61592eb016e084200cc0c70472016413e801f00320fcc010c4992626344c0d6803c803310cc02c80cf0932051c99492fd2776031c01f8307014e5004190846b0031007e02c827d0866033c9dd816b0932051c99480c7011e00fc05085d907e608449899401003a344a009c0110012002c11c80bd0026023c20b83a1003e05240ff8255042a0dd42688aa305162c941c589ed052a074c88d81ae803f105c11c80bd093210cc063808f007e4dbc5319329056a05aca00821316761344107801d238606ba009c08f082e0e84219823927de00842878013003e052429381ff0e0a0e4409e82eb02d100860e4818d038a476c0df401f811e105c1d08239002605240ff8255042a0dd45558aa305161dbc592838b058a05e2009c43300b2033c04796730932031c5319329056a05aca0082ad04262cec5cb84dd15550046004800b0472148400881470026010c12b808106f6007c1f8920b04f64ca4596930922162a5c99e8c4f18a211e4581401f84ae010c04f81470a42031c01f80a70106090c088806900f609f420183f9189a05942e6806e8037091c1ec8b930c5607aa009c09f028e016413e8013241609ec994946b051e05da009c059018e00fc24d824300f6016a008c0090a42031c0058239017a00ec057801127de02041bd8acd07222f840a49401154e0b8c1c940118066004a004c00b0472002405f90bb00221e44903840b062e006c246802100ea0f841098b3b003e168c2cf88a1156206bc161873f15690086004800b047202fc85d8011062e006c22a91ff00460084019c62b0c6207aa011d0bb0472147c035401b801608e405f805d0a06069c0f08029036d00460058239001202fc85d80110036008c1ed807500420dec28d8acb17c200941ed8239017e42ec03f8033151100960fd8161005e07a2011c00b001208e405f90bb0022006c01280228067057c0de8029025500962468433040a08e405f851f03821fcc38f846308c205bc14d836b008201cc306401b8022002c11c8009017e42ec00d80230a3e0a8412c955701de03dc12782f88037052c9b78011001608e400480bf2176006c011c0210c5607ec0f481f505f100860ee80c9005207b200dd15502961234219851f229200cc92983e314de2b640c4818b14ba462c5654011801608e400480bf00220174281851b04ae06c2008c00b0472002405f90bb0296455450c80cb01fe040409383db00ee00dc52e8ad7021611cca1281f68013002c01f80110f22115400d8433091a002410280212176531c928807b00450086219840b001246749888455007e08e405e80751662007c1bd80250042055c1c8821504aa2a8a010c239017a123406284c1004205bc270836100cd00960af808a80432a34530862b004a08aa00fc1dd01a62f8c0f6401ba33a4c4490384550f22002c060801f02aa42ec062807b061e006ca6a80530619007e0058239017a017428181b703c2053c07c82030059004601f800b002202340aa841300960084219848d07420ae4027801f040a018c28d808b02be021c95995b90111022e31581608113104c0aa808d089e45ecacc86850035021e1bd8107032a1ed4847935b0c56078a00fd2ff2cee007c16c820926da0362027c48d0245008620993c12176055400580d7004205c4027852501020dec28d8bbd06fe130c26285cd0fca06d2040c1b117de034a025c01108264f04046800b0472194c2188059019e012c24683a10572113c2e192f72b321ba4108404b8022194c2188059019e007c9f793c121760554005802102e200ec292824700260dec28d8bbd17860dfc3a58bc48077013c005401f8826023497f80d7224e0c1c24c82e5089d0046008804b003e07ec0d0803b01b9007e005801f0022012c03a862b010101fe040837b099608e405e800102ba05bc03f834706d60d841b387290212043455b8ac515aa088413786b70d1e1f7c1bb40818272034c0c292b703d901fe03f837b032a1edc3da8795211e4d6c0cf8b3901dd01fe09c80d303da04cc0224075847202f428f82a100d71fcca1e81ff168a001c8b9404b8022007c0058239017a00fc0a580c700ee01ac28d804b01ca110c15080748097052c063804b00c501de0fd81a12502078a035d2ff22aa031c0a5803f047201ac07280e308860a84943838d064601d403f8289092101d60c2942503d901ae0a580c7009618ac031404b822200fc28f82a1287a130c07586ed21a1004600f800b03ce08e405e804b0866016406793ef0022146c03581c108c601d2025c43300b2033c01f804b00ee0202035c06b03d901d627a81c10fe611840b7829b06d60104689807387820472020c48d0866101c1f985c5008100462198059019e4fbc11c80bd007e01d4040807700220704231807280ef1234047814b018e455499480e3034a05ac4bd4075a7de08e405e810f00960044039c51f0fe605bc1b5821d15750046008862b00d706148ed80fc80bf2aec1208acc80970444087843300b2033c246803f011e052c0639155265209f4b3982ad056e15d45cb81991a26118404c401f803e012c0f08bef03c5012e005862b0025007e0058239017a4fbc00f805d0a06012c0f0401fa2aa4bfc50c8b2d06ce) (q (ReplayFast.packedGroup 5 0x4a2007c0110012002c011801303fe08a400a808d0062009c287800f02c2078c0af848904c6109c148400f881e02340ff820105fa019401583a100360544106800f003900ae0b8852100f2053a013c375028a037c0af8d430f461e9440787bb299e54b40c7401583fe002c11c80bd0029004e0118011008e00240058013011a103c0188153014e0144287802702c2078c0af8137091200ca013c153008e103c053808d02b2057c09b8489004e0e8401580339a8603a402287a10186041c8ae82f7164d00ae06c81f9001e00ca013c1710a422c7a009c023002200240058239017a004c287802b03f60584013807d020e493c0f1402b8016008c0048239017a004400980710a1e08e4109823d02b22aac0af8a8128f22aa400684890a1e009c23984f2802707143138012804700440238009001608e40478023081e00c40a380a7005607fc918830706ea14840218083093a42c401a814316f62e548d786d3163e059c0f0403581be2fbc0dc402b8046051c9b7808f002200c4004800b232e014401a802b03c64d340f04035828e465c023840f014e5904063844905660c842e191a701c6486c03482a903360492015c14726de011c20780a70472020c1fc84031856003c01580338c4e03c2015d34d00d9008e008800b047202f401181ff06ea001c015850f028600cc0fd94b70f321eec0cb8107249e00e2019c1ff000e0dd411c80bd0da600b411c8214805b2a8c5558579156500ae00480508047079c0058009002208e405e8149004608e4109823d14ca00a60a0800c804708e40e481c500e20122008c0090022014401a8084804302c40f4401f8392071401480cc80230024008805102b20bbc042401d8c4e05f200dc383105e098a00cc627037d004e0e481c504060724015802d0289004601f8009001608e404780c7002210cc24c8013028e4eec9b7932902d6006400f801b004202bc29391492386008c04e801d022259c4a0092ab01c651ac89983910ab64a1c27495c9039d007611c910b003a073a011d3bb02d612640a39329086645248e192fd018e00fc18380a728020c8415691a701c615bc54b807b0b5d00869dd84330e3e00841f9814c80431c7c9dd816b0932051c99480c7011e00fc1839401041e0ab400e960a8037051c9b780190042149c00d81dd0c4e03f2010c14726de08e438f802307e64eec24c814726524bf421980c71856008413e805700aa446c43a940105d1008e24c92fd028e031c01f8307014e0c9c190831b234e038ca5f81a2803f051c9b78019277605ac24c932925fa10cc063808f007e08e405085d907e6007c01180af0a4e45248e18a9b0066) (ReplayFast.packedGroup 3 0x500060004026800b04720024008800f017e00340ff80072c8242d411481f10026143c00a87b70f5a1f2c00b834d02c1005e8ae86d306b6176a00ac50f294a098c09540138386071401380ed0031001e005800d03fe0dd400780090026001c01081fa800f00340058239001e02fc0ff8375000e0024009850f0da60854016401383fe0724066813f002d00360058239001e02fc0088163001e0024005801f0a1e004c012800b0012003c00f80130a1e0054006802f00c100560f7820302560be40f7401380160024007801f047200a40a482131676)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38475 : (runProg 6 (evenMask 217) (s38475,get4 s38475 0) p38475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h18 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s38475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7757,(R u1 Z3 1)⟩,⟨Z1110,(R Z4572 u36 36),Z1110,Z1110⟩,⟨(R u101 Z1899 101),Z5410,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2852,Z6854,Z2852,Z2852⟩⟩,⟨⟨Z188,Z3877,Z188,Z188⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4769 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2242 44),Z5852,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),Z6998,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4112,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1508,Z4934,Z1508,Z1508⟩,⟨(R u44 Z2441 44),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3206,Z7367,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z783 16),Z4324,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1636,(R Z5150 u36 36),Z1636,Z1636⟩,⟨(R u56 Z2648 56),Z6662,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3321,(R (R Z7556 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3689,(R Z7775 u104 104),(R u65 Z24 65)⟩,⟨(R u7 Z1154 7),Z4626,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5479,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u56 Z2869 56),Z6877,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z295,(R Z3990 u8 8),Z295,Z295⟩,⟨(R u91 Z1387 91),(R Z4801 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z6018,Z2329,Z2329⟩,⟨Z3074,Z7023,Z3074,Z3074⟩⟩,⟨⟨(R Z643 u5 5),Z4160,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1531,Z5067,Z1531,Z1531⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z6392 u18 18) u82 82),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3246,Z7394,Z3246,Z3246⟩⟩,⟨⟨(R u27 Z945 27),Z4398,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5185,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2688,Z6720,Z2688,Z2688⟩,⟨Z3384,Z7647,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7807 u104 104),(R u65 Z65 65)⟩,⟨Z1206,Z4682,Z1206,Z1206⟩,⟨Z2112,(R Z5670 u36 36),Z2112,Z2112⟩,⟨(R u57 Z2923 57),Z6930,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4020 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u27 Z1403 27),(R Z4827 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,Z6078,Z2377,Z2377⟩,⟨(R u121 Z3142 121),(R (R Z7311 u18 18) u82 82),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4210,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1549,Z5091,Z1549,Z1549⟩,⟨(R Z2564 u18 18),Z6534,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3270,(R (R (R Z7514 u18 18) u82 82) u104 104),Z3270,Z3270⟩⟩,⟨⟨(R Z1013 u18 18),Z4464,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1799,Z5283,Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z6776,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3508,Z7676,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3830,Z7839,(R (R Z163 u8 8) u36 36)⟩,⟨Z1241,(R Z4751 u8 8),Z1241,Z1241⟩,⟨Z2207,(R Z5780 u36 36),Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R Z6974 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4054,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1470,(R Z4869 u8 8),Z1470,Z1470⟩,⟨Z2418,(R Z6262 u104 104),Z2418,Z2418⟩,⟨Z3187,Z7342,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z728 16),Z4264,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1585 91),Z5114,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,Z6582,Z2600,Z2600⟩,⟨Z3293,(R (R Z7533 u18 18) u82 82),Z3293,Z3293⟩⟩,⟨⟨(R u21 Z1044 21),Z4528,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5354,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2797,Z6823,Z2797,Z2797⟩,⟨Z3575,Z7727,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z7761,(R u1 Z9 1)⟩,⟨Z1136,(R Z4588 u36 36),Z1136,Z1136⟩,⟨(R u101 Z1904 101),Z5424,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2856 u120 120),(R Z6859 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z192,Z3882,Z192,Z192⟩,⟨(R u27 Z1364 27),(R (R Z4774 u8 8) u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2285 37),Z5954,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),Z7003,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4122,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1512,Z5026,Z1512,Z1512⟩,⟨(R u16 Z2445 16),(R (R Z6377 u18 18) u82 82),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3210,(R Z7373 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u16 Z790 16),Z4336,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1650,Z5159,Z1650,Z1650⟩,⟨(R u56 Z2654 56),Z6676,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3341,(R (R Z7560 u18 18) u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7786,(R u65 Z28 65)⟩,⟨Z1181,Z4644,Z1181,Z1181⟩,⟨(R u37 Z1972 37),Z5508,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2873 56),Z6881,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3998 u8 8),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1391 91),(R Z4805 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z6026,Z2348,Z2348⟩,⟨Z3100,Z7027,Z3100,Z3100⟩⟩,⟨⟨Z666,Z4178,Z666,Z666⟩,⟨Z1536,Z5074,Z1536,Z1536⟩,⟨Z2488,(R (R Z6400 u18 18) u82 82),Z2488,Z2488⟩,⟨Z3257,(R (R Z7501 u18 18) u82 82),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z970 91),Z4416,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5192,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2695 u120 120),Z6725,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3390,(R Z7652 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3780,(R Z7811 u104 104),Z88⟩,⟨(R u56 Z1214 56),Z4690,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2129 44),Z5700,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2932 121),(R (R Z6949 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4026 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1423 91),(R Z4846 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2381,Z6094,Z2381,Z2381⟩,⟨(R u121 Z3150 121),(R (R Z7316 u18 18) u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4226,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1554 27),Z5097,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2573,Z6550,Z2573,Z2573⟩,⟨Z3274,(R (R Z7519 u18 18) u82 82),Z3274,Z3274⟩⟩,⟨⟨Z1022,Z4484,Z1022,Z1022⟩,⟨Z1813,Z5305,Z1813,Z1813⟩,⟨(R u56 Z2754 56),(R (R Z6795 u18 18) u82 82),(R u56 Z2754 56),(R u56 Z2754 56)⟩,⟨Z3517,Z7682,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z172,Z3858,Z7844,Z172⟩,⟨(R Z1252 u120 120),(R Z4755 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2220 u108 108),Z5799,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2949 57),Z6979,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4072,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1495 u85 85),(R Z4876 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2429,Z6282,Z2429,Z2429⟩,⟨Z3194,Z7350,Z3194,Z3194⟩⟩,⟨⟨(R u7 Z739 7),Z4280,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1592 91),Z5127,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,(R Z6605 u104 104),Z2623,Z2623⟩,⟨Z3300,(R (R Z7537 u18 18) u82 82),Z3300,Z3300⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4542,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1885 37),(R Z5375 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2803 u120 120),Z6830,(R Z2803 u120 120),(R Z2803 u120 120)⟩,⟨Z3591,Z7738,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z7765,(R u1 Z16 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4598,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1939 101),Z5445,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2861 56),Z6869,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z247,(R Z3974 u8 8),Z247,Z247⟩,⟨(R u91 Z1378 91),(R Z4784 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),(R (R Z5976 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7008,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4136,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1517,Z5059,Z1517,Z1517⟩,⟨Z2449,(R (R Z6382 u18 18) u82 82),Z2449,Z2449⟩,⟨Z3233,Z7384,Z3233,Z3233⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4352,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1656 u80 80),Z5171,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2665 56),Z6698,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3359,(R (R Z7564 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3745,Z7792,(R u65 Z33 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4662,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z1996 101),Z5556,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2877 56),Z6920,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4006 u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1395 27),(R Z4810 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),(R (R Z6046 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3105,Z7031,Z3105,Z3105⟩⟩,⟨⟨Z671,Z4188,Z671,Z671⟩,⟨Z1540,Z5082,Z1540,Z1540⟩,⟨(R u121 Z2523 121),(R Z6464 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3262,(R (R Z7506 u18 18) u82 82),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z979 91),(R Z4432 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1760,Z5208,Z1760,Z1760⟩,⟨(R Z2699 u120 120),Z6729,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3447,Z7658,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R Z7815 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1228,Z4708,Z1228,Z1228⟩,⟨(R u74 Z2152 74),Z5735,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2936 121),(R (R Z6954 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4038 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1427 91),(R Z4856 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z6100,Z2392,Z2392⟩,⟨Z3174,Z7333,Z3174,Z3174⟩⟩,⟨⟨Z707,Z4244,Z707,Z707⟩,⟨(R u27 Z1564 27),Z5104,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2584,Z6560,Z2584,Z2584⟩,⟨(R u56 Z3278 56),(R (R (R Z7523 u18 18) u82 82) u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z1034,Z4496,Z1034,Z1034⟩,⟨Z1847,Z5318,Z1847,Z1847⟩,⟨Z2762,(R (R Z6800 u18 18) u82 82),Z2762,Z2762⟩,⟨Z3525,Z7688,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z178,Z3862,Z7850,Z178⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4759 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2226 44),Z5814,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2953 57),Z6983,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4084 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1500,(R Z4896 u8 8),Z1500,Z1500⟩,⟨Z2433,(R (R Z6356 u18 18) u82 82),Z2433,Z2433⟩,⟨Z3198,Z7356,Z3198,Z3198⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4292,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1606,Z5132,Z1606,Z1606⟩,⟨Z2630,(R Z6620 u104 104),Z2630,Z2630⟩,⟨Z3309,(R (R (R Z7542 u18 18) u82 82) u104 104),Z3309,Z3309⟩⟩,⟨⟨Z1095,Z4550,Z1095,Z1095⟩,⟨(R u101 Z1891 101),(R Z5380 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2808 56),Z6837,(R u56 Z2808 56),(R u56 Z2808 56)⟩,⟨Z3603,(R Z7743 u104 104),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z7771 u104 104),(R u65 Z20 65)⟩,⟨(R Z1147 u82 82),Z4614,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1958,Z5463,Z1958,Z1958⟩,⟨(R u56 Z2865 56),Z6873,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z3982 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1382 91),(R (R Z4789 u8 8) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),(R Z5997 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7013 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z628,(R Z4150 u36 36),Z628,Z628⟩,⟨Z1527,(R Z5063 u36 36),Z1527,Z1527⟩,⟨(R u44 (R u16 Z2453 16) 44),(R (R Z6388 u18 18) u82 82),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3239,Z7388,Z3239,Z3239⟩⟩,⟨⟨(R u65 Z872 65),Z4368,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5180,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2681,Z6712,Z2681,Z2681⟩,⟨Z3376,Z7642,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,(R Z7803 u104 104),(R u1 Z39 1)⟩,⟨Z1201,Z4670,Z1201,Z1201⟩,⟨(R u121 Z2093 121),Z5586,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2881 56),Z6926,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),(R (R Z4012 u8 8) u36 36),(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1399 27),(R (R Z4816 u8 8) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2369,Z6062,Z2369,Z2369⟩,⟨(R u121 Z3132 121),Z7035,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z679,Z4198,Z679,Z679⟩,⟨Z1544,Z5087,Z1544,Z1544⟩,⟨Z2553,Z6491,Z2553,Z2553⟩,⟨(R u56 Z3266 56),(R (R Z7510 u18 18) u82 82),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z989,Z4446,Z989,Z989⟩,⟨Z1765,Z5233,Z1765,Z1765⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6770,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3471,(R Z7664 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,Z7835,(R u65 Z118 65)⟩,⟨Z1233,Z4730,Z1233,Z1233⟩,⟨(R u74 Z2163 74),(R Z5771 u36 36),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2941 121),(R (R Z6958 u18 18) u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4044 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1447,(R (R Z4861 u8 8) u36 36),Z1447,Z1447⟩,⟨Z2406,Z6248,Z2406,Z2406⟩,⟨Z3181,Z7338,Z3181,Z3181⟩⟩,⟨⟨Z717,Z4254,Z717,Z717⟩,⟨(R u27 Z1571 27),Z5109,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2591 u82 82),Z6568,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨(R u56 Z3282 56),(R (R Z7528 u18 18) u82 82),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R Z1038 u82 82),(R Z4516 u36 36),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5338,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2771,(R (R Z6804 u18 18) u82 82),Z2771,Z2771⟩,⟨Z3568,Z7702,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z184,Z3873,Z184,Z184⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4763 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2233 44),Z5829,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),Z6992,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4096,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1504,Z4904,Z1504,Z1504⟩,⟨Z2437,(R (R Z6364 u18 18) u82 82),Z2437,Z2437⟩,⟨Z3202,Z7361,Z3202,Z3202⟩⟩,⟨⟨(R Z776 u71 71),Z4312,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u16 Z1622 16),(R Z5138 u36 36),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2642,(R Z6628 u104 104),Z2642,Z2642⟩,⟨(R Z3315 u120 120),(R (R Z7552 u18 18) u82 82),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u21 Z1103 21),(R Z4562 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1895 101),Z5389,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2815 56),Z6847,(R u56 Z2815 56),(R u56 Z2815 56)⟩,⟨Z3616,(R Z7747 u104 104),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z7758,(R u1 Z5 1)⟩,⟨Z1111,(R Z4580 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1901 101),Z5416,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),Z6855,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z189,Z3879,Z189,Z189⟩,⟨(R u74 Z1345 74),(R Z4770 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5854,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z6999,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4114,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,Z5005,Z1509,Z1509⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3207,Z7369,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z784 16),Z4328,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1641,(R Z5151 u36 36),Z1641,Z1641⟩,⟨Z2649,Z6668,Z2649,Z2649⟩,⟨Z3322,(R (R Z7557 u18 18) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,Z7783,(R u65 Z25 65)⟩,⟨(R u7 Z1158 7),Z4628,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u37 Z1969 37),Z5480,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2870 56),Z6878,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z296,(R Z3992 u8 8),Z296,Z296⟩,⟨(R u91 Z1388 91),(R Z4802 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,Z6020,Z2341,Z2341⟩,⟨Z3089,Z7024,Z3089,Z3089⟩⟩,⟨⟨(R Z644 u5 5),Z4162,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1533,Z5070,Z1533,Z1533⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6393 u18 18) u82 82),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3247,Z7395,Z3247,Z3247⟩⟩,⟨⟨(R u27 Z954 27),Z4400,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨Z2689,Z6721,Z2689,Z2689⟩,⟨Z3385,Z7648,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3757,(R Z7808 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u56 Z1208 56),Z4684,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2117,Z5677,Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z6931,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z406,(R Z4022 u8 8),Z406,Z406⟩,⟨(R u27 Z1404 27),(R Z4831 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,Z6082,Z2378,Z2378⟩,⟨(R u121 Z3143 121),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4212,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1550,(R Z5092 u36 36),Z1550,Z1550⟩,⟨(R Z2567 u18 18),(R Z6538 u104 104),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3271,(R (R Z7516 u18 18) u82 82),Z3271,Z3271⟩⟩,⟨⟨Z1014,Z4468,Z1014,Z1014⟩,⟨Z1801,Z5295,Z1801,Z1801⟩,⟨(R u101 Z2738 101),Z6777,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3509,Z7678,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3835,Z7840,(R (R Z164 u8 8) u36 36)⟩,⟨Z1244,(R Z4752 u8 8),Z1244,Z1244⟩,⟨Z2214,Z5789,Z2214,Z2214⟩,⟨Z2946,Z6976,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z506 74),Z4056,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1476,(R Z4871 u8 8),Z1476,Z1476⟩,⟨Z2420,(R Z6264 u104 104),Z2420,Z2420⟩,⟨Z3188,Z7343,Z3188,Z3188⟩⟩,⟨⟨(R u16 (R u7 Z729 7) 16),Z4268,(R u16 (R u7 Z729 7) 16),(R u16 (R u7 Z729 7) 16)⟩,⟨(R u91 Z1586 91),Z5115,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2616,Z6590,Z2616,Z2616⟩,⟨Z3294,(R (R Z7534 u18 18) u82 82),Z3294,Z3294⟩⟩,⟨⟨(R u21 Z1046 21),Z4530,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5361,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2800 u120 120),Z6825,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3577,Z7728,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,Z7762,(R u1 Z10 1)⟩,⟨Z1137,Z4592,Z1137,Z1137⟩,⟨(R u101 Z1936 101),Z5431,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2857 u120 120),(R Z6860 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z193,Z3883,Z193,Z193⟩,⟨(R u27 Z1368 27),(R Z4777 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2291 37),Z5956,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),Z7005,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4124,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1513,Z5029,Z1513,Z1513⟩,⟨(R u44 Z2446 44),(R (R Z6378 u18 18) u82 82),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3211,(R Z7374 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z793 16),Z4342,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1653 u80 80),Z5162,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2658 56),Z6678,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3351,(R (R Z7561 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,Z7788,(R u65 Z29 65)⟩,⟨Z1183,Z4648,Z1183,Z1183⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5530,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u56 Z2874 56),Z6882,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z4000 u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1392 91),(R Z4806 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2350 u38 38),Z6028,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3101 u108 108),Z7028,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z668,Z4180,Z668,Z668⟩,⟨Z1537,Z5076,Z1537,Z1537⟩,⟨(R u57 Z2490 57),Z6454,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3258,(R (R Z7502 u18 18) u82 82),Z3258,Z3258⟩⟩,⟨⟨(R u91 Z971 91),Z4420,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5196,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2696 u120 120),Z6726,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3441,Z7654,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R Z7812 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1216 56),Z4692,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2131 44),Z5705,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2933 121),(R (R Z6950 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4028 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,Z6095,Z2382,Z2382⟩,⟨Z3155,(R (R Z7317 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨(R u74 Z704 74),Z4230,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1558 27),Z5099,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2578,Z6554,Z2578,Z2578⟩,⟨(R u56 Z3275 56),(R (R Z7520 u18 18) u82 82),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z1025,Z4488,Z1025,Z1025⟩,⟨Z1814,Z5312,Z1814,Z1814⟩,⟨(R u56 Z2755 56),(R (R Z6796 u18 18) u82 82),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3519,Z7683,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z174,Z3859,Z7846,Z174⟩,⟨(R Z1253 u120 120),(R Z4756 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2221 u108 108),Z5805,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2950 57),Z6980,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4076,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1496,(R Z4886 u8 8),Z1496,Z1496⟩,⟨Z2430,(R (R Z6353 u18 18) u82 82),Z2430,Z2430⟩,⟨Z3195,Z7351,Z3195,Z3195⟩⟩,⟨⟨Z763,Z4284,Z763,Z763⟩,⟨(R u91 Z1596 91),(R Z5128 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2624,(R Z6606 u104 104),Z2624,Z2624⟩,⟨Z3302,(R (R Z7538 u18 18) u82 82),Z3302,Z3302⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4544,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5376 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2804,Z6833,Z2804,Z2804⟩,⟨Z3593,Z7739,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,Z7766,(R u1 Z17 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4600,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1940 101),Z5452,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2862 56),Z6870,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3976 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),(R Z4785 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z5984,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7010 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4140,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1518,Z5060,Z1518,Z1518⟩,⟨(R u16 Z2450 16),(R (R Z6385 u18 18) u82 82),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3234,Z7385,Z3234,Z3234⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4358,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1657 u80 80),Z5172,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2675,Z6700,Z2675,Z2675⟩,⟨Z3372,(R (R Z7565 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,Z7794,(R u65 Z34 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4664,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z1998 101),Z5571,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2878 56),Z6921,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R Z4008 u8 8),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u27 Z1396 27),(R Z4811 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),(R (R Z6048 u18 18) u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3106 57),Z7032,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4192,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1541,Z5083,Z1541,Z1541⟩,⟨(R u121 Z2529 121),Z6472,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3263,(R (R Z7507 u18 18) u82 82),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z980 91),Z4436,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,(R Z5212 u36 36),Z1761,Z1761⟩,⟨Z2700,Z6730,Z2700,Z2700⟩,⟨Z3449,(R Z7661 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3811,(R Z7816 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1229,Z4724,Z1229,Z1229⟩,⟨Z2160,Z5737,Z2160,Z2160⟩,⟨(R u121 Z2938 121),(R (R Z6955 u18 18) u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4040 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1428 91),(R Z4857 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R (R Z6237 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3178,Z7334,Z3178,Z3178⟩⟩,⟨⟨(R u74 Z714 74),Z4246,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1565 27),Z5106,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2588,Z6562,Z2588,Z2588⟩,⟨(R u56 Z3279 56),(R (R Z7525 u18 18) u82 82),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z1035,Z4504,Z1035,Z1035⟩,⟨Z1848,Z5328,Z1848,Z1848⟩,⟨(R u56 Z2764 56),(R (R Z6801 u18 18) u82 82),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3545,Z7691,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z180,Z3864,Z7852,Z180⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4760 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2227 44),Z5815,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2954 57),Z6986,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4088,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1501,(R Z4901 u8 8),Z1501,Z1501⟩,⟨Z2434,(R (R Z6357 u18 18) u82 82),Z2434,Z2434⟩,⟨Z3199,Z7358,Z3199,Z3199⟩⟩,⟨⟨(R Z773 u80 80),Z4296,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1618 16),Z5135,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2632,(R Z6622 u104 104),Z2632,Z2632⟩,⟨(R Z3311 u120 120),(R (R (R Z7543 u18 18) u82 82) u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u21 Z1097 21),Z4552,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1892 101),Z5385,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2810 56),(R Z6840 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩,⟨Z3613,(R Z7744 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R Z7772 u104 104),(R u65 Z21 65)⟩,⟨Z1148,Z4616,Z1148,Z1148⟩,⟨(R u37 Z1959 37),Z5474,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2866 56),Z6874,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z287,(R Z3983 u8 8),Z287,Z287⟩,⟨(R u91 Z1383 91),(R Z4792 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R Z5999 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7014 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4152 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1528,Z5064,Z1528,Z1528⟩,⟨(R u44 (R u16 Z2454 16) 44),(R (R Z6389 u18 18) u82 82),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3240,Z7390,Z3240,Z3240⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4372,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5181,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2682,Z6715,Z2682,Z2682⟩,⟨Z3378,Z7643,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R Z7804 u104 104),(R u1 Z42 1)⟩,⟨Z1202,Z4672,Z1202,Z1202⟩,⟨(R u121 Z2096 121),Z5587,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2884 56),Z6927,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4014 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1400 27),(R Z4819 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,Z6066,Z2371,Z2371⟩,⟨(R u121 Z3136 121),(R (R Z7308 u18 18) u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z680,Z4204,Z680,Z680⟩,⟨Z1545,Z5088,Z1545,Z1545⟩,⟨Z2558,Z6510,Z2558,Z2558⟩,⟨Z3267,(R (R Z7511 u18 18) u82 82),Z3267,Z3267⟩⟩,⟨⟨Z1008,Z4448,Z1008,Z1008⟩,⟨(R Z1786 u36 36),(R Z5248 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6771 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3472,(R Z7665 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,Z7836,(R u65 Z129 65)⟩,⟨Z1235,Z4732,Z1235,Z1235⟩,⟨(R Z2164 u108 108),(R Z5772 u36 36),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2942 121),Z6971,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4046 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u21 Z1449 21),(R (R Z4862 u8 8) u36 36),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2414,Z6250,Z2414,Z2414⟩,⟨Z3182,Z7339,Z3182,Z3182⟩⟩,⟨⟨(R Z721 u80 80),Z4256,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1572 27),Z5110,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2592 u82 82),(R Z6570 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3283,(R (R Z7529 u18 18) u82 82),Z3283,Z3283⟩⟩,⟨⟨(R Z1039 u82 82),Z4520,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5342 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2778 u38 38),Z6819,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3570,Z7719,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4765 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2235 44),Z5837,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),(R Z6993 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4098,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1505,Z4925,Z1505,Z1505⟩,⟨Z2438,(R (R Z6365 u18 18) u82 82),Z2438,Z2438⟩,⟨Z3203,(R Z7362 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z778 16),Z4314,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1626 16),Z5141,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2644,Z6654,Z2644,Z2644⟩,⟨(R Z3316 u120 120),(R (R Z7553 u18 18) u82 82),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u21 Z1104 21),(R Z4564 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1896 101),Z5403,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,(R Z6848 u104 104),Z2824,Z2824⟩,⟨Z3617,Z7754,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,Z7759,(R u1 Z6 1)⟩,⟨Z1115,(R Z4582 u36 36),Z1115,Z1115⟩,⟨(R u101 Z1902 101),Z5420,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2854 u120 120),(R Z6857 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z190,Z3880,Z190,Z190⟩,⟨(R u74 Z1352 74),(R Z4771 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2276,Z5866,Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z7000,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z560,Z4116,Z560,Z560⟩,⟨Z1510,Z5021,Z1510,Z1510⟩,⟨Z2443,(R (R (R Z6371 u18 18) u82 82) u104 104),Z2443,Z2443⟩,⟨Z3208,(R Z7371 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z787 16),(R Z4332 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1643,(R Z5154 u36 36),Z1643,Z1643⟩,⟨Z2651,Z6670,Z2651,Z2651⟩,⟨Z3326,(R (R Z7558 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,Z7784,(R u65 Z26 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4632,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u37 Z1970 37),Z5492,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2871 56),Z6879,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z297,(R Z3994 u8 8),Z297,Z297⟩,⟨(R u91 Z1389 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,Z6021,Z2342,Z2342⟩,⟨Z3096,Z7025,Z3096,Z3096⟩⟩,⟨⟨Z647,Z4164,Z647,Z647⟩,⟨Z1534,Z5072,Z1534,Z1534⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R Z6394 u18 18) u82 82),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3251,Z7396,Z3251,Z3251⟩⟩,⟨⟨(R u91 Z964 91),Z4404,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1732,Z5190,Z1732,Z1732⟩,⟨Z2693,Z6722,Z2693,Z2693⟩,⟨Z3386,Z7649,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R Z7809 u104 104),(R u65 Z68 65)⟩,⟨(R u56 Z1210 56),Z4686,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2119 44),Z5678,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2930 121),(R (R Z6947 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4023 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1421 91),(R Z4838 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2379,Z6086,Z2379,Z2379⟩,⟨(R u121 Z3144 121),(R (R Z7314 u18 18) u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z691,(R Z4216 u36 36),Z691,Z691⟩,⟨Z1551,Z5093,Z1551,Z1551⟩,⟨Z2568,(R Z6540 u104 104),Z2568,Z2568⟩,⟨(R u56 Z3272 56),(R (R Z7517 u18 18) u82 82),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R Z1015 u18 18),Z4472,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1811,Z5296,Z1811,Z1811⟩,⟨(R u101 Z2740 101),Z6778,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3510,Z7679,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3837,Z7842,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1249 u120 120),(R Z4753 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2217 u108 108),Z5793,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),Z6977,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4060,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1483,(R Z4874 u8 8),Z1483,Z1483⟩,⟨Z2424,Z6270,Z2424,Z2424⟩,⟨Z3192,Z7347,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z731 16),Z4272,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1590 91),Z5116,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2619,Z6598,Z2619,Z2619⟩,⟨Z3296,(R (R Z7535 u18 18) u82 82),Z3296,Z3296⟩⟩,⟨⟨(R u21 Z1057 21),Z4532,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1879 37),Z5366,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2801 u120 120),Z6826,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3579,(R Z7733 u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,Z7763,(R u1 Z11 1)⟩,⟨Z1141,Z4594,Z1141,Z1141⟩,⟨(R u101 Z1937 101),Z5432,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2858,(R Z6861 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3884,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1371 27),(R Z4781 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2304 101),Z5966,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7006,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4126,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1514,Z5033,Z1514,Z1514⟩,⟨(R u44 Z2447 44),(R (R Z6379 u18 18) u82 82),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3219,(R Z7375 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u16 Z796 16),Z4346,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1654,Z5163,Z1654,Z1654⟩,⟨(R u56 Z2660 56),Z6684,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3352,(R (R Z7562 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3742,Z7789,(R u65 Z30 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4650,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5532 u36 36),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u56 Z2875 56),Z6883,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4002 u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1393 91),(R Z4807 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2351 u38 38),Z6038,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3102 u108 108),Z7029,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z669,Z4182,Z669,Z669⟩,⟨Z1538,(R Z5078 u36 36),Z1538,Z1538⟩,⟨(R u121 Z2516 121),Z6457,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3259,(R (R Z7503 u18 18) u82 82),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z973 91),Z4424,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),(R Z5198 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2697,Z6727,Z2697,Z2697⟩,⟨Z3443,Z7656,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3784,(R Z7813 u104 104),(R u1 Z92 1)⟩,⟨(R u56 Z1219 56),Z4700,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2148,(R Z5710 u36 36),Z2148,Z2148⟩,⟨(R u121 Z2934 121),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4030 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1425 91),(R Z4852 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z6096,Z2388,Z2388⟩,⟨Z3158,(R (R Z7318 u18 18) u82 82),Z3158,Z3158⟩⟩,⟨⟨Z705,Z4232,Z705,Z705⟩,⟨(R u27 Z1559 27),Z5100,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2579,Z6556,Z2579,Z2579⟩,⟨Z3276,(R (R Z7521 u18 18) u82 82),Z3276,Z3276⟩⟩,⟨⟨Z1032,Z4490,Z1032,Z1032⟩,⟨Z1815,Z5315,Z1815,Z1815⟩,⟨(R u56 Z2757 56),(R (R Z6797 u18 18) u82 82),(R u56 Z2757 56),(R u56 Z2757 56)⟩,⟨Z3521,Z7685,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z175,Z3860,Z7847,Z175⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4757 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z5808,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z6981,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4078,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1498 u85 85),(R Z4887 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,(R (R Z6354 u18 18) u82 82),Z2431,Z2431⟩,⟨Z3196,Z7353,Z3196,Z3196⟩⟩,⟨⟨Z766,Z4288,Z766,Z766⟩,⟨(R u91 Z1597 91),Z5129,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,(R Z6612 u104 104),Z2626,Z2626⟩,⟨Z3303,(R (R (R Z7540 u18 18) u82 82) u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4546,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1889 101),(R Z5377 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2805 u120 120),Z6835,(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨Z3596,Z7740,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,Z7767,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1145 u85 85),Z4604,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1941 101),Z5457,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2863 56),Z6871,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z3978 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1380 91),(R Z4787 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z5986,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7011 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,⟨Z1519,Z5061,Z1519,Z1519⟩,⟨(R u16 Z2451 16),(R (R Z6386 u18 18) u82 82),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3236,Z7386,Z3236,Z3236⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4360,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1658 u80 80),Z5176,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2676,Z6704,Z2676,Z2676⟩,⟨Z3373,(R (R Z7566 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3747,Z7795,Z35⟩,⟨(R Z1199 u71 71),Z4666,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5579,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2879 56),Z6922,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z391,(R (R Z4010 u8 8) u36 36),Z391,Z391⟩,⟨(R u27 Z1397 27),(R Z4812 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,Z6056,Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7033,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4194,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1542,Z5085,Z1542,Z1542⟩,⟨Z2537,Z6484,Z2537,Z2537⟩,⟨Z3264,(R (R Z7508 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z982 91),Z4440,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1762,Z5215,Z1762,Z1762⟩,⟨(R u37 Z2703 37),(R (R Z6765 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3469,(R Z7662 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,Z7833,(R u65 Z116 65)⟩,⟨Z1230,Z4726,Z1230,Z1230⟩,⟨(R u74 Z2161 74),(R Z5754 u36 36),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2939 121),(R (R Z6956 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4042 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1429 91),(R Z4858 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,(R (R Z6238 u18 18) u82 82),Z2403,Z2403⟩,⟨Z3179,(R Z7335 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u74 Z715 74),Z4248,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1566 27),Z5107,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2589 u82 82),Z6564,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3280,(R (R Z7526 u18 18) u82 82),Z3280,Z3280⟩⟩,⟨⟨(R Z1036 u82 82),Z4508,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1854,Z5331,Z1854,Z1854⟩,⟨(R u56 Z2766 56),(R (R Z6802 u18 18) u82 82),(R u56 Z2766 56),(R u56 Z2766 56)⟩,⟨Z3564,Z7693,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4761 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2229 44),Z5816,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2955 57),Z6988,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4092,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1502,(R Z4902 u8 8),Z1502,Z1502⟩,⟨Z2435,(R (R Z6358 u18 18) u82 82),Z2435,Z2435⟩,⟨Z3200,Z7359,Z3200,Z3200⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4304,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u16 Z1620 16),Z5136,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2639,(R Z6624 u104 104),Z2639,Z2639⟩,⟨(R Z3312 u120 120),(R (R (R Z7544 u18 18) u82 82) u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u21 Z1098 21),(R Z4556 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1893 101),Z5387,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2811 56),Z6845,(R u56 Z2811 56),(R u56 Z2811 56)⟩,⟨Z3614,(R Z7745 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7773 u104 104),(R u65 Z22 65)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4620,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u37 Z1960 37),Z5476,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2867 56),Z6875,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z289,(R Z3984 u8 8),Z289,Z289⟩,⟨(R u91 Z1384 91),(R Z4799 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z6006,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,(R Z7015 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z640 u5 5),Z4154,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1529,Z5065,Z1529,Z1529⟩,⟨(R u16 Z2455 16),(R (R Z6390 u18 18) u82 82),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3241,Z7392,Z3241,Z3241⟩⟩,⟨⟨Z936,Z4380,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5182,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2683,(R (R Z6717 u18 18) u82 82),Z2683,Z2683⟩,⟨Z3380,(R Z7644 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R Z7805 u104 104),(R u65 Z62 65)⟩,⟨Z1203,Z4674,Z1203,Z1203⟩,⟨(R u121 Z2102 121),Z5601,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),Z6928,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z4016 u8 8),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1401 27),(R Z4820 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,(R Z6070 u104 104),Z2374,Z2374⟩,⟨(R u121 Z3137 121),(R (R Z7309 u18 18) u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z681,Z4206,Z681,Z681⟩,⟨Z1546,Z5089,Z1546,Z1546⟩,⟨Z2562,Z6522,Z2562,Z2562⟩,⟨Z3268,(R (R Z7512 u18 18) u82 82),Z3268,Z3268⟩⟩,⟨⟨(R Z1011 u18 18),Z4452,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1787 u36 36),Z5261,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2729 101),Z6773,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3473,Z7674,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,Z7837,(R u65 Z130 65)⟩,⟨Z1238,(R (R Z4741 u8 8) u36 36),Z1238,Z1238⟩,⟨Z2170,(R Z5774 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2943 121),Z6972,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4048 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u21 Z1455 21),(R (R Z4863 u8 8) u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2415,Z6254,Z2415,Z2415⟩,⟨Z3184,Z7340,Z3184,Z3184⟩⟩,⟨⟨Z724,Z4258,Z724,Z724⟩,⟨(R u91 Z1580 91),Z5112,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2593 u82 82),(R Z6572 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u56 Z3284 56),(R (R Z7530 u18 18) u82 82),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z1040,Z4524,Z1040,Z1040⟩,⟨(R Z1867 u104 104),Z5350,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2784,Z6820,Z2784,Z2784⟩,⟨Z3572,Z7720,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z186,Z3875,Z186,Z186⟩,⟨Z1307,(R Z4766 u8 8),Z1307,Z1307⟩,⟨(R u44 Z2236 44),Z5841,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),Z6996,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4100,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,Z4928,Z1506,Z1506⟩,⟨(R u16 Z2439 16),(R (R Z6366 u18 18) u82 82),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3204,Z7364,Z3204,Z3204⟩⟩,⟨⟨(R u16 Z780 16),Z4316,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1628,Z5146,Z1628,Z1628⟩,⟨Z2646,Z6658,Z2646,Z2646⟩,⟨Z3317,(R (R Z7554 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u21 Z1105 21),(R Z4566 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1897 101),Z5405,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2847,Z6851,Z2847,Z2847⟩,⟨Z3619,Z7755,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,Z7760,(R u1 Z7 1)⟩,⟨Z1135,(R Z4584 u36 36),Z1135,Z1135⟩,⟨(R u101 Z1903 101),(R Z5421 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2855 u120 120),(R Z6858 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z191,Z3881,Z191,Z191⟩,⟨(R Z1355 u82 82),(R Z4772 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2278 37),Z5872,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),(R Z7001 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨Z1511,Z5022,Z1511,Z1511⟩,⟨(R u16 Z2444 16),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3209,(R Z7372 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z789 16),Z4334,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1647,(R Z5155 u36 36),Z1647,Z1647⟩,⟨(R u56 Z2652 56),Z6674,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3339,(R (R Z7559 u18 18) u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,Z7785,(R u65 Z27 65)⟩,⟨(R u7 Z1167 7),Z4640,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5507,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u56 Z2872 56),Z6880,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z298,(R Z3996 u8 8),Z298,Z298⟩,⟨(R u91 Z1390 91),(R Z4804 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,Z6023,Z2345,Z2345⟩,⟨(R Z3099 u108 108),Z7026,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z665,Z4166,Z665,Z665⟩,⟨Z1535,Z5073,Z1535,Z1535⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z6398 u18 18) u82 82),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3253,Z7397,Z3253,Z3253⟩⟩,⟨⟨(R u91 Z967 91),Z4412,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5191,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2694 u120 120),(R Z6723 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3388,Z7650,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3776,(R Z7810 u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1212,Z4688,Z1212,Z1212⟩,⟨(R u44 Z2128 44),Z5679,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2931 121),(R (R Z6948 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4024 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1422 91),(R Z4842 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2380,Z6090,Z2380,Z2380⟩,⟨(R u121 Z3149 121),(R (R Z7315 u18 18) u82 82),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4224,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1553,Z5095,Z1553,Z1553⟩,⟨Z2570,Z6546,Z2570,Z2570⟩,⟨(R u56 Z3273 56),(R (R Z7518 u18 18) u82 82),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z1021,(R Z4476 u36 36),Z1021,Z1021⟩,⟨Z1812,Z5297,Z1812,Z1812⟩,⟨Z2753,(R (R Z6794 u18 18) u82 82),Z2753,Z2753⟩,⟨Z3512,Z7680,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3854,Z7843,(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1250 u120 120),(R Z4754 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2219 u108 108),Z5796,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2948 57),Z6978,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4064,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1494 u85 85),(R Z4875 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2427,Z6278,Z2427,Z2427⟩,⟨Z3193,Z7349,Z3193,Z3193⟩⟩,⟨⟨(R u16 (R u7 Z733 7) 16),(R Z4276 u36 36),(R u16 (R u7 Z733 7) 16),(R u16 (R u7 Z733 7) 16)⟩,⟨(R u91 Z1591 91),Z5125,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2621,Z6600,Z2621,Z2621⟩,⟨Z3297,(R (R Z7536 u18 18) u82 82),Z3297,Z3297⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4536,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R Z5374 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2802 u120 120),Z6827,(R Z2802 u120 120),(R Z2802 u120 120)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7764,(R u1 Z15 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4596,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1938 101),Z5443,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2860 56),(R Z6862 u104 104),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3886,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1377 27),(R Z4782 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z5968,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7007,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4128,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1515,Z5039,Z1515,Z1515⟩,⟨(R u44 (R u16 Z2448 16) 44),(R (R Z6380 u18 18) u82 82),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3232,(R Z7376 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4348,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1655 u80 80),Z5165,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2662,Z6696,Z2662,Z2662⟩,⟨Z3353,(R (R Z7563 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3743,Z7791,(R u65 Z32 65)⟩,⟨(R Z1196 u85 85),Z4652,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1995 101),Z5535,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2876 56),(R (R Z6918 u18 18) u82 82),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4004 u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1394,(R Z4808 u8 8),Z1394,Z1394⟩,⟨(R Z2353 u38 38),Z6040,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3103 u108 108),Z7030,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z670,Z4184,Z670,Z670⟩,⟨Z1539,Z5079,Z1539,Z1539⟩,⟨(R u121 Z2519 121),Z6459,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3260,(R (R (R Z7504 u18 18) u82 82) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z977 91),Z4428,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1752,Z5205,Z1752,Z1752⟩,⟨(R Z2698 u120 120),Z6728,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3446,Z7657,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R Z7814 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1222 u8 8),Z4704,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u74 Z2150 74),Z5725,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2935 121),(R (R Z6953 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4032 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1426 91),(R Z4853 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z6098,Z2389,Z2389⟩,⟨Z3172,(R (R Z7319 u18 18) u82 82),Z3172,Z3172⟩⟩,⟨⟨Z706,Z4242,Z706,Z706⟩,⟨(R u27 Z1560 27),Z5101,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2581,Z6558,Z2581,Z2581⟩,⟨Z3277,(R (R Z7522 u18 18) u82 82),Z3277,Z3277⟩⟩,⟨⟨Z1033,Z4492,Z1033,Z1033⟩,⟨Z1817,(R Z5317 u36 36),Z1817,Z1817⟩,⟨Z2758,(R (R (R Z6798 u18 18) u82 82) u104 104),Z2758,Z2758⟩,⟨Z3524,Z7687,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z176,Z3861,Z7849,Z176⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4758 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),Z5809,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2952 57),Z6982,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1499 u85 85),(R Z4888 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,(R (R Z6355 u18 18) u82 82),Z2432,Z2432⟩,⟨Z3197,(R Z7354 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4290,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1598 91),Z5131,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,(R Z6618 u104 104),Z2627,Z2627⟩,⟨Z3306,(R (R (R Z7541 u18 18) u82 82) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4548,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R Z5379 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,Z6836,Z2806,Z2806⟩,⟨Z3598,(R Z7742 u104 104),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R Z7770 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4612,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z1957 u104 104),Z5462,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2864 56),Z6872,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z3980 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),(R Z4788 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z5990,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7012 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,⟨Z1524,Z5062,Z1524,Z1524⟩,⟨(R u44 Z2452 44),(R (R Z6387 u18 18) u82 82),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3237,Z7387,Z3237,Z3237⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4364,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5177,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2677,Z6710,Z2677,Z2677⟩,⟨Z3375,Z7633,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3749,Z7796,(R u1 Z36 1)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4668,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u57 Z2067 57),Z5584,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2880 56),(R Z6924 u104 104),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R (R Z4011 u8 8) u36 36),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u27 Z1398 27),(R Z4815 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z6058,Z2368,Z2368⟩,⟨(R u57 Z3118 57),Z7034,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4196,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1543,Z5086,Z1543,Z1543⟩,⟨Z2541,Z6488,Z2541,Z2541⟩,⟨Z3265,(R (R Z7509 u18 18) u82 82),Z3265,Z3265⟩⟩,⟨⟨Z985,Z4444,Z985,Z985⟩,⟨Z1763,Z5228,Z1763,Z1763⟩,⟨(R u37 Z2708 37),Z6768,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3470,(R Z7663 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z7834,(R u65 Z117 65)⟩,⟨Z1232,Z4728,Z1232,Z1232⟩,⟨(R u74 Z2162 74),(R Z5759 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2940 121),(R (R Z6957 u18 18) u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4043 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1430 91),(R (R Z4860 u8 8) u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,(R (R Z6240 u18 18) u82 82),Z2404,Z2404⟩,⟨Z3180,Z7337,Z3180,Z3180⟩⟩,⟨⟨(R u74 Z716 74),Z4250,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1570 27),Z5108,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2590 u82 82),Z6566,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨(R u56 Z3281 56),(R (R Z7527 u18 18) u82 82),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z1037 u82 82),Z4512,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1860,Z5333,Z1860,Z1860⟩,⟨(R u56 Z2768 56),(R (R Z6803 u18 18) u82 82),(R u56 Z2768 56),(R u56 Z2768 56)⟩,⟨Z3566,Z7695,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4762 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2230 44),Z5820,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2956 57),Z6990,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4094,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1503,(R Z4903 u8 8),Z1503,Z1503⟩,⟨(R u44 Z2436 44),(R (R Z6362 u18 18) u82 82),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3201,Z7360,Z3201,Z3201⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4308,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1621,Z5137,Z1621,Z1621⟩,⟨Z2641,(R Z6626 u104 104),Z2641,Z2641⟩,⟨(R Z3314 u120 120),(R (R (R Z7545 u18 18) u82 82) u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u21 Z1099 21),(R Z4560 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1894 101),Z5388,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2813 56),Z6846,(R u56 Z2813 56),(R u56 Z2813 56)⟩,⟨Z3615,(R Z7746 u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7774 u104 104),(R u65 Z23 65)⟩,⟨(R u21 Z1152 21),Z4624,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1961 37),Z5478,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2868 56),Z6876,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z294,(R Z3988 u8 8),Z294,Z294⟩,⟨(R u91 Z1385 91),(R Z4800 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,Z6010,Z2325,Z2325⟩,⟨(R u44 Z3069 44),Z7022,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z642 u5 5),Z4156,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1530,Z5066,Z1530,Z1530⟩,⟨Z2464,(R (R Z6391 u18 18) u82 82),Z2464,Z2464⟩,⟨Z3245,Z7393,Z3245,Z3245⟩⟩,⟨⟨(R u27 Z941 27),(R Z4384 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5184,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2687,Z6719,Z2687,Z2687⟩,⟨Z3382,Z7646,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3754,(R Z7806 u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u56 Z1205 56),Z4676,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2106 121),(R Z5663 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2916 57),Z6929,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R Z4018 u8 8),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1402 27),(R Z4824 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2376,(R Z6072 u104 104),Z2376,Z2376⟩,⟨(R u121 Z3138 121),(R (R Z7310 u18 18) u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4208,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1547,Z5090,Z1547,Z1547⟩,⟨(R Z2563 u18 18),Z6524,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R u56 Z3269 56),(R (R Z7513 u18 18) u82 82),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R Z1012 u18 18),Z4460,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R Z1788 u36 36),Z5282,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2732 101),Z6775,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3475,Z7675,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7838,Z141⟩,⟨Z1239,(R Z4744 u8 8),Z1239,Z1239⟩,⟨(R u44 Z2175 44),(R Z5776 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2944 121),Z6973,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4052,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u21 Z1467 21),(R (R Z4866 u8 8) u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2417,Z6258,Z2417,Z2417⟩,⟨Z3186,Z7341,Z3186,Z3186⟩⟩,⟨⟨(R u16 (R u7 Z726 7) 16),Z4260,(R u16 (R u7 Z726 7) 16),(R u16 (R u7 Z726 7) 16)⟩,⟨(R u91 Z1584 91),Z5113,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z6578,Z2594,Z2594⟩,⟨Z3291,(R (R (R Z7531 u18 18) u82 82) u104 104),Z3291,Z3291⟩⟩,⟨⟨(R Z1041 u82 82),Z4526,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1868 u108 108),(R Z5353 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2788,(R Z6821 u104 104),Z2788,Z2788⟩,⟨Z3574,Z7721,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z187,Z3876,Z187,Z187⟩,⟨(R Z1330 u10 10),(R Z4767 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2239 44),Z5851,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),Z6997,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4104,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,Z4929,Z1507,Z1507⟩,⟨(R u44 Z2440 44),(R (R Z6368 u18 18) u82 82),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3205,Z7366,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z781 16),Z4320,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1634,(R Z5148 u36 36),Z1634,Z1634⟩,⟨Z2647,Z6660,Z2647,Z2647⟩,⟨Z3319,(R (R Z7555 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z1109,(R Z4568 u36 36),Z1109,Z1109⟩,⟨(R u101 Z1898 101),Z5409,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,Z6853,Z2850,Z2850⟩,⟨Z3620,Z7756,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38475 ok38475)
