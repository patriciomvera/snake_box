import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 1035920282936459304) (lf 15503515783) (lf 15503515783)) (node (lf 14698602707) (lf 806222407751811080) (lf 14698602707) (lf 14698602707)) (node (lf 8657969261) (lf 8781641052375011262484) (lf 8657969261) (lf 8657969261))) (node (node (lf 9740205152083657170948) (lf 3219847) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466531) (lf 6641584557038233780252) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 15838666860) (lf 14832853203) (lf 14832853203)) (node (lf 8523849851) (lf 8707854102468317904964) (lf 8523849851) (lf 8523849851))) (node (node (lf 7822122132367603810436) (lf 954870333990141982) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819325083) (lf 9298185920734395400222) (lf 12819325083) (lf 12819325083)) (node (lf 15101321437) (lf 120955406614536) (lf 15101321437) (lf 15101321437)) (lf 70927023841393)) (node (node (lf 121506572230797) (lf 139646433034251) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624304824) (lf 1144013269854912564) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121098313) (lf 7231790287708884205582) (lf 8121098313) (lf 8121098313)) (lf 3162383))) (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 1433763) (lf 1135012668878323776) (lf 1433763) (lf 1433763)) (node (lf 14832804051) (lf 806234502648332300) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 120957285662756) (lf 2007251) (lf 2007251))) (node (node (lf 1206980094170578948) (lf 107212853870620) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9002839869819446395028) (lf 7084360458003596869660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839366271999406669852) (lf 882808893070671932) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 68727732019293)) (node (node (lf 7895918115861830975622) (lf 1116999921246863400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11658900736126696718364) (lf 9150449844055423057960) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876069) (lf 8117459179931387346952) (lf 1876069) (lf 1876069)) (lf 70926621089857)) (node (node (lf 87421577519247) (lf 1135024766928781398) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940565910847266882) (lf 9372026958916594040896) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941739) (lf 130851414065166) (lf 1941739) (lf 1941739)) (lf 3293467))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 15906349197) (lf 1144050654458658936) (lf 15906349197) (lf 15906349197)) (node (lf 52232641470535) (lf 1062947927880466446) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131061) (lf 130855037943876) (lf 8121131061) (lf 8121131061))) (node (node (lf 95667176464518) (lf 138551552508028) (lf 95667176464518) (lf 95667176464518)) (node (lf 2023575) (lf 1008892084880998428) (lf 2023575) (lf 2023575)) (node (lf 1135030266232471708) (lf 1112519965682810988) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139105067049149)) (node (node (lf 32437673631771) (lf 1080971125033140276) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472861) (lf 9150593959243499175976) (lf 139101174472861) (lf 139101174472861)) (node (lf 1099008066820260004) (lf 8117234002149041668108) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751841)) (node (node (lf 1351843) (lf 1144040757645852683) (lf 1351843) (lf 1351843)) (node (lf 126458200121538) (lf 1144040757645852744) (lf 126458200121538) (lf 126458200121538)) (node (lf 16980484331) (lf 8191246159524894654478) (lf 16980484331) (lf 16980484331)) (lf 3375413))) (node (node (node (lf 4764852231) (lf 3309935) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 1143997876692123672) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711950549) (lf 12617932860) (lf 16711950549) (lf 16711950549)) (node (lf 9298276040562678857908) (lf 140753461313646) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7748434236364146507923) (lf 878300893853155356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 8855464061865049227292) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 6051198663690790535176) (lf 123710025162911) (lf 123710025162911)) (lf 70927023726687)) (node (node (lf 15944730714125) (lf 1008913531800387648) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 9372062974519473537064) (lf 12953575611) (lf 12953575611)) (node (lf 7584145509) (lf 8117306059743079727116) (lf 7584145509) (lf 7584145509)) (lf 3252619)) (node (node (lf 11342749829) (lf 1035913685866692636) (lf 11342749829) (lf 11342749829)) (node (lf 6375989319) (lf 9298276029010826690656) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 103364025614356) (lf 140203907735783) (lf 140203907735783)) (lf 3195197)))) (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (node (lf 2751766537) (lf 95667175882798) (lf 2751766537) (lf 2751766537)) (node (lf 1744981) (lf 16577003528) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 108861986488346) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 93091568025198314593337380) (lf 7895963154052764991516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 15972884590) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 8707863110767084290118) (lf 17114833147) (lf 17114833147))) (node (node (lf 7822230220957885309060) (lf 1080971123556745246) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026805) (lf 6862999535715749363752) (lf 35738222026805) (lf 35738222026805)) (node (lf 17248821471) (lf 140746616209416) (lf 17248821471) (lf 17248821471)) (lf 70927023808609)) (node (node (lf 121508719730837) (lf 1008922877850550356) (lf 121508719730837) (lf 121508719730837)) (node (lf 140750441922744) (lf 1008911876090298432) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282196226605658701864) (lf 9445399576558056931342) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3293455))) (node (node (node (lf 873787397950718084) (lf 3539287) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1925307) (lf 138548129792072) (lf 1925307) (lf 1925307)) (node (lf 117112149942421) (lf 1062947927746248716) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 140748495257636) (lf 2023635) (lf 2023635))) (node (node (lf 10537279629) (lf 107214464483380) (lf 10537279629) (lf 10537279629)) (node (lf 1515699) (lf 8412553052910864777244) (lf 1515699) (lf 1515699)) (node (lf 123709890978005) (lf 891820490371940420) (lf 123709890978005) (lf 123709890978005)) (lf 68727329366109)) (node (node (lf 1261038683667218452) (lf 107214061240366) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139101174472891) (lf 1008898681950765096) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 8191345235418162102280) (lf 7315693637) (lf 7315693637)) (lf 116061638510497148122693696)) (node (node (lf 122606218043535) (lf 1080987068958376032) (lf 122606218043535) (lf 122606218043535)) (node (lf 125358554259650) (lf 1080980466318344264) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925347) (lf 8707601871202370748430) (lf 1925347) (lf 1925347)) (lf 3457315))) (node (node (node (lf 10000375941) (lf 3441003) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 8855139800492854706200) (lf 7449468967) (lf 7449468967)) (node (lf 14967038163) (lf 9933086740) (lf 14967038163) (lf 14967038163)) (node (lf 7852564533) (lf 129755660517446) (lf 7852564533) (lf 7852564533))) (node (node (lf 9731956873) (lf 878300893584719896) (lf 9731956873) (lf 9731956873)) (node (lf 3825639465) (lf 1116978477548503068) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 6051162634893771505672) (lf 69825498701855) (lf 69825498701855)) (lf 141304224522429)) (node (node (lf 85232590957989897410068490) (lf 878307492936286266) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16980091037) (lf 8855464068462118993960) (lf 16980091037) (lf 16980091037)) (node (lf 1099008066820014244) (lf 7231817308207136849932) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 141304224555201)) (node (node (lf 1351717) (lf 1144046259834699888) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1135043453861691464) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 8707854072781503954958) (lf 16980484325) (lf 16980484325)) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (node (lf 7583834153) (lf 9150666008041444212760) (lf 7583834153) (lf 7583834153)) (node (lf 136354475983060) (lf 13154312260) (lf 136354475983060) (lf 136354475983060)) (node (lf 974935) (lf 8117459195324550135844) (lf 974935) (lf 974935))) (node (node (lf 46732801155093) (lf 954870333855924252) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 9150666010240467468316) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 8117233999950018412552) (lf 140202699612319) (lf 140202699612319)) (lf 141304358985951)) (node (node (lf 51129237069837) (lf 1116999922857476160) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 1035923578652524590) (lf 12819325087) (lf 12819325087)) (node (lf 8121098343) (lf 7305793435686459179020) (lf 8121098343) (lf 8121098343)) (lf 3383707)) (node (node (lf 15369412773) (lf 963857191340261406) (lf 15369412773) (lf 15369412773)) (node (lf 6375989263) (lf 9150621013826612281444) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452463) (lf 122055723565076) (lf 140203773452463) (lf 140203773452463)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 335881) (lf 864793392700719162) (lf 335881) (lf 335881)) (node (lf 64327672045637) (lf 990866690986631176) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663541484) (lf 130852219371546) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 756683911430455428) (lf 3408255) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716973625493) (lf 8855193845887406506012) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 17180917879) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816747)) (node (node (lf 10671562903) (lf 878307491728326696) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860085) (lf 8486313014205142695976) (lf 68723570860085) (lf 68723570860085)) (node (lf 2105569) (lf 8707601867903835865096) (lf 2105569) (lf 2105569)) (lf 70927023611969)) (node (node (lf 990895282651873428) (lf 1117009268907638868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 1144019866924679232) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 8191048001141289992206) (lf 7449976939) (lf 7449976939)) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3293533) (lf 2483101701) (lf 2483101701)) (node (lf 1351821) (lf 1117015862554853472) (lf 1351821) (lf 1351821)) (node (lf 16443416773) (lf 9530433550) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 122058407919676) (lf 2056371) (lf 2056371))) (node (node (lf 25840603750407) (lf 116561319952468) (lf 25840603750407) (lf 25840603750407)) (node (lf 2023609) (lf 8265006121918684200988) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 1112510067527876678) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672121417788)) (node (node (lf 10268893333) (lf 1080971124630487086) (lf 10268893333) (lf 10268893333)) (node (lf 12685107357) (lf 1116985074618269736) (lf 12685107357) (lf 12685107357)) (node (lf 59930162274341) (lf 8707863076682223829000) (lf 59930162274341) (lf 59930162274341)) (lf 141304359002305)) (node (node (lf 999903581552459926) (lf 1035953271707844708) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276495052932) (lf 1144037459110920264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314408036) (lf 7305757407988951777294) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3260781) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 7084360455804573614104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430036119) (lf 1071955127537877012) (lf 14430036119) (lf 14430036119)) (node (lf 16712114389) (lf 129757136912476) (lf 16712114389) (lf 16712114389))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 9298113862040845713436) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 8117197971152999383048) (lf 69825364418591) (lf 69825364418591)) (lf 139104127525053)) (node (node (lf 120407194820755) (lf 1008913531397734458) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592287) (lf 8855473075661373751336) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526599) (lf 107761535320076) (lf 131407143526599) (lf 131407143526599)) (lf 141303419248833)) (node (node (lf 10773348921001831055364) (lf 1144052856904466556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477220814650114056) (lf 8855464092651374805076) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826438324271) (lf 8781713106670514438158) (lf 69826438324271) (lf 69826438324271)) (lf 3473719))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 1369155863667130408) (lf 6198817663272125448220) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 136354475983000) (lf 14764703795) (lf 136354475983000) (lf 136354475983000)) (node (lf 2023639) (lf 7305793462074738245692) (lf 2023639) (lf 2023639))) (node (node (lf 86321931657363) (lf 1035935127148740636) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104751533025091634) (lf 8412471989217083588638) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1144037465621479582) (lf 84671522357256) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 140203773386943)) (node (node (lf 51131384569877) (lf 117660831105096) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325151) (lf 8486529190285791756334) (lf 17114325151) (lf 17114325151)) (node (lf 8121016361) (lf 8781532961585907662860) (lf 8121016361) (lf 8121016361)) (lf 3293449)) (node (node (lf 6912548903) (lf 1134993977180651550) (lf 6912548903) (lf 6912548903)) (node (lf 1835152) (lf 9298276037806919712880) (lf 1835152) (lf 1835152)) (node (lf 1144045712696983726) (lf 7231862348601457147924) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 101166412513444) (lf 1008911879311720512) (lf 101166412513444) (lf 101166412513444)) (node (lf 12544308438262509879364) (lf 1153019920025387016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111830139851395718072385586) (lf 8707755000186771390490) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 106507) (lf 3178881) (lf 106507) (lf 106507)) (node (lf 134702322458773) (lf 7084333436405832597532) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555767837) (lf 1112510065246175268) (lf 53332555767837) (lf 53332555767837)) (lf 16846119099)) (node (node (lf 14429642899) (lf 1008913530189774888) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 9297996775047603634216) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789603) (lf 8117450172732132589576) (lf 15369789603) (lf 15369789603)) (lf 70926889525345)) (node (node (lf 52228882915343) (lf 1026938375871692886) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 9371954901322555981888) (lf 1728707) (lf 1728707)) (node (lf 13355992209000642732130) (lf 108861181181966) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 1941645) (lf 1117024658647875696) (lf 1941645) (lf 1941645)) (node (lf 121510330671253) (lf 891811142040076302) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 108864805060676) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723245044522893318) (lf 126456924602470) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1564839) (lf 9150449837458353291292) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520916) (lf 1062970470351863900) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224768221)) (node (node (lf 12416393365) (lf 107214463893556) (lf 12416393365) (lf 12416393365)) (node (lf 106115557138589) (lf 8855392010868080934952) (lf 106115557138589) (lf 106115557138589)) (node (lf 134706081079461) (lf 5682263784414951669772) (lf 134706081079461) (lf 134706081079461)) (lf 141304358904033)) (node (node (lf 2617548835) (lf 1144039662764933220) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1135032458745249864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639378441600868452) (lf 8707745986390446866446) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3211631) (lf 1543577607) (lf 1543577607)) (node (lf 16040583343) (lf 9298023787849274884120) (lf 16040583343) (lf 16040583343)) (node (lf 14430150809) (lf 16577151002) (lf 14430150809) (lf 14430150809)) (node (lf 16980549813) (lf 130856782774366) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094675) (lf 1116999920173121560) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 8855446047466539712540) (lf 12953526453) (lf 12953526453)) (node (lf 105785658223678075989245982) (lf 9445363544462503018504) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 9445872513899808129212)) (node (node (lf 981886983952629915) (lf 1144021520219095098) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 9150666016837537234984) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846502) (lf 129751768203276) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9482770504547611443392)) (node (node (lf 125905424130211) (lf 756690508969213980) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794243) (lf 9298185957018279116896) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332567638062) (lf 6936669407425293664276) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 417827) (lf 8412426952121298173980) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 14899634270) (lf 6241869851) (lf 6241869851)) (node (lf 16712114361) (lf 8117459208518689669180) (lf 16712114361) (lf 16712114361))) (node (node (lf 99516071190661) (lf 1144021518205829148) (lf 99516071190661) (lf 99516071190661)) (node (lf 105016045559963) (lf 1134993975838048286) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329693) (lf 90169080578056) (lf 70925010329693) (lf 70925010329693)) (lf 9445881518900173848766)) (node (node (lf 86322065875085) (lf 126456924258376) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575929) (lf 7896071253637961613364) (lf 4362575929) (lf 4362575929)) (node (lf 7584129065) (lf 8707854071681992327180) (lf 7584129065) (lf 7584129065)) (lf 3244301)) (node (node (lf 11342766215) (lf 864783497096069160) (lf 11342766215) (lf 11342766215)) (node (lf 5839167571) (lf 630578718045208584) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 8117450179329202356244) (lf 7584211053) (lf 7584211053)) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 1116985076229275688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134419) (lf 9127223304) (lf 14430134419) (lf 14430134419)) (node (lf 925805) (lf 90170288537626) (lf 925805) (lf 925805))) (node (node (lf 84122371432583) (lf 3375485) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466515) (lf 6862945485923151052828) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 16577822828) (lf 16846135515) (lf 16846135515)) (node (lf 8389615723) (lf 8781641078763290329156) (lf 8389615723) (lf 8389615723))) (node (node (lf 7822230220957885309074) (lf 963877533244899358) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16845856923) (lf 9371972897029367824414) (lf 16845856923) (lf 16845856923)) (node (lf 141302345490653) (lf 122054918258696) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841377)) (node (node (lf 121508719730843) (lf 139646433034307) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231151800) (lf 8855392017465150701620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121098281) (lf 7305577264003856629774) (lf 8121098281) (lf 8121098281)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 1532079) (lf 1144019868133081152) (lf 1532079) (lf 1532079)) (node (lf 14295916741) (lf 882803942651101196) (lf 14295916741) (lf 14295916741)) (node (lf 2007219) (lf 122056797306916) (lf 2007219) (lf 2007219))) (node (node (lf 147335430619140) (lf 107212988088350) (lf 147335430619140) (lf 147335430619140)) (node (lf 9002857884217955877012) (lf 8412526031313100505116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839492374438441861148) (lf 891816092325429308) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889492573)) (node (node (lf 1253401) (lf 1135014319756378152) (lf 1253401) (lf 1253401)) (node (lf 106115557187765) (lf 9298023796645367906344) (lf 106115557187765) (lf 106115557187765)) (node (lf 6778806341) (lf 8191246156226359771144) (lf 6778806341) (lf 6778806341)) (lf 70926620958785)) (node (node (lf 105014032031887) (lf 1144031966183538774) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953868501719538221060) (lf 9298276011418640646208) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943843) (lf 140747018862606) (lf 16040943843) (lf 16040943843)) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 129754989887628) (lf 1144052853481914492) (lf 129754989887628) (lf 129754989887628)) (node (lf 12618104422856248672278) (lf 1071955127135223822) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 140750642741316) (lf 8389566565) (lf 8389566565))) (node (node (lf 95668115996815) (lf 139651064135806) (lf 95668115996815) (lf 95668115996815)) (node (lf 9076653869361316282518) (lf 1026906483658915868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (lf 141304224719085)) (node (node (lf 85232590831888008332066826) (lf 1116999922052169780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058205) (lf 9298167911833444024360) (lf 12685058205) (lf 12685058205)) (node (lf 1062975421309026468) (lf 8781316788803793485836) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 141304224751809)) (node (node (lf 15235063971) (lf 1144040762276560998) (lf 15235063971) (lf 15235063971)) (node (lf 117661100425350) (lf 1117024657037197384) (lf 117661100425350) (lf 117661100425350)) (node (lf 139104396091621) (lf 8707754993589701623822) (lf 139104396091621) (lf 139104396091621)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (node (lf 4362461225) (lf 8855392002071987912728) (lf 4362461225) (lf 4362461225)) (node (lf 15101239449) (lf 16577429564) (lf 15101239449) (lf 15101239449)) (node (lf 991351) (lf 7231970443788607258660) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 878304192388087836) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 9150611967044938924060) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 6936642379230459625480) (lf 140202833862815) (lf 140202833862815)) (lf 115457138711704186634747998)) (node (node (lf 33537051025429) (lf 1026927930309902400) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575599) (lf 9372080988917983051816) (lf 12953575599) (lf 12953575599)) (node (lf 8121016421) (lf 7231970430594467725324) (lf 8121016421) (lf 8121016421)) (lf 3318163)) (node (node (lf 15369314469) (lf 1116978479159509020) (lf 15369314469) (lf 15369314469)) (node (lf 7449731143) (lf 9372063005305799114848) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 107762072190996) (lf 132507192058031) (lf 132507192058031)) (lf 3277117)))) (node (node (node (node (lf 286727) (lf 3408201) (lf 286727) (lf 286727)) (node (lf 335909) (lf 1035923581471342638) (lf 335909) (lf 335909)) (node (lf 51132995625029) (lf 806234502379896840) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194349) (lf 120956614574106) (lf 16175194349) (lf 16175194349))) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593337364) (lf 8264898035527627112476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070875) (lf 16577839214) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 8781713137456840015942) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080579607) (lf 1116999920575774750) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026781) (lf 7084360464600666636328) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843421) (lf 6936714436824497684488) (lf 1843421) (lf 1843421)) (lf 70927023808577)) (node (node (lf 121508719730829) (lf 1026937276360065108) (lf 121508719730829) (lf 121508719730829)) (node (lf 140750441906360) (lf 1080969471201968192) (lf 140750441906360) (lf 140750441906360)) (node (lf 13282160192310947151912) (lf 84671925010446) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 15772115119) (lf 139647641436232) (lf 15772115119) (lf 15772115119)) (node (lf 14832804037) (lf 1071955127001006092) (lf 14832804037) (lf 14832804037)) (node (lf 2023603) (lf 107764756545596) (lf 2023603) (lf 2023603))) (node (node (lf 10537246853) (lf 107214867136570) (lf 10537246853) (lf 10537246853)) (node (lf 1564857) (lf 9297996768450533867548) (lf 1564857) (lf 1564857)) (node (lf 123709890977949) (lf 1062957276212330564) (lf 123709890977949) (lf 123709890977949)) (lf 68726792364093)) (node (node (lf 10330428896601853558792) (lf 954870335063883822) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685107381) (lf 1026913080728682536) (lf 12685107381) (lf 12685107381)) (node (lf 7315693605) (lf 8707854069482969071624) (lf 7315693605) (lf 7315693605)) (lf 141304359002361)) (node (node (lf 122608365592719) (lf 1117015865977405536) (lf 122608365592719) (lf 122608365592719)) (node (lf 116561454579844) (lf 1144030862041055304) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056427) (lf 8781388847497343172622) (lf 2056427) (lf 2056427)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 4228243471) (lf 9150368770466037219352) (lf 4228243471) (lf 4228243471)) (node (lf 14430134471) (lf 882803943187972116) (lf 14430134471) (lf 14430134471)) (node (lf 7852433461) (lf 130855172161606) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731940489) (lf 878307490654584856) (lf 9731940489) (lf 9731940489)) (node (lf 3825639449) (lf 1134992876326420508) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451415) (lf 6936606350433440595976) (lf 69825364451415) (lf 69825364451415)) (lf 139104664527069)) (node (node (lf 102815008792731) (lf 107214866546746) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401697948) (lf 9150611973642008690728) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 8117261023746805940236) (lf 1892455) (lf 1892455)) (lf 141303956250849)) (node (node (lf 55528894308389) (lf 1135043458626453624) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 1144050653250650184) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416036) (lf 8781641049076476379150) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3424627) (lf 10134610055) (lf 10134610055)) (node (lf 1369155863667130408) (lf 9298239960631389061144) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 123159665344664) (lf 16577495108) (lf 123159665344664) (lf 123159665344664)) (node (lf 2040055) (lf 9445624768634053771300) (lf 2040055) (lf 2040055))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 9298239962830412316700) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 8191020976244990836744) (lf 140202699579551) (lf 140202699579551)) (lf 141304358887647)) (node (node (lf 51131384569883) (lf 1135014321366990912) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325179) (lf 1080959575597318190) (lf 17114325179) (lf 17114325179)) (node (lf 7584145481) (lf 8117450174931155845132) (lf 7584145481) (lf 7584145481)) (lf 3178761)) (node (node (lf 8412526037914533249156) (lf 1008893187614048286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731087) (lf 9150666049822886068324) (lf 7449731087) (lf 7449731087)) (node (lf 1144046262788374758) (lf 129752305074196) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3375425)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 1026922979286351930) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995510293) (lf 990866692798906376) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007733) (lf 140747824168986) (lf 1007733) (lf 1007733))) (node (node (lf 756688309476966532) (lf 3441023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915996881045) (lf 9150341751067296202780) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 17181892736) (lf 1810525) (lf 1810525)) (lf 17114816731)) (node (node (lf 10268893319) (lf 107213658587176) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 9297969753449839362088) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 8781388844198808289288) (lf 6913040483) (lf 6913040483)) (lf 70926889590897)) (node (node (lf 990895282651873420) (lf 1135023667417153620) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 811075) (lf 8855446067257749012544) (lf 811075) (lf 811075)) (node (lf 7315742819) (lf 90169483231246) (lf 7315742819) (lf 7315742819)) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3342685) (lf 4630585349) (lf 4630585349)) (node (lf 1941669) (lf 1135030261064368224) (lf 1941669) (lf 1941669)) (node (lf 14295802005) (lf 16577052686) (lf 14295802005) (lf 14295802005)) (node (lf 1859795) (lf 129754989428796) (lf 1859795) (lf 1859795))) (node (node (lf 9961593097067773902854) (lf 117660831580246) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564851) (lf 8412580074508629049372) (lf 1564851) (lf 1564851)) (node (lf 123709890928797) (lf 1062958375723958342) (lf 123709890928797) (lf 123709890928797)) (lf 114852565098911132447113276)) (node (node (lf 10268893321) (lf 1116999921649516590) (lf 10268893321) (lf 10268893321)) (node (lf 16980091067) (lf 1134999473396187176) (lf 16980091067) (lf 16980091067)) (node (lf 130307497681093) (lf 9445795890026731372552) (lf 130307497681093) (lf 130307497681093)) (lf 141304358969585)) (node (node (lf 999903581552459918) (lf 1080989267981631588) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 1035953265466703944) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 8117414147233648443406) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 11745419407) (lf 7822284261949826400280) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 10335182874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 130856648556636) (lf 16712114357) (lf 16712114357))) (node (node (lf 1812111379) (lf 1026927927625547800) (lf 1812111379) (lf 1812111379)) (node (lf 8120705081) (lf 8265105201110486532124) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 8190984947447971807240) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872513900345131228)) (node (node (lf 120409073901723) (lf 1026927929907249210) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523358271) (lf 9150620980841263448104) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526567) (lf 108861046964236) (lf 131407143526567) (lf 131407143526567)) (lf 9482770506747171700960)) (node (node (lf 10773348927598900822020) (lf 702645114417414168) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 876623) (lf 9298185950421209350228) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 9445795893325266255886) (lf 69826438291503) (lf 69826438291503)) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 167133284139048) (lf 7084261378811794538524) (lf 167133284139048) (lf 167133284139048)) (node (lf 136354475966616) (lf 14765416540) (lf 136354475966616) (lf 136354475966616)) (node (lf 2039929) (lf 8117450201319434911804) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190675) (lf 1080971123422527516) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 7084360459103108497438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446814) (lf 7305604282303086018568) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445881521099734106334)) (node (node (lf 51131384569869) (lf 123151745351747) (lf 51131384569869) (lf 51131384569869)) (node (lf 9371810785588751483038) (lf 9150611976940543574062) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6912811049) (lf 9445615748240659480588) (lf 6912811049) (lf 6912811049)) (lf 3326217)) (node (node (lf 6912598055) (lf 1144001176435408926) (lf 6912598055) (lf 6912598055)) (node (lf 1966224) (lf 9372063014101892137072) (lf 1966224) (lf 1966224)) (node (lf 1974385) (lf 7231970434992514236436) (lf 1974385) (lf 1974385)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 92919873962120) (lf 1026926277821235264) (lf 92919873962120) (lf 92919873962120)) (node (lf 12544308438262509879316) (lf 806222408020246540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023669) (lf 103365099356196) (lf 2023669) (lf 2023669))) (node (node (lf 122891) (lf 3211649) (lf 122891) (lf 122891)) (node (lf 6936804533563976614036) (lf 8264925057125391384604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057693) (lf 1062947929356861476) (lf 68725987057693) (lf 68725987057693)) (lf 9372081034554964132026)) (node (node (lf 10671546503) (lf 1026927928699289640) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810909) (lf 8265006128515753967656) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772475619) (lf 8707745983091911983112) (lf 15772475619) (lf 15772475619)) (lf 70926889525313)) (node (node (lf 52231030431771) (lf 1035945575126450262) (lf 52231030431771) (lf 52231030431771)) (node (lf 1859779) (lf 8855464081656258527296) (lf 1859779) (lf 1859779)) (node (lf 16040960235) (lf 120955809267726) (lf 16040960235) (lf 16040960235)) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 12684927117) (lf 1135039057157390448) (lf 12684927117) (lf 12684927117)) (node (lf 134705007206549) (lf 990869989521514510) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389599349) (lf 120959433146436) (lf 8389599349) (lf 8389599349))) (node (node (lf 87420906365063) (lf 131954482741360) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564823) (lf 9298023790048298139676) (lf 1564823) (lf 1564823)) (node (lf 1008927827197329564) (lf 1112518865097424988) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224768189)) (node (node (lf 12416393353) (lf 1008913530995081268) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472885) (lf 8412724196293774934056) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497435301) (lf 81373255860236) (lf 130307497435301) (lf 130307497435301)) (lf 141304358904001)) (node (node (lf 6644080675) (lf 1080990367493259366) (lf 6644080675) (lf 6644080675)) (node (lf 98531217785703672605851654) (lf 1144039658134208584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057873125) (lf 8781532962685419290638) (lf 132507057873125) (lf 132507057873125)) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3244399) (lf 2617319431) (lf 2617319431)) (node (lf 16040452239) (lf 9371810764144247308312) (lf 16040452239) (lf 16040452239)) (node (lf 16711950551) (lf 882803943590625306) (lf 16711950551) (lf 16711950551)) (node (lf 16443547861) (lf 140752387571806) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161191059) (lf 1135014318682636312) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 9150593952646429409308) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 78074452492296) (lf 140202833862875) (lf 140202833862875)) (lf 9335178535360133824700)) (node (node (lf 981886983818403986) (lf 107215269199936) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228243487) (lf 9298239969427482083368) (lf 4228243487) (lf 4228243487)) (node (lf 1108012517094375590) (lf 130851279847436) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9482761497348356702400)) (node (node (lf 12148056227) (lf 864776900026302492) (lf 12148056227) (lf 12148056227)) (node (lf 1925315) (lf 9371972933313251541088) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332299202606) (lf 7231817312605183361044) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3440955))) (node (node (node (lf 9740061028098481635332) (lf 3506553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417811) (lf 9297870667660967264284) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 16577708126) (lf 8255168603) (lf 8255168603)) (node (lf 17249018041) (lf 8117459212916736180292) (lf 17249018041) (lf 17249018041))) (node (node (lf 117110136316053) (lf 878300893987373086) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107355) (lf 1144001175227007006) (lf 12685107355) (lf 12685107355)) (node (lf 1585337444088922204) (lf 103363220307976) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 9408965512754617893054)) (node (node (lf 103914386186389) (lf 131954482479176) (lf 103914386186389) (lf 103914386186389)) (node (lf 8657575997) (lf 8412580087702768582708) (lf 8657575997) (lf 8657575997)) (node (lf 8121000009) (lf 8781713105571002810380) (lf 8121000009) (lf 8121000009)) (lf 3260685)) (node (node (lf 15503532199) (lf 92368640999464) (lf 15503532199) (lf 15503532199)) (node (lf 102157552558725185994768402) (lf 806221308240166920) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8657969263) (lf 8707745989688981749780) (lf 8657969263) (lf 8657969263)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 1134999474738790440) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 12013600776) (lf 14698569875) (lf 14698569875)) (node (lf 8657969261) (lf 103364428267546) (lf 8657969261) (lf 8657969261))) (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (node (lf 1482805) (lf 7084306414808068325404) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 15972810803) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 9445795923012080205892) (lf 8389615675) (lf 8389615675))) (node (node (lf 7822230218758660702340) (lf 1008913529518686238) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150620029082) (lf 8412499016312405999656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 129751499767816) (lf 1843423) (lf 1843423)) (lf 70927023841345)) (node (node (lf 103914386137229) (lf 139651063988296) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 1144016568389795898) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7583899689) (lf 8117234003248553295886) (lf 7583899689) (lf 7583899689)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 1925295) (lf 125353990062152) (lf 1925295) (lf 1925295)) (node (lf 14295916693) (lf 891811141905858572) (lf 14295916693) (lf 14295916693)) (node (lf 2056439) (lf 129753378816036) (lf 2056439) (lf 2056439))) (node (node (lf 147336437276682) (lf 107213659177000) (lf 147336437276682) (lf 147336437276682)) (node (lf 466967) (lf 9297969746852769595420) (lf 466967) (lf 466967)) (node (lf 12839492372788973043740) (lf 1112510066856788028) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889492541)) (node (node (lf 13745439023113) (lf 1144021519011135528) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559227) (lf 9371810772940340330536) (lf 12953559227) (lf 12953559227)) (node (lf 59930162520101) (lf 8707754990291166740488) (lf 59930162520101) (lf 59930162520101)) (lf 70926084087873)) (node (node (lf 122606218076303) (lf 1026943873429831776) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940559313576148996) (lf 9372062987713613070400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846282987) (lf 7231862345302922264590) (lf 16846282987) (lf 16846282987)) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 6198808653873847435288) (lf 1433647) (lf 1433647)) (node (lf 12618104419007622332438) (lf 9932529684) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 120959567364166) (lf 8389566549) (lf 8389566549))) (node (node (lf 95668115988614) (lf 878287699444989976) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515577) (lf 1035913683047874588) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 5682227753418909384712) (lf 69825498701911) (lf 69825498701911)) (lf 141304224719069)) (node (node (lf 85232590957989897477251082) (lf 1135014320561684532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16980091061) (lf 9371954888128416448552) (lf 16980091061) (lf 16980091061)) (node (lf 1099004218327990436) (lf 84671790792716) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 141304224686305)) (node (node (lf 1368227) (lf 1117024662070427760) (lf 1368227) (lf 1368227)) (node (lf 126457193447558) (lf 1135039055815114824) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177957) (lf 9445624756539425865742) (lf 16175177957) (lf 16175177957)) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 7583686697) (lf 9298167903037351002136) (lf 7583686697) (lf 7583686697)) (node (lf 16711852185) (lf 13153894451) (lf 16711852185) (lf 16711852185)) (node (lf 1040503) (lf 8117450188125295378468) (lf 1040503) (lf 1040503))) (node (node (lf 29139004497941) (lf 878307490923020316) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711688377) (lf 9298185919634883772444) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 7231790284410349322248) (lf 140202699612375) (lf 140202699612375)) (lf 115457138711704186634747966)) (node (node (lf 51129237069845) (lf 1035935129564659776) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953575583) (lf 8486313017503677579310) (lf 12953575583) (lf 12953575583)) (node (lf 6913040457) (lf 7305757406889440149516) (lf 6913040457) (lf 6913040457)) (lf 3514795)) (node (node (lf 125906229469349) (lf 1134992877669023772) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302181903) (lf 9372081019704308629600) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735727) (lf 108861583835156) (lf 140203907735727) (lf 140203907735727)) (lf 3309885)))) (node (node (node (node (lf 548871) (lf 3162443) (lf 548871) (lf 548871)) (node (lf 2751766537) (lf 864790094165835828) (lf 2751766537) (lf 2751766537)) (node (lf 51132995624981) (lf 846775145363636232) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952559) (lf 122056126218266) (lf 17248952559) (lf 17248952559))) (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 93091568007182266614972436) (lf 8412471988117571960860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569883) (lf 17180917811) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 8781650099156684619868) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 1144021518340046878) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 810740296735686696) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821469) (lf 7231862342004387381256) (lf 17248821469) (lf 17248821469)) (lf 70927023743073)) (node (node (lf 846763051944411276) (lf 1035944475614822484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 1116998268757803072) (lf 565315) (lf 565315)) (node (lf 13282196226605658472488) (lf 7231817309306648477710) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3227925))) (node (node (node (lf 872488965) (lf 3195229) (lf 872488965) (lf 872488965)) (node (lf 128655344124066) (lf 1008923973939626070) (lf 128655344124066) (lf 128655344124066)) (node (lf 16443482325) (lf 9529876494) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 108864268189756) (lf 2056419) (lf 2056419))) (node (node (lf 85771571798148) (lf 107215269789760) (lf 85771571798148) (lf 85771571798148)) (node (lf 1515687) (lf 864776895194464284) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 1071964475467087940) (lf 121510733455517) (lf 121510733455517)) (lf 114852675792889672658419772)) (node (node (lf 1261038683667218440) (lf 1008913530592428078) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 103916399665309) (lf 1035920280117641256) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852564549) (lf 8781641045777941495816) (lf 7852564549) (lf 7852564549)) (lf 141304359002353)) (node (node (lf 855771350710796430) (lf 1135030264486920288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125357547602052) (lf 1144031961552699464) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941613) (lf 9445471634152094990350) (lf 1941613) (lf 1941613)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 9297942723055982067736) (lf 7449600047) (lf 7449600047)) (node (lf 14967038151) (lf 1112496870032703508) (lf 14967038151) (lf 14967038151)) (node (lf 16980582645) (lf 140750776959046) (lf 16980582645) (lf 16980582645))) (node (node (lf 79724123619464) (lf 107212584845336) (lf 79724123619464) (lf 79724123619464)) (node (lf 8120639541) (lf 1144000075715379228) (lf 8120639541) (lf 8120639541)) (node (lf 52232909938719) (lf 7231754255613330292744) (lf 52232909938719) (lf 52232909938719)) (lf 139104664527037)) (node (node (lf 120407194837147) (lf 954870335869190202) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592315) (lf 9298185926231953539112) (lf 4362592315) (lf 4362592315)) (node (lf 7449927751) (lf 90169349013516) (lf 7449927751) (lf 7449927751)) (lf 141303956250817)) (node (node (lf 10773132748219717271556) (lf 1144050657881211000) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528713) (lf 1144052852273938504) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 9445723835731228196878) (lf 1957999) (lf 1957999)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3473779) (lf 11208351879) (lf 11208351879)) (node (lf 167133283991592) (lf 9372026936926361485336) (lf 167133283991592) (lf 167133283991592)) (node (lf 1117015867253227672) (lf 13289021510) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2089207) (lf 8707854084876131860516) (lf 2089207) (lf 2089207))) (node (node (lf 83418980732527781374738436) (lf 1008913529384468508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9150449853405299277976) (lf 9298275991627431346204) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621479638) (lf 8707529810309797806088) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358887615)) (node (node (lf 33537050976269) (lf 1144021520621748288) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819226783) (lf 1116988373153153070) (lf 12819226783) (lf 12819226783)) (node (lf 7584145449) (lf 8191237151226128269324) (lf 7584145449) (lf 7584145449)) (lf 3211529)) (node (node (lf 1368103) (lf 1026907586123563038) (lf 1368103) (lf 1368103)) (node (lf 16175079569) (lf 9150666050922397696102) (lf 16175079569) (lf 16175079569)) (node (lf 1080995317913796782) (lf 130851816718356) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 1035930178541109306) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327672045589) (lf 1062947927477813256) (lf 64327672045589) (lf 64327672045589)) (node (lf 958547) (lf 7231970438291049119770) (lf 958547) (lf 958547))) (node (node (lf 756688309946753158) (lf 3506559) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 134702859460773) (lf 9297915703657241051164) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725718605909) (lf 846775147242684452) (lf 68725718605909) (lf 68725718605909)) (lf 17114816699)) (node (node (lf 14429659287) (lf 954870334661230632) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977629) (lf 7084387486198430908456) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181475939) (lf 7305757404690416893960) (lf 7181475939) (lf 7181475939)) (lf 70926889590881)) (node (node (lf 990895282651824268) (lf 1144030866671910996) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1614019) (lf 9150593972437638709312) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 103363622961166) (lf 8255283307) (lf 8255283307)) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3162463) (lf 1409392645) (lf 1409392645)) (node (lf 1548429) (lf 1144037460319125600) (lf 1548429) (lf 1548429)) (node (lf 16443416725) (lf 806234502782550030) (lf 16443416725) (lf 16443416725)) (node (lf 1859763) (lf 130854501072956) (lf 1859763) (lf 1859763))) (node (node (lf 9961593105863866925062) (lf 123158389719136) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466535) (lf 8486367050803601473564) (lf 1466535) (lf 1466535)) (node (lf 139103322218653) (lf 1071965574978715718) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792886373586534460)) (node (node (lf 101715094446217) (lf 878304193998700596) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021021) (lf 1144006672785145896) (lf 139100906021021) (lf 139100906021021)) (node (lf 125909316706469) (lf 78074720927756) (lf 125909316706469) (lf 125909316706469)) (lf 141304358969569)) (node (node (lf 999903581552427150) (lf 1117018065000661092) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 56630687899719) (lf 1080989262411497544) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639378441600868458) (lf 7305793436785970806798) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440943))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 8265006119719660945432) (lf 16040452263) (lf 16040452263)) (node (lf 15101255893) (lf 12013748250) (lf 15101255893) (lf 15101255893)) (node (lf 16980549861) (lf 140752253354076) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570207763) (lf 1035935126880305176) (lf 5570207763) (lf 5570207763)) (node (lf 8120639529) (lf 9371909845535072895004) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 8707493781512778776584) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345131196)) (node (node (lf 837756402579759250) (lf 1080971125435793466) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341807) (lf 9298194933431208296488) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 120955675049996) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506747171569856)) (node (node (lf 10773348927599102173188) (lf 756688309945958424) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 876635) (lf 9150666041026793046100) (lf 876635) (lf 876635)) (node (lf 110621361578709332567834702) (lf 9445804900524521013262) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 434227) (lf 7895918118056491204636) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 14764925020) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 8781532987974186729532) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516339658901) (lf 1116999920441557020) (lf 99516339658901) (lf 99516339658901)) (node (lf 11585104751532957909018) (lf 9298023791147809767454) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144036915530088606) (lf 8707556831907562078216) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9445881521099734106302)) (node (node (lf 10478164998020038606868) (lf 123158389325896) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 9150620984139798331438) (lf 1581121) (lf 1581121)) (node (lf 8121098341) (lf 8117459182130410602508) (lf 8121098341) (lf 8121098341)) (lf 3178765)) (node (node (lf 11342766243) (lf 810740301567524904) (lf 11342766243) (lf 11342766243)) (node (lf 16107962512) (lf 9372081028500401651824) (lf 16107962512) (lf 16107962512)) (node (lf 7584211053) (lf 8117414150532183326740) (lf 7584211053) (lf 7584211053)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 101166412513416) (lf 1080969473349779520) (lf 101166412513416) (lf 101166412513416)) (node (lf 12544308434414017740820) (lf 12013633548) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056437) (lf 107763145932836) (lf 2056437) (lf 2056437))) (node (node (lf 221195) (lf 3277185) (lf 221195) (lf 221195)) (node (lf 9002857885867424759972) (lf 8855220867485170778140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718556701) (lf 1071955128611618852) (lf 68725718556701) (lf 68725718556701)) (lf 2072701)) (node (node (lf 14429708439) (lf 1035935127954047016) (lf 14429708439) (lf 14429708439)) (node (lf 11658630518499585720348) (lf 8412580081105698816040) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15504007331) (lf 8781532959386884407304) (lf 15504007331) (lf 15504007331)) (lf 70926889394241)) (node (node (lf 52228882882575) (lf 1080981571400237142) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 9150666030031676768320) (lf 1613893) (lf 1613893)) (node (lf 15906726115) (lf 122055320911886) (lf 15906726115) (lf 15906726115)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (node (lf 15906349221) (lf 1144046256412147824) (lf 15906349221) (lf 15906349221)) (node (lf 9003002017000365523092) (lf 990869991333789710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131109) (lf 122058944790596) (lf 8121131109) (lf 8121131109))) (node (node (lf 96217938927759) (lf 136352529252472) (lf 96217938927759) (lf 96217938927759)) (node (lf 2023615) (lf 9371810766343270563868) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520860) (lf 1071977669606621276) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139105067180253)) (node (node (lf 828746454143238280) (lf 1026927929504596020) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 8486511172588747358248) (lf 12953559197) (lf 12953559197)) (node (lf 134705543946405) (lf 6936642381429482881036) (lf 134705543946405) (lf 134705543946405)) (lf 141304358772929)) (node (node (lf 10699552943005363372067) (lf 1117019164512288870) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 98531217821735768159698950) (lf 1080990361923141704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 9445615749340171108366) (lf 139104396091627) (lf 139104396091627)) (lf 3309873))) (node (node (node (lf 4764803079) (lf 3260783) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 1008889885857742872) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255833) (lf 11006271524) (lf 15101255833) (lf 15101255833)) (node (lf 16443547829) (lf 130857722298476) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 1144021517937393688) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 9298167905236374257692) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195679) (lf 5682263782215928414216) (lf 123710025195679) (lf 123710025195679)) (lf 9445872510601273245884)) (node (node (lf 981886983952621714) (lf 954870336271843392) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523341871) (lf 9372026945722454507560) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720617126) (lf 140746884644876) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162371)) (node (node (lf 15369281699) (lf 85771571232796) (lf 15369281699) (lf 15369281699)) (node (lf 1925339) (lf 9150666047623862812768) (lf 1925339) (lf 1925339)) (node (lf 132507192090855) (lf 8117261028144852451348) (lf 132507192090855) (lf 132507192090855)) (lf 3506491))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482931) (lf 9371657643955939688476) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 15838576691) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 8707755023276515573828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117110136348821) (lf 878307491057238046) (lf 117110136348821) (lf 117110136348821)) (node (lf 16845873339) (lf 8412724190796216795166) (lf 16845873339) (lf 16845873339)) (node (lf 193522637217884) (lf 107761266884616) (lf 193522637217884) (lf 193522637217884)) (lf 2105473)) (node (node (lf 121506572230805) (lf 136352529055816) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 9298023803242437673012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8120999977) (lf 81373390077966) (lf 8120999977) (lf 8120999977)) (lf 3293453)) (node (node (lf 15503515811) (lf 954855489643642920) (lf 15503515811) (lf 15503515811)) (node (lf 14430150867) (lf 630578722608611336) (lf 14430150867) (lf 14430150867)) (node (lf 925807) (lf 8781532965983954173972) (lf 925807) (lf 925807)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 1144006673993547816) (lf 2751782921) (lf 2751782921)) (node (lf 8043744303020015894674) (lf 9127780360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056881) (lf 107762474844186) (lf 1056881) (lf 1056881))) (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538661720085) (lf 756690504137375772) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070931) (lf 15973376110) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 8191345269503022563398) (lf 8523833403) (lf 8523833403))) (node (node (lf 7822230220957683957892) (lf 1026927928028200990) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 8486285992607378423848) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 130851011411976) (lf 17248821471) (lf 17248821471)) (lf 70927023808625)) (node (node (lf 121506572181645) (lf 963886881576763476) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922748) (lf 8412724206189379584058) (lf 140750441922748) (lf 140750441922748)) (node (lf 8120770601) (lf 8707529813608332689422) (lf 8120770601) (lf 8120770601)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 1532067) (lf 136349106503752) (lf 1532067) (lf 1532067)) (node (lf 121510330785989) (lf 1112510063635562508) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 130852890460196) (lf 2023651) (lf 2023651))) (node (node (lf 1206980094170578948) (lf 107214061830190) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93696104730989123072213014) (lf 7084387479601361141788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441811996) (lf 1071960077420576828) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889361469)) (node (node (lf 31337759285257) (lf 878300895061114926) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187741) (lf 954855485617012776) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 8781541966586139164680) (lf 7852630117) (lf 7852630117)) (lf 116061638510497148659695712)) (node (node (lf 122608365592731) (lf 1035951072684589152) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940565910645915652) (lf 9372081002112122585152) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958123) (lf 8117306060842591354894) (lf 1958123) (lf 1958123)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 3154436111) (lf 7084252369413516525592) (lf 3154436111) (lf 3154436111)) (node (lf 12618104422856248573974) (lf 12013699092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566517) (lf 122059079008326) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956877) (lf 878294296514854936) (lf 9731956877) (lf 9731956877)) (node (lf 4362543157) (lf 1080949679992668188) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 76974940848136) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719037)) (node (node (lf 85232590957988797898440714) (lf 1144021519816441908) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100905971869) (lf 8486529186987256873000) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074083391570215076) (lf 6936669403027247153164) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304224686273)) (node (node (lf 1859747) (lf 1135039060579942512) (lf 1859747) (lf 1859747)) (node (lf 1035945575395639430) (lf 1144046255204073544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 8191345238716696985614) (lf 16980517101) (lf 16980517101)) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (node (lf 7583834159) (lf 9371954879332323426328) (lf 7583834159) (lf 7583834159)) (node (lf 16711950489) (lf 13154803780) (lf 16711950489) (lf 16711950489)) (node (lf 974951) (lf 8781532974780047196196) (lf 974951) (lf 974951))) (node (node (lf 46731190542357) (lf 107212853280796) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 9150620974244193681436) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 7305577260705321746440) (lf 122610245099679) (lf 122610245099679)) (lf 115457138711704186634616894)) (node (node (lf 33537051025421) (lf 1080971125838446656) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114341567) (lf 1026916379263565870) (lf 17114341567) (lf 17114341567)) (node (lf 6913040425) (lf 8117414146134136815628) (lf 6913040425) (lf 6913040425)) (lf 3547567)) (node (node (lf 125905424130181) (lf 1144000076923781148) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449862223) (lf 8855473108646722584676) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 120956211920916) (lf 140203773485231) (lf 140203773485231)) (lf 3326269)))) (node (node (node (node (lf 286731) (lf 3195211) (lf 286731) (lf 286731)) (node (lf 466985) (lf 1026919680751468596) (lf 466985) (lf 466985)) (node (lf 46734814781461) (lf 882803942382665736) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952557) (lf 129752707727386) (lf 17248952557) (lf 17248952557))) (node (node (lf 684626317392527492) (lf 3383707) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103916265447573) (lf 8486258964412544385052) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846119067) (lf 17181335680) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 9445804943405474496604) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838725143) (lf 878300894658461736) (lf 5838725143) (lf 5838725143)) (node (lf 33539064504349) (lf 8412526037910170271784) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821469) (lf 8117306057544056471560) (lf 17248821469) (lf 17248821469)) (lf 70927023743041)) (node (node (lf 990878240020267148) (lf 1080980471888609364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 1135012667535720512) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 7305604285601620901902) (lf 1925227) (lf 1925227)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (node (lf 1548453) (lf 1144031962760986710) (lf 1548453) (lf 1548453)) (node (lf 14832803989) (lf 12013649934) (lf 14832803989) (lf 14832803989)) (node (lf 2056403) (lf 120958896275516) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 13087408200) (lf 1171471) (lf 1171471)) (node (lf 1515671) (lf 7822284264148849655836) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 1153029268759904324) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792889672658288700)) (node (node (lf 84122774184073) (lf 1026927929101942830) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100906021045) (lf 1080956277062434856) (lf 139100906021045) (lf 139100906021045)) (node (lf 6778560549) (lf 9445723832432693313544) (lf 6778560549) (lf 6778560549)) (lf 141304359002337)) (node (node (lf 999886538786652302) (lf 1144037463741677664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026937276495052932) (lf 1135030259721961544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478821) (lf 7231970431693979353102) (lf 68726792478821) (lf 68726792478821)) (lf 3260709))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 7449468943) (lf 9371729699350954491928) (lf 7449468943) (lf 7449468943)) (node (lf 14967038103) (lf 1062947928283119636) (lf 14967038103) (lf 14967038103)) (node (lf 16712114405) (lf 122060555403356) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 954870333587488792) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 8412670146501176623132) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451359) (lf 7305541231908302716936) (lf 69825364451359) (lf 69825364451359)) (lf 139104664395965)) (node (node (lf 102815008776339) (lf 963877535123947578) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592303) (lf 9371972902526925963304) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563297027211302) (lf 103363488743436) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141303956119745)) (node (node (lf 10773348927599102173218) (lf 1144052852273938499) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 4899512329) (lf 8412724220483030745172) (lf 4899512329) (lf 4899512329)) (node (lf 69826572574823) (lf 8781650056275731136526) (lf 69826572574823) (lf 69826572574823)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3539315) (lf 13355835527) (lf 13355835527)) (node (lf 167133284139054) (lf 9372080980121890029592) (lf 167133284139054) (lf 167133284139054)) (node (lf 136353804877976) (lf 16577511494) (lf 136353804877976) (lf 136353804877976)) (node (lf 2023655) (lf 8781713118765142343716) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840616371454885892) (lf 1026927927893983260) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 9372062967922403770396) (lf 1531963) (lf 1531963)) (node (lf 1008928926708973726) (lf 9445399573259522048008) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 140204578824415)) (node (node (lf 51129237020685) (lf 116561319460936) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325167) (lf 1144009971320029230) (lf 17114325167) (lf 17114325167)) (node (lf 8121016393) (lf 8707745985290935238668) (lf 8121016393) (lf 8121016393)) (lf 3227913)) (node (node (lf 3154452519) (lf 1080950781652107294) (lf 3154452519) (lf 3154452519)) (node (lf 1966304) (lf 9372026979807314968678) (lf 1966304) (lf 1966304)) (node (lf 1144046262788374702) (lf 140747421515796) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 105562780532800) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135043605) (lf 1071955126732570632) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007699) (lf 8117414153830718210074) (lf 1007699) (lf 1007699))) (node (node (lf 756688309946753156) (lf 3539327) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 134702859460757) (lf 9371702679952213475356) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057749) (lf 882803944261713956) (lf 68725987057749) (lf 68725987057749)) (lf 16846250171)) (node (node (lf 10671546515) (lf 963877533915988008) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311925) (lf 8412553059507934543912) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 8117414143935113560072) (lf 15504023779) (lf 15504023779)) (lf 70926889590849)) (node (node (lf 1302559) (lf 1008923977362178134) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 9298167925027583557696) (lf 1630403) (lf 1630403)) (node (lf 8255299691) (lf 107761669537806) (lf 8255299691) (lf 8255299691)) (lf 3490073))) (node (node (node (lf 2483134469) (lf 3211615) (lf 2483134469) (lf 2483134469)) (node (lf 1941693) (lf 1135033559599251558) (lf 1941693) (lf 1941693)) (node (lf 134705007206597) (lf 882803942785318926) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056518695862450) (lf 140750105870396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961593105864873598986) (lf 125357412974692) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466519) (lf 8855301932278463594524) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 1112511168515915868) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768237)) (node (node (lf 10268876937) (lf 878307492533633076) (lf 10268876937) (lf 10268876937)) (node (lf 12953559221) (lf 8412670153098246389800) (lf 12953559221) (lf 12953559221)) (node (lf 134706081079493) (lf 8117206980551277395980) (lf 134706081079493) (lf 134706081079493)) (lf 141304358969537)) (node (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848834) (lf 1117018059967332424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639378441399517284) (lf 8117450176030667472910) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457327))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 12819226767) (lf 8855301930079440338968) (lf 12819226767) (lf 12819226767)) (node (lf 16711868629) (lf 10335739930) (lf 16711868629) (lf 16711868629)) (node (lf 16980549845) (lf 129757271130206) (lf 16980549845) (lf 16980549845))) (node (node (lf 10134659219) (lf 1080971123154092056) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 8412724189696705167388) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 8781280757807751200776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345000124)) (node (node (lf 981871590655615122) (lf 1116999922454822970) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228341791) (lf 9371981909726180720680) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720846534) (lf 122055186694156) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9482770506746634698944)) (node (node (lf 99517145063587) (lf 83572547977240) (lf 99517145063587) (lf 99517145063587)) (node (lf 12175328519692063621130) (lf 8855464099248444571744) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 110620845065368920025317422) (lf 84672327663636) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 8264852999531353325596) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 16577691740) (lf 6376104027) (lf 6376104027)) (node (lf 17249018101) (lf 9445615774628938547260) (lf 17249018101) (lf 17249018101))) (node (node (lf 117108525703317) (lf 1135014318951071772) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819341499) (lf 1080950779504295966) (lf 12819341499) (lf 12819341499)) (node (lf 1843297) (lf 9445426594857286320136) (lf 1843297) (lf 1843297)) (lf 9445881521099733975230)) (node (node (lf 10478164998020038606860) (lf 125357412614216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592317) (lf 7822284277342989189172) (lf 4362592317) (lf 4362592317)) (node (lf 7584129097) (lf 8781541968785162420236) (lf 7584129097) (lf 7584129097)) (lf 3195149)) (node (node (lf 11745435815) (lf 837761899331797032) (lf 11745435815) (lf 11745435815)) (node (lf 16107962512) (lf 9372081032898448162936) (lf 16107962512) (lf 16107962512)) (node (lf 70926084202605) (lf 7305793440084505690132) (lf 70926084202605) (lf 70926084202605)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 101166412497032) (lf 1116998270368809024) (lf 101166412497032) (lf 101166412497032)) (node (lf 12544308438262509764628) (lf 16577036300) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007267) (lf 108862657576996) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 107212585435160) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 6862999529118679597084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492374438441861204) (lf 1153019921904435236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889607277)) (node (node (lf 14429642887) (lf 1080971124227833896) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696767516) (lf 8855301938875533361192) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8634112179769926238370) (lf 9445615746041636225032) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926621089889)) (node (node (lf 10551960982613777399830) (lf 1117010368419266646) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042054213) (lf 9298239982621621616704) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846266603) (lf 129751902421006) (lf 16846266603) (lf 16846266603)) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 15906152589) (lf 1135043455203901560) (lf 15906152589) (lf 15906152589)) (node (lf 1761367) (lf 999897533097164814) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 129755526299716) (lf 8121131093) (lf 8121131093))) (node (node (lf 86871083442310) (lf 138548129792067) (lf 86871083442310) (lf 86871083442310)) (node (lf 1368215) (lf 954848888547246108) (lf 1368215) (lf 1368215)) (node (lf 1135028616763703452) (lf 1071986465699643500) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067180221)) (node (node (lf 1269787) (lf 1035935128759353396) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 8855446054063609479208) (lf 16980123837) (lf 16980123837)) (node (lf 1099008066820260036) (lf 7231790286609372577804) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304224751857)) (node (node (lf 11208532131) (lf 1135033563021803622) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044231) (lf 1117019159478976584) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175177963) (lf 8117459183229922230286) (lf 16175177963) (lf 16175177963)) (lf 3326257))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 131404458745999) (lf 1080947480969412632) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711868569) (lf 16577232932) (lf 16711868569) (lf 16711868569)) (node (lf 16443416757) (lf 140753327095916) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161240211) (lf 878294296783290396) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 9371954881531346681884) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 81372987424776) (lf 140202833862871) (lf 140202833862871)) (lf 2089087)) (node (node (lf 1286173) (lf 963877535526600768) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 9298275998224501112872) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 7305649320498383061004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227907)) (node (node (lf 12148088997) (lf 1008892088102420508) (lf 12148088997) (lf 12148088997)) (node (lf 15705260226) (lf 9298240000213807661152) (lf 15705260226) (lf 15705260226)) (node (lf 140203907735787) (lf 90169885884436) (lf 140203907735787) (lf 140203907735787)) (lf 3522875))) (node (node (node (lf 9740205152083657170950) (lf 3187075) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1532083) (lf 6420223628153316507676) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 15839158380) (lf 14967087323) (lf 14967087323)) (node (lf 2056315) (lf 8781541999571487998020) (lf 2056315) (lf 2056315))) (node (node (lf 6641530511650192507012) (lf 107212987498526) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001394393243) (lf 8855464062964560855070) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101321437) (lf 108860778528776) (lf 15101321437) (lf 15101321437)) (lf 70927023841401)) (node (node (lf 103914386186381) (lf 138551552344136) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197728441) (lf 9371810779537410097204) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778593321) (lf 6051198666989325418510) (lf 6778593321) (lf 6778593321)) (lf 3326221)) (node (node (lf 15503581351) (lf 1026913083681701928) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 1112466082901360648) (lf 14698586323) (lf 14698586323)) (node (lf 8657969263) (lf 8707754996888236507156) (lf 8657969263) (lf 8657969263)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p31722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1862808cfb91575403e0248179201b03640834fef803a05727e5c25b0b4e3fba426c84d11023f2a805cffb0c6d402629085b2a00f00e42948760a00b1bbc31b500397160fb450b4fd580420f7a7ddc1a51f7502063ab8fd50bdd01fe040800100fd400615d83809f87015c7e14fff872a12e421b84271fe51e36438878c904b21e44124ffd838207aa7fdc39b0b520f7a7fbc5ab1fed3fe603180c9017d3fde2d486369feb0bac1614fc784b63f1a7f9c3df1fe316942d186369fdf08b400f80c490a700e442980a29fdb0bbc1164f3f872a011c1d64f27848a065c06248538efa20ec4298ede90373c9c40d450388fe140c79f84f09fd712242d283de9d6f3adc4264fe9804a0f7a7f3c48b02b13f960e3822c9fc7183437585ee9fc30e6c31b4b1988fe3f023f0c7bb11021f82589cb1906122c4a7efc2e307013f7627c84a29fb70a140ea4fd985c20e0a7ebc29102093f56122837504dd3f4e1ee822c9fa310242524fcf80c603240604fcd90a20c7c3f1c85f0fc51dfe3f4877e9f971eec1374fc98b4e3e9e7d3822c905b22044164fc78b4e17ba7e2c42f09753f0e108807c9f83169c1ef450388fe1bac28184f08dbb036436e4fbf85de3ef62d3822c9f77036424581569f7302a45104fb7805a028a7dac6710cda13d27d9c6710cda13b27d8c1ab06de03127d7c1c1005139be294852f1cdd3eb615a86350ab13c86336867b1e41211e42383a49f5700b403e4fa985f605623cfc85f0f3d3e9e0e082429f4b070411646bb8d761b1c31b4fa384163bb27d0c67b08e13e7e7cb80a29f3b1aac0b985b51d4e02927cdcf8910613e66141828100513e5e75385b49f2b08445974f938d3a0dd43aa4f91805a08447754f8f8eb617943aa4f8d84b603023dec83b0f79028601c80a08873014421c83aa9f1700d40538ea70b653e2641d88529f0f177c1ef4f1b8cda0dac78d46f78cda1bda7c2c3330d1e1b527c1c2e904393e0613e80f505ba0a7a7a4c60d07e91e063c0887f0ed5205640a83d68edf21c43b7488d9e9222327bfc7831efb22044264f7b86ce1cec1c442f384ee05041794f7984ee0bca7bbc2af055606b2447c88f111919f633582e90cf93dd623e819902853dce15d83889ee33dac05147f991021fe27b7c1431edb1e643ba40a181420e8c7b5c77f0fd220027b4c80710e21e127b3c137011d1f1643c87c49ecb03a414547d7911e1f5a6edc1691bb53d8e0b48cf09ec307ec2ad4f5f8cd619f2789c66b1e253d7622684ee9eb7108431b4f598caa170c3694f5786ca0e227aac66b05d23c4a7a9c36f0bd93d4617083670705352e07d84ba90433d2441047c982e2352a3b3c7670f910a2e13a828a9e9f19b434486f29e9b221c40d4f4b82ca381a19dc27d06760b6432c829e9e3f19bc78f4f49911e21ca7a3c5c70db13d163f7887790f221da7a1c6550dad3d063b2887a854709f41514f3f8d121b5279ec7c310e906ce2178106835f06bc15d81b29e77354c79cc3c91aa13cde70383c91c113cd60b28d449beb18b43694dd99bb205a46fa4f338cb21b5a3f9c7670fe53cc628584ba9e5f142c25c4f2d8a2e14fa78acf1502591e5643c8794908b21944224f2b8cd6193c78f82ad0cf93ca6335865305be19f2793c8870f25219e3c881288ed31da443386189e4b3c243c84f238f861e4a790c2ad05561bd431685589e3f145c2ad4f1d8bc215723e1c8870f853c6e34a86f68f971da43e582a69087223c4214f1980f233941e48ce69e2f07fc2f1855c9e2b1e5443c87ee9e27193433e4f118d1218da3cbc1691bcd1d963b287969e1f09fc33686950c6d0a7613e829c854309f41504f0d826e024a1aac3551e171a14178c27705e13c264478820962b1a2437a478f90be1e3a36ec48502ad0a6e13e829a8db31b7430e86d896172a14585830f16293c1e32a86db1e0b18b42a045498cae1b6a2a1c66f03fa14742ac438b8a86187c2a4438787160aac1c34bf3973a2fc43828bf29e0703640ab4f01809a02b277fc65b0a7d3bf639e83670ded3bee173821c9df301240564ef7889a0f0a77acee10a52211e3ff858b0ec71d8c4234ef3909e1fee43887fa888f19a42234ef18092061c05647b7809a0eb21e2c3970789087e43287b68437086c156821e9ddf07fc28b85589ddb00dc775c0a31dd309b4773c77711021eea761c3cd1d85138627081b09dcb180c76f4ee3842209b2770c38d0a5200cc1d2476181461de43b087fb07493b7e29485b29dbb128c76dc77b1db3217c4174ed7871a14c401f83a49dab0ffc31b4ed38062083403e4ed18b420f7a767c59b07bd3b363ff87b190761ec2765c4870c6d3b2612780b49d8f150430585589d8b122c1ef4ea5806e3a94051c09901453b0e02e807c816b026c05a4ec1807e082c29781d09d7f02440478ebd85ce086275dc2e307113ae64438868900721fc4014eb791021db275ac5f90b653ace013801907593ac603080b49d5f182c1f94e9d86e21a2474e4ead8eea3aae43f87808f3321fc3cc4ea98f3622043c14ea790a620ec3be4ea583a23a8e3bc87ad90e21eb2750c4970c8a1aba41fc841107d3a7e1fc84429d3b19b4271872f0ded079e1b58695060907660ec81e700513a6e0ff855e9d3315842b28bc296f70b341698b7a9d2f07ec2ac4e9588a604542394e9381520652748c0a90485) (ReplayFast.packedGroup 6 0x1ddc05150f18b3e167431b50ef81fe040432f829ca1db197415150eb81a6058442050e9877609142a585ec9fb710241cf8fdb0205439e2cf859d216d43962bd8a92a1c7096c11648378fa620da870c39507bd42b61f190aca1bf112c20350dd891e0c0c0ad489d87d22272868c3e921a1436e06d84069ed314ec81f410987763da475841038212005c08150d9a08e3eaa86bc02d041a42bc8348faaa1ab123431b50438d961af482790430c6d434e869903ca137058484d50d3a08e3eda050c16f08260282868c1990165433e20980ec8fd3102421f846a8b331fa42cc50cd87924322865cead1d61428e02390a2a19314bc1d250c788260e8a862c69d0b95430e3ba80a6a1830dac34a86fa9d8f0f8c76350bf8bfa3e42422c5170ab11f3642287cca17b0914136507587d641d285dc211079e01f483483a2a17311f440a87a3028542de21184310c6d42d640090b38efe029a856c52f079242b2858c8030fed42be29783cf074942b61d2854d0fee200c1dd50ab808e10ca854c777014d429e32b86d6a14b200c3b55077807a41da851c069011d428606981650285427e34c83048237045c08d8028a13b3aac059509b81a6050a84cc65b0879425e35186050b7142562d784a4a127007404750918fee11e43e7508f836e3ef2846c6030b6510ce219904aa11714841d65089a096421e32d8540a10b00ec0ea80ef2107148420483aea10301a40145009a0120eb283fc6a30c0a16d283ec44d07813fb60db8feca0f714840e85079a0d20e92771c7bd1dc541de2d98ef307f541d602b8ec8a0e717c4279854b087e0ef2838c477102941be3ef8896a00f05bc01a80a6888314d429e863687f7104c1d340d5881a110406a83fa9f5f193c28b85409f1721842eb4f75808e3dbe03480909e3b1ea44494ef588f2034c0a34ec78a9a0eea74fc02d014d3a6623e885e9d2b015c059489d80ae02d2443c06f018922161278eb0910306644208009016521fe2c8824f0bb121e602b87751d5602d2438c069072e3eba437c81d083120361778fca837b06f4406486d88fe3d72423c38d108d028604c80a090d702647c5476180721d82434c5171d8d21963388e9490bf00d47b74857871a401a424c3cf1de9210604e8f748f2f05843cb480f8cda3c722a7c6670a9d0e8e1c683a2874f0e341d343a1871a0e821d2c38d07490bd613b82f4888719a422146758cd23a7a331c6630ce9111633484448dcf199437346e38cca1b8a372c6650dc90ef61c783bc829302740a44147813a051a0a2c09d02890ede1c783b687770e3c1dd47f58ac63a620a1c09d028502de04d80b6851309d4144428d84ea0a3205cc09b017102ce04d80b287730e3c1dc40a581320292053c099014d1f7e3fa87de8fd321e440747a990f21ea23f3c7e90fcd1ece3f487b28f471fa43d1478b8fd21e2a3e9c8810fa51eae44087aa904f2104413481d908220723d2c8410f4906f643281bc9077221c4344835910e22123ecc8870fb11f9641d87e4902f217c44e401390e2004a403c871100d1f3e43f87ce8ebb21fc3ae481390fe215a408c87f106918664378618901f21ac30c480d90da18622ccc8490b310fee40b83fa87af20441eb47d3901e0f5a3e8c81307ad1f3e40683d6854f1f4c15347cd8fa20a9a3d4c7cf054d1d7e3e682a6837b1ea40de40138ebe004a3aec75d00253eb61c683cf0a5200cc8304eb187ca026c7584f618cde3d8258ac66d16293c5e3378f169ea31cec7a84efd8cda3bf2777c66f1ddd3b861e78ee087830e5c1e046f38cda1bca37dc66d0df51bd633686f4880f0e6420346f98cda1be2070c28301c10a7e13e829e8ab719bc2ad4e9b8cde3a6a2afc66f0abd155e33785569d2f19bc74b45598cde15622aec66f0ab90f1e1cb83c687870e5c1e1451f8736147a1d4c39507510ebe1ca83ae875b0e541d644538ce2114a1d8c395076118ae3158fac88730e5421c506d8e7e3d523dbc3950f6d41ae20484ba90bb176426b883990ba217c41c4f6f813205840698f6f014d089e011822702b541a63fc876c8763014c21b853d0761413e241904e9f5f01147d750678a3200a2430c83b10c1419637085d8a0c7011c1d5c39508560eaa033c06500ce0b0a830c3a520bf3bcc2d94773808202b204bc7e90ee5025604a8015012d417632a86d4a0b70e5421580530755416628783f4a0af1aac251505580ba3eaa75cc2a70c323ae43e6425d80da0974060505387fe1242828c1a10585413e24086368fab0a9c3fa87d48f3722043cd4fe58b523f92826c2c300da094c062504b872a0eaa81bc48b034a40da824cd4f1c5e05a4702407f842201fa823c76d0eef22043bb504583c6086a821c39907bd410628283eea07f0e5402983ac9cef39cc3518e76a07b00b480941e784fe079a81dc96112da1c244b4482f905e217c3fe503986f640ba81bc157206b007405f50338d261bda818c6ab0b6940be016821101463b9c139502d96be2d0c3848b62a0573b9c137502984ae0b0a813c06300860232812c2e3200204f2182c27f06d20c12811c25b01894086810817302d63512810cd5502ce382a80fca2314321c2450f501d84fe0c126e6c6a50d56373280dc6a50d56395280cc3f107e6142430850178b5618da3dfc7e90f7d3f1627f8fc4a02b085409a808ca0270844761486990d2)) (q (ReplayFast.packedGroup 6 0x10f2935c0df080d49a6284860f07dd47b68f680a6a4cf47b405251b3859646ca932c10f0ce9107e24b8645083d1b8e34086e2a4c70b343315261a44a06d288dc0712235447e08180d90ca60b7c88f8100a33706048cd525f81160b9c09e525d86f638ca92dc47f09d949660b38880875f01341d75257826e11ca92ac86508d1494602d87ca80ff0f3c03f4ffd804600640824eb99ffa090a5bbc44d08d12abe1fc841a94a30d9492840e7955e294407380e516ed29465288a4694a70e5c1ef4a5194a203ac52945138a263ae2929c06f0785494617183849fd33fa40ad5125802a449279ecf3d051942be01f90aea49f0f941dc524d849e09b2557ca47154203a45574e9583323a52925c50b07e149260c48102a48f18fc33152458962195c3694da989c60dc437c4da5a48a36942948da8a48b14bc2958db8a437486c5988569165906ce13e8283036548a606980352452051a411c4c710451fc60f385ee843f087c3f852438072028a920c5e3078948fe61a8057181548f612a8259058548ee36484c0a473082c5a452378a7e08cc2a248818f323aac1f48880a46b0e94919cecd03a948c6143820b03a948be338866b08d948b602b8061199d41a68348ec2a22300e4888522b823200a2914c79f0ef6029a913c66f0cda17c2912c36d06d23ef2911c42d209d48863b38618a3ff131433a4aa9898a110a05cc06107ca02e2551cae515460c4455451fda3fe47f290fc3dd0c12172a90ec7671115486e2c1856d177d48662b585810b0a2d4a90bc0391ee20e8a90ac3dd242719bc33685eaa423015c03e520f82ce0292906c0710789482e02780fea17700cc85d4761871a1d82904c5290a56325a903c0d322014816137918d1d61440688092039d522102900cc411d6232ca8c0c04f0206040413e9180a3ff47fc90085850aee2d2a900d1ff16b215fc5f551ff8b02161c2bd8b48a3fb47f48ff8bb50afa2f0a8ffc5790b062eda8fecb2f166215d459551fb8eea028a77bc39722c23bdc03780cca3f318341f751f780ae427684e8774a3eb17e42da51f3832e13ba8f8c06f1ded47be0b7900723db3b6c25051eb88ae0f0a8f4c0610775479e06380aca3cb0f740a9822ca3c7023c04881f70265478637084d6a3bf1dfc4314f979f2e029a1dcc0610771428623c90a095eb0dec57a51dd905e12923f3c7e71065476e3d18832a3b320bc25051d7826a0a3e14780fea3ab00e40535095871a00e4209816f014e1dd43bc877b0f9e1fec76c9095074d474e00e8485030247461ef822902b5473e17d815a8d1b178c0ff85588c2b07dc10c4443821a0b2c09487910f263c243e184430c2a0a2a096c10b02591a2e345868d07bd10ce0288432a39b0d743725193806e14ac8c951cb8d121cbc369433986720e128e4c06f0181471e34086e4a38b191416883171ec9470e71d91c18d4638fa8dfc0690786117404751bd8e5a0dbc2f28b149e8318fc0948f410cc546ee38291b986a60df28dbc35106f93e067c386f4868f0d1c7c051b5821646ce0748128a363052c18251afa35e2cc45968563165546be8d7857d0ae22eca8d7cbbf0ace2eda8d6c35123571c5c16986631e8b3d141be51a98d121bda7eec4771fb9469e23f83dea34b413c35e84b8a34700dc05148098a563a921ebc38f07ad162e2c587631011468625d84c108ea1a748cfc7cf109616d28cec59b0b9545568aa8f02a337121425d519987ba12ea8cbced9093d1ece3d9885487af3b1c2c883d6a32b3df42d951938b66464675380a2a173034c85c518f806a028a8c6ceab0f71462e1cb8ff2a0c30e34294860320c146267559168a30f00740495185891606d28c1c59b0bdd459632e9164a1c7169c871518181ae0b0a7c5c13902011f467c587d0a2ff0e943ff88010f62025c0e8917d801601f28bdc6031f5945e6347901ca2df16448b79142a2ef3b340e85175812e01f28b9c01d020945262449148a2e31224243914ea2df3e243e8516d807e14c41d3516b91221b928b4c06107ca02ca1ebc80707ad459e22883c29f8b11fc0c38fc4a2cb07a414e5163849e02da8b0c06922bf0e5c77b4ec987d63b228aec24f1d621e144038ec6a2b7146c1e35159897a12ec32b868b0c6d455e34a836b0de945561b4815aa18f00f486345ab8b5642da8a9c0730ab20f028a8c48f091a453e29985370c6d45363b5914b90063b1a8a4c5ab07bd451e2eb914590c21e228a1c5311d69450627f84b8a27f029c3be87b11d813ad62c88eb4826704ec09982c2a27b11fc768513b87ce1f3a89cc2dd053d44de1cf8962a26b11fc27f84baa053094c8145133835206ac161513182fa03640ad512f8eda1ddc74f47df8fbe1862896c2ab036144ae23e8142a253143425c4fd782723f5a893c06b00da0b0a828c1a320a13d3687883de90470fe4221841b1e9a208a892c01f03d5448e7f88ec4a24304e409882c2a23f013c14e511d872e3b3a786c0431e19446e03982c2a2330364021842f026e040288bc449080d444e1e491129d5b02cc75680a6a22b166c7625113807214a4888d0f5014d443e2d38ec4a21b13e424f510b9ed60fea884c58f0459441e0e3851ea20b066442f50f3a1e63ac2881c2e1043144061f48199016d43fe07f865f020143f62178102a1f70b6c14e50f9807214bc87bc0a321eb3dac1d250f38f06) (ReplayFast.packedGroup 6 0x33c0a45383868607aa82fc5290bf2164482f53818ffe3e242dc50b9813a42e29bfc365067a0e0206ec0dd00514df601f853120bd4dee13e828103d50a6e0ef82db06860a6a9bcc5290b71432601f90c8a6ef09f414086230c6a14fc0f55015857206c2109c21504260b0a0d4c17b02b504be05e81a9202a04ba9bac1110585053e01480d72051045e08b814ea6e3062425d412f825e06c20d4c04500c606a405e9370a02b011403180bd202a41429b9c4eb0ea94dc680a82c2a06b097c4434fbf834a40d40ae41499f7e052227ac4f508ba13c28cfc5910bf2467a7e6c6050d4a3f342da508f85de423a9b3d3670b714dbe00880eea2df0e348b7536d80323ef29b5c03f0a62450c3d981d0a6d33e242db536784e64d967be87baa6c703640bc8100a6c303640bd920aa683122c9a0535f8a6216ca9aed15907bd053e1b4814f03614d6e2eb881310954d6691184bb0d9e413a911c4bd24461302898c48522614d5e03180451f311e5e3cb935702de382a9abc7971bad4d560ca934103253fbe0d28fef01894d4e337867100de0f1a8ecd1d902e605bc6f051d99c5e05b46f3413188264764863412180d606a422780d7026204829a8c66f078d4d3e141827f02b54b3e71081691c0531762d085ca83a708cc0e98c5c863b029c967831ca27f00e489f534d8c1e4d2e28883eea6931b440c1850b09794d1e06c817b009e0a4c0835345891e43529a1c02302a94d0606c815ca5f7197414e52e78c3a18b42a250658ce20474161502787ce41925f7c54d0bf61b845f7412f825e409a8bbc03f22ed4b8638192e0a46300ec91852298c964bea7b6c1691ed9441623e9104a43705849144f4185ae3d028dac2cb236946b631d91aca15b00fc85640d5871e035243fc5f910fd3e7604c8f9c90d319bc4344b778a0a2dda90cd2192435475e02191d686730b6419c50cd807e4332050c38d01410fee01e83faa5b30d4c97351e987ca47a2945c35925b11906320928aa22f121c88b4ef582ca3bd282fd05f07494cfe026904aa20f16a488343478cb20d1a99ec3c90749074e297803903a54cee5208a230e2e290a99cc48514a54cde1e48ec6a23305f488c5335822206d2999c79f0ef64752998c5f90bad074e051877d0f62074a997c47709a94cb61cb8ed0a3c313e48f0532b819a0fca147c139051d4ca632e853e9ea73d4c2f5532780860e5c06c929f00514c9628b8e96a21700e4885900683a709e413a803703a541ae8f9906b23a91b760be86dca28311fc8a0506f819241ba419c8330efe401a991c50107e94c8627b83f0a2bb01848ae41338266024a98fc54d108d1dce0658772a63b03cc014531b8ed2220c3575319879e215a98bc3df1fc30e647f05175879e45d298ac3cf1f8545d610891751dc147460c0848523ce005c00d91d0a62720b47be84a107aa16ca7f9d0e90ed512a61ca842709523fca988c521207d4c3e2908eb48b570e541ef8ffb0b554c3622a83c087af0f341eb530b8a420ea2984c47709494c1e023904aa13f054c84f5177a2ee0e92982d0c702514c0e02683aaa3c70fa40595175a2ea200289dc477227545361e68ec6a0df018c7fc91e3229902e606980b88dcb0d6434382f120de1b92980c0d902a9179e2f383dea5ff1a1435750498c920a2a810d02120914bf62639264a5f703ac24c8aaea5f3197c07d9138a5ef0b5c92352f5885e0a7a979c42f09713c5608582d11e2a46da978c7d70f814bbe323828aa5db196414e52eb81ea0632931c64124c54ba61b786f8a5cf1c14972c6810dcd47de8fb8e9ea5c703a48f752e186a61f0c3f6837ca5bf198c35792dd906a21d22ecc3eb0bb13dae01c80a31ed645b296dcea303a546ae31d91aaa51b0dbc8d44f6d88f24a347b680a4a5b31a1c373512fa25e01f296bc2db0cba079415052d581a603ba969c2df053d4b4616f8653053943a61f290e8a59f1f8c3bd52cd8ede01ea965c8b50051478e1b691e2a59309bc77380a6a58f10bc2354f6780863d9a962c64f0cf920e62ed883909a502e60cc88411d5202e2961c33d070d4b0605b918da31a09ba394c37b0d4e1ca295fc6cf0c6d4af606683f09f5312140c18fa8a577082413952b985f60552928c05924a14ade0378028a56b11442aa82c2a56705e477c52b1a0ea093c9565295a52a3ef2957c3ed172d3a561f48e9496330e5c58c52ada31a09b2955c3db0be14a4e1bd9292a5530afc10b52a785ba0a6a952c5a70be14a8e28883f08bb3176405a525b889a496a8f8c39723e14a8609b80948bb31e2443085d8a53f007c2a183c4a53b0f8c1dd529b8aae15743168fe51ff60ae4245901ca53301a41e252978a2e155a94acf1b0be1453603180c09d8701741e6914d1d853ba677480a4a5271a9c18f529183021dca947c17b1f754a360b481429db73b6c052485d817e03040cb824510b94a2e166828ca5131aac2c88f96a50f01bc2a883c49fd3123c17f8fe887730f941dc50e980c23aac40190e901694a1628283f0a37f010406591bf24e54a0e020904aa3e700e41d143b990063aac03083b9016610fc8f952818a160fba86bc3cf00ae435a1ddc05d077549fe28083f0a0d7057c835527d8d223e0293dc3a3105e127a93cc7ff1f1216c293bc51107ed49d630f843ca4e7032c1f85271894649be8598832a4db18cc30f8517075a))) (q (q (ReplayFast.packedGroup 6 0x533e0b99450a99b17d42a6859107c6175aa65c5e529930dbc37a54c78caa37d42a354c587920282a61d4bb17e652fea5d94bea97b530c5f994bb2979530e383870f0e022e8aa60c36d04c152fe38d8bf6a9771c8438594baa97b1c1c37f8b9ea9771c5c5fa506586da4192a5cc6ff0e122e5a9d1c2e1274542d601c90b5074d4ab695680b4a96f0e5c0c084850a16037c1ef91d322b252d628d83c482fb10bc285848502fa12eaa59c0c9249506a624781a8a963011c79f904b0cb616a2a57d3551fcd52b62458a52a9573aac76453718a024dc2a54c01500e621141d654a78b4216a62d48540a94b061477c54a38b2217e481854a1834a13c2a4fc50923f1490692083f2a93b3cfc8439306a937182c1fa451d83fa14742ad414f8382053aa4cc28b02ea1e943e3428d859603a41464d478a763cfa089c111022602fa69ecd671a7a05946a354978dfe2882a4aca311469524e2ce851ea9230f248ae548f81820db405f46878d0e0bc2a46c169014d0466201811901c1478e02b91e2a91701bc1e254898f36050a7eacfd50189521e140827d009e07aa95bc28105060e5c95b5485848a093ca3e54838b42506a9e2c245278952061228fa2a8ff0a0413f90e2a8fb0a0413f8fbd197d51ee43a8662a8cb05340c9513184fe51940b98167188e31cc8988c54a8f317242a34a11862a2c22506c27f04fa28345088311144151de60b8209193951d61ea84a4a79f09fc14193cea8e70104840518585660adc13f828302aa46149a75189a3121dd2a38c2451f7951960af816f02c231cca328c54a1030a041418397210151be0c09464a8db10bc9e94fbf89163efaa35c06328a52a9e55d8311154d4f4e021813727a551a632392fea8cf04fc0c75465890a4d3aa31d09f110d0bfe01c80a70efa3e249f441a981b20bfc0d454618a361562a2fc65d0c6d037e22580dea297417c9f480012296212aa2ec0d90325512e34786d6880f071ca2540df81be101a9d2c2dd2749516e34e84a6a29b01748a65341834a4d02a2cc0d903510f5e02e83e307ad515e018820d1d8542c602e933721623b82a06c6a328194a7602e90ac8b1715342fa83cd041a14ac2c5929ca8ab19641515453872a011c7cc5451806e029a41ec7a310794c7e023906ea57f14ac95f52db806e00d46f8485b82da0a1c96d80a6892b12541d0480790b2216c3fc8807074a000476352338a5e4c7a3d7c78f0f5d432623180949c2f432429792329bbb058470b4cc1997e33041614dd99bb2059c0b98ddca89f31fc64182c2a89b04440d8544b8a8a197432d8ffca8931b440c152bf8b2217d443546c18d824afaa23c52f221550c6a188d9aa88b48645e18bbd0ae22cbaa21c0691e194fb69f68e0ea883122ca15915f034e446aa1fd18502b550f61a18104a0d7501428087750fee41aa203c421080d50ee71981731ca150e6217923a9e6310bc798543780d20f0aa1ac169110150ce03480930cfa11caa02c501280950c60b98d94a4df00e40b9926f285f1a9c7ee542da5a211caa15c5051eb950a60e2822ca14b39440b48e0e9ec73d8c68043bba14a0eeaa13c3670bdd4f4e14193d29e0705ec7815425834a02faa11c5091c9d50861cd851b07bd4f1e13e93c6a83f223c373541d8a9641f2518c6df203e1c2c3888a30a83709fc140822ca8031a94a005191a32216e2a0cc3e90f9d505e3519400a82b3ca40f554139db21292a08c069078d503e31786d2a1234244863540d8b2217dc2d8540b8b2217d42d854098d4a16e2a03c0230032041aa02c47f0771500e29893811dad3e5e352816d1f2d50062fb9388a7ff19ac3368758a32300e48c852b58eb61d5c33d86ed22360f0c95a83c4a7fb446c8af53fb8b2217d47d653f9a68a0572944c17325114fde09c843508e53d6e25c8a5f885a3d6a52ec50f23f1275e52f89d707da29720c1c485030612f29fac04320dd4fce9a9806f072e010c7cc906ea6c30a4c9b052f38a164bca658d3531961405e1168fe5202d4fc60f38fca9fdf122c7f753ef831213029f6c1671c6548ee0c4923aa7d700e499ec52926794fa62c88ee4837b09e40de53e782de1a8c7cb53e588fa486a9f1c3cb20a93f5e0278fd6a7c3084476153df862e46aa9eed051110d4f6e42a877f23454f6629493d787921d829eac39b038600a29e9c27d0209165e17d824288f7165c23d87cea7a307fc2ae53cf890a05729e6c6550a8d4f2e1fe8452a79304dc2178472a78f0b6416153c584fe0a047de53c387ce467a9e0c7fb215d1f5609287d4a0d300cc770821120d14efe21a829902094ede2c887d0a3b74edc8ed90a0a77b3e6c2dc53bb887e065c99753b99dae14c49d753b788f2104c0b284a085230a4408153b5813a11e49cb53b38ce219b427953b18d5616e29d7c6ab27014eb6355816b09454eae7d886930de94ea63988b14a74f088c1a553a5a5f20a7c32c84c0a7470d8c1c153a18cd611c29cfc59122754e7634e84c0a73716441f187cea2fb16441f187d2a2ef00cc76b8531041220048bb809722f920360cb880ca7331d441c353978d56467a9cac3670df1036e21280daa22f441c31b40db81b6445a9c9d2f70b194e1e9c3876ca7230d14081538f8386147a9c6c54b07894e2e36284b89f9b0dec7e653898b2216d29c3c7f9215d4e16336866f254b096c95241498046) (ReplayFast.packedGroup 6 0x2a2a0edc55b177a1562025c04b02b21fd407c81db1df60a6411892d08f932a34561858515c10a6616e92f90f9228bc14c823f158a3cb44f94ac5958a2b9a517c2dd25f627ce0418a2e83b704dc0254083810615fc872408395c6161c546404b82b21fd407982dd027a0a7c32e86530c3e4a9c02581df015a076c0418dd9072e2f3a3fac0f503210566a97836514fa4be43fa83dd02b20d1c07a8387254e44a41188bea8feb377453e89f301ea1fd25e7c55b176d2ece24284b8911b22349454a2f97ce2b0a4f9cddd14fa54bc1b293010feb3e94953433b8fea2eca07cc0f9070e1d443a7833b05ba459407c83870ea21d3c0ef91fc86770b748b292a723fa04dc10b40f982be54bc1b28ddd14fa4be416e833b260203e481084c1233248624f5c9eb0932126c5e949eb979e12745ec47c9a2ca0eba1dfce2b0f9238ea07cc15f06760e1c16e877322ca03e41f7860d070e1d3410e855d176d03e61c392f905ba0e5c1f7874d0c1a11a410e929f176e0efc07c47c982d6381a19dc3872a5e0d946ee8d3914fa0cec16e829f0ca61d4c953813d008a187c31092f90f92020c23489eb10ca18342ac929893d7057c9538fe701e6076c01483d909e11f2695382dd027a01140af80ad02be1f240aa815900463f4a4f4c9eb145e27cc26289e8a4333e949764a2f898e13245174ddd85ba0d8c1c04dd985ba03e401492a7008a04f25a9c365036103ce16e80f316a51f260af93a50f9134f60b38e068f931f2469e8dd902de377269ec7c91a7946be3a68f28945b134493249eb946a28b426889ea9cef1d3c2604bed97da39dc7194bed8d4e1a947404b5197da511490c856f0b0e2d4253ac4f314ea38c2562cac50ade161c5474ac5950e15c456250df8b8614fa69cc66d06ce4f1a5f6d44524322fb42b98b58977f50fc0d64ae795922a4c2b98ae6977b17bc1ee90df1fe11fd63fa9539177e15d45de4beb81ea06522bcc5212a6e15e23e4cbeb0f9234e40b58d408f93058c3e44beb82da37625f4c6ff16892f9e543857d15912ede5a391ae96a70a7c31080e0968f2d1c2b2857f0af62d4a5a3cb470ade15cc5a54b47968e161c5f44bb397662edc5f3858117d12ede2b7856b17d52ece5db8bb30ad22ed2a9cc5770af62fb2a1fd43f02a954de2be8575123d15e649089c50af226d2a97c2dd07012cb624e849b13112b562b3857f17792b4e5698ad50ada16145d94ad595a62cac2b58b4695a715842bc8577165929f616e8361070129de60f8c7702e6318a53aca7514ee2b4c2688ade94ef13242638ad494eb29dc53a84c514f92b46355817108262b4298ec3c508a503e607c931c83f307e4a9754c183ee02f4a6052a985ce497c04592a8aa6b1dcc0af93bd094d3f763518fdca48301bc92091c8aa67183c71955319dc238ca835c47f20d543d601990f51f6d41960ef9064aa5f07d4014552d8d221bcaa95c5312169075627c91ee839f07dc130400783aa001c0e74f058c3a3c12a94c6330c5a1242a93d41310a154961ce951fa7863894a8ec52f1c7d4f0e294852b1c3927c61da8d26917f547c72d88bf1a12032c77892b3294a39547098e370472397c36c86ab2786368c0d7819913e14f0e6478c9327e922fe11c8e5f2a3e396ca8e8e5508ee0124a928da323ce031c0c281791c6e1b6470986ab29be027445f93c31cc1549672f8057086645d4721551daa3a10e4721551daa3a3bc2a8fc2392a3d548e28295218c160fbaa8fc4331c861b2c6848e5f250a54760638da3262f015c8bac03322e93d361ca91711e991b2e06592848d7b1af42de86cb262d43862cd90e0aa3717bc2f581ff0ab54cbe028914f07591a1e3eb86869d5343ac7548e949ebb122c7ae483da14220f49975519846a0642a8bc1712a2b08d471b5095813211dc1f49094aa27097c0625387a70e4842277c4ef09e61224a65506585b64bb235ac1f720c91ac635886130d694bd616f92f4aa230d5c7854b7f83be4b425bcc4f91c5d2bce5bf8b7909a22bcaa87c303202d2fcea5e8bf329762e82a86c2ad057e10cc09e541180d2011c851809108b24c94a08550b808e01a40494d0b8422082c68554bd8dbe52f2a5cc70b297151a61889468aa130b448db514b8792452a9fbc67927ed4efe02793bea3a700848e940d588ee035243fc3eb10fd455606c9154851b192c146468786b21a1a06fc48d01bd541ea35931ea5b700e496d485d87ce21727edc03f1fb520e61f38838a2b30f748ac55058d220f7a963c50b258d540e02b90baaa03031c8e4948b29b20fca966c209005a468c752877900164b32a7fc6990c6d042603086eb0bde17ac122854b021153f60638ef0a9f7142471854f98b220f9c998539b871e4e6aa7bc3951f814f069e08778a9eb18cc2a054f39d6a3dfc44254f18bd63d4c81954ef88aa494a987cf89261e40fa8fac59123e953b679f80470a42412c2db840928e953ae2fe824f1f45432e12790caa9d318349a554e7a07e412ca72c535216d538e211904aa9c310241d454df9f1a169c12d801f00420f7c061909f1f795376028904aa2c70fac8b154db89664cfaa6cc5e31ddd535e0659290a9ab142c242842b09720ea432a905b250243842e185a8892b14a42c8838d1efa1fe43e984952815424e00b9092a9a711dca68c41323dd3b760b78edd200d3a1630186071d09)) (q (ReplayFast.packedGroup 6 0x4824a8e48a78dfe25b2265c02d1a92028a21cca25056a0acc42682610be6188c15482b716d22c1494c84cb0872229c5048b131981282645385f3109a28945b48b052532132c21c82b5056609845058a090c460aa42a68b0704162d1c30785c51ebe2dc42be8b74968f326c614804526ee3ac43c1906308661ddc65c9007189d282e2f9884d144a2da45829299099610e415a82b304c2032c5b388a716d22c1494c82b5056621341308a09a90632ca453c5f3109a28945b48b052532132c21c82b50566098464383eb168e01040658a0b114e15cc5044a0b8196282a5b3c54d14152d1e2d685f30c6a188c5b993e9168e14fc6548beb0a9a2d9a5a3c591168d2dce4258855102652ac3bf94cd0002028c6124439856a0acc130828104fe093ca41822d196a51f42c78439193e08c46568c9d07924df221ccc2b232632740228beb045e4ddc2908ca70b663e7442a8cbd0efe10e48c78c5089972da45829299144a0ad4159884d04c217cc140827f188630e41c783e30a9a520c11686111882163c1ee8c35229630dca298c9f00aa306c04c8eb51096200c40987cf077a175421f84cb0dbe30fc28884ec960b0ad4159884d04c22c145b9948318812dce58282b50566213413085f305520adc5b9821100ae3774a418cc096e72c145b482b50566213413086230552305c60a824f1627183c7af8b12960b2da451282b50566213413085f3160a2dcc6008c17195e2fec2c885b31817212c42a8eab0efe3b2400080a298030a0413f821100ae45d46ee8cad1856434c7db8cb50efa3e241e2822d002a163c8044b739886300461a8c1b16db3edc7538eb4960b213451282b505660984118884d0be62f9c5b68b050a56327491f8ddc960b21345b685ad0c4618d42a08be7050209fc582824f045a305c2c7917b0f6e32b25b6c5ad0c4618d42a08c43180216448bd87b7186d2da6426862a96cf21342f9828104fe2d9c6158c9d195a302c298877d1f1244242d94b67849e0fac2c885d710b21ddc7be8c0b1842450c6114a2585520ad410c823314492c4e5898b6916da17142b18b6696d315942b785c516e52c4e5b48b750b8a15ec5b84a2585520ad410c81e30be6213410282a9056a087431592991e7e28945898dd927d2452c42a8c390f7e4932512cf3f056a0acc15482b7198232b465a8529079228943b080cb1855377612783eb25592c4e61b8b13195137666208b131965352682393e297d701149bd4a83992a08246064a1184fe09f4541830b14212a0e13f827d15020c245414b1380c20f9412792ac96132c8c5a68b550e9a158c5af4a0184fe09f4589827f04fa0c3418b8b08909b213411c8a01109a18d431182b505520a0413f860d043a3d7c11885411f7a178c5db4bd386f63182453c8a7255a01547cc4a018c6a0ad442694730ab6188c305860d0196327c29f8231046a0aa415a82190c463d7c31882b307061b54500820b17d62f4c64a4c9f819635249394c1991862f6638588bc968f16cc2908f3e909b17cc4268c1d05520ad410c8205050209fc7de822f048a3ba48988c60909b17cc305860d17b231fc140827d168e01140f58521050209fc7de822f048a323c4268c60968f182c3068bd918fe0aa43118f5f0c6a150479f8c9f184230645a385dd0bc6506a64fc5f3183a0a0413f8c97a8e23e8a60cc857192d302e05191a30072325a5f5c20b193d2f66306860b28fe17cc5ec8c2917d63104a428f9097b30aa415a821d17b237645fd8c19278a3e8c4268c0b045e30326ecc28104fe37746ec8c1a9bbb015c140827f042251c4956826d07a646543dd4d6ba6ca09b25eccc3517b232be290852b0a52302c6b58c0e97b3015c140827f042232bc1e98bd8986b14842958529186a35ac61b4caf8a4214ac2948ddd26f6521c6b5802b1896308c6578f97045e32826eec28104fe30846ecd4711f2135ae029937a9403280c500856313fd352631a86231e7e4a0c2a081e3219134fe3b994db24e534e62b789b497d7182c60a4be78422082c6054bd9a8e24ab2426c6a506f621342dc4bd386f628325e7c77d15ce3e24204939d0b710d6e1ad810b0f952b2629b8f4c95272f3c5498ac90b0a2ba25e7cbcf150e16045484bcf8b0e160c5634bbd9a76104c6aa4ae780723dc41d34ae587320e5425e843c8b77123c22045a98b7616a2571c2b907112b8637f8a0695b30d8c1c44ad7a096151256ac3670ded1cde1b3873707111fd61ab8d508f2f1e5c3fa8d5495a71a4c7654acf9a9235ac0b28d3e94fb3d2c6f149eb9d0214ac73247f59e6a34ea3e4d2dd25fd0d5e71d816f1bc50bce3a683ee81e727ac07941dba8b206a486a41598332476a025c337009503e638a89e281e72b94567849715ad012e16e804b05720e02044c35705e5021e264835f25c9012e53e92f905ba09f469c8ddd2a5e0af407c815901e6012c97580870ca646bc14f813722ca08740ed87c915a62b54548408782b2012c97580f301f21fd416e82191df6022404381e503ae28bc561857b11ea00a2561c8ef005128be47380288feb056402592eb01f227cc16e916483b73f940ed42998e8e0e1a025c04b01ea08c4953404b80964be41c387f505321d0c73b47f58e8e4e642604299809603e41c387f525f21434260906505311fd602592f909ee13041c3874707dd0a6656d8ad90b06) (q (ReplayFast.packedGroup 6 0x112c9a6854b0a2e18dc709865504d603240518eed1d4a362c3be8245036e093c3de87631c2209cc2c485a7045a182c78d94ba8aab00dc0fe8239071509ae2e283f283fb148401b81fd1e6e00dc7038761046235120fec26b03fa33c2135c521006e381c1e78211006643d46a295011b1641e490841fda86e078ca218083823221c201bc03704d6020c94c9437168e21c48558118810709ac0fe80371c1e33c41088555207e0eb4701821b002a14ac0418b2a8aab07f46a280371c1e3edc3be87630f623e243018f91205e0d3c12282110aaa384413583b318b2314c62b8c550a4216cc2dc858f0b2653dc4318e031d4a001c96681b9062e0b1c8d584330b12375c2a781250f99218e02985350a7a3e9482586991da9155601b8e0f0c0607f46a285910aaa33c47db91930efa4c3c7014555806e383c2c8826b0c06316462a931f1e7e4a646c585210a96093c1f5935b1d6909ae0fe8d45006e383c62c8c551c12434c678931f1e7e362c290826b29e63842135c1fd1a8a38248698cf129ee09ac705855529d2384a2aac04720960ffc20481fd1a8a315462c8f3f0a4200dc7078b73212e383442a84890efe11048d18e0284d707f46a28e0921a62faa01bcc59006e541c7b4821b04d6182c678821103fa10cc60a92810f2e063c548426b83fa351462c80372a0e33c41088e110bfa27e47048b69078a0f0c7b4821b04d647c42288083108a3bbc15c81b1110d020e21983a9085647ac3cb818f010509ae62c80372a0e07f46a28cf11c2227e47048f69043617f41088b6913f62cbc1f6860f0b8e17145948e1316660ea438a91eb166100de6c5826b1c2200dc7b48e02806f0fac12785fd03fa3514105803725624ab41368cf100161eec79f87ab20f509ae6c5860b0b3609ac6788f3f008e351c299904b2a42380c2aa88631c121154a1b48639d56316462a83e500c202d412294f70bde1a4c85b455583fa35143ba91a284d707f403b932a83fb07f4704804d0f6e4cfc29084090aaa17cc1358cf1079a01744318d8b018e479c1f8815f09ee12cc2e28e0b1c1e4c4c4028ec71c2218347098b73250a3832431c1fd1c1209ac678805d079a306c2aa85f30f6e4cfc32d8c0d1bba384c70893030c16382c70782310d46086c78286d3166509ae60d85550be64cfc20487b70a4207f4704804d18b231548378d8b0b8a383c1188e0304d638443068d3f24e6384c70584f70d4654d2135c24f299a21644318f7d0f561efc11a85b9000e09ac18b8e048aab155460dc20b182f08c4701455590f21552130c1f704320aac13045558f6e07f47048cf1079a01742aa86030bfa383c7088f691d5e166c70180c71da63fcc6c54c0d80ae08442f9860d1bba38422aad045165d0eae0398555078907f68df8cf10f6e54046c5804d2096196c2048423182a0eac70581fd00e6303260ac5f30c0e0fbc2888e12981b015c108852118b231546ee8e111fe2462ca748e13181a410483e8489088221a2606c4931c1a12441f48b730d264ab470782451803182c2f741fd88661edc026904b0cb60e541e283c308aa04641f7802903fa08c44344beba0c633c25f3d0e923f52dd602b92110f023b225b9c477212e1a8c27c919710a12dc62fc92b096d301540378ddd1b152d9e25984ad096e3ffa254c43709512d1e79f851729392c4e2fa9192961708347124b09813650620a7c04f029d2c1e18d80eb14010ca61b0874906520e12582c63b25bd208631f8a2d1042198a512c72314492a8e1728f5e95070d9c8194a2585a63d149234895898a4b6444a844694230db49ba46178c8e0c5c1444613851a3c8c8d9412986a61c4409486e7111e1e4220dc6130c2e106a44ac8271129283632992d28543194c16f82a0823f047c9154a0b821a04aa504c10d07f203a42228f2502550cd619a91789403191414587c70ece2074445841b0c2e1aba4fbc59107d620524fac569117521e606583f2909b52f4a618ba6887321e47db40ab855202ac30786231ebe213431582b5046608642e28bb6815702ac4fb8c29109a32fc21c85f30c6a0ad44fa855f196615344fc8c1501923f3c45c824526ae3e8c64d49f9805a4f824fac439109a27d24fbc439109a27d40558c1d087221346438c6d21a6452c602946b18cd27d6315948a8b17204ca6640ab846a0ad421c8a090552031c11882170c6a188c13e80ab1e023be42a3858b182a326c7198c4f1c7e0824143852f161d162e426843914120ad41548217018e3c0477c858b0be616444fa8c0d1f5a32824fac6350c46151c15a82a9042e2f9c15982a904fe09f45088b0b07061d1c315920916122a8c18d8b0e8b1718d43118547056a0acc15482b704fa51dc6608c9d194e314465682870a622c3a055c4390552031c11882b301564adc505802113ea030c11283df070227dc15a843914120aa410b80c70b16280454189f8940310e40638a0c8b1727dc15a843914120aa410b858b17ce28024fbc6310c4612bc36d458b909a10e45048ca7181a162c71949f5909a10e40638231056a02ac95b8a090552085c9bf86350c4615045f38a2513f22f9c13f827d13fe27dc4fa8caf0612329c2c5cca30b163252512cc15197e32cca2b8c9a941702ac15a8a090552085c0638f9917ce2292504c0c70c6a188ca35806300823e641188547116e28249048c9a9413) (ReplayFast.packedGroup 6 0x7fc1614c558bd607fc2f74c53a292402a28ec51d0ab60e6c0144c51a0ea093c1f59146989f032c9254895821a2252621c4f108a5310633893a0942307dc5084bdf8a624f6c2dc4bdd89061a2c25f4b9397ba2f7c38b8b92987f154494c4c398bc21d5261bceab0b221f3c0068ec8986b082c91942018aba3c5c10080c082c3058401b4421a4464d6421086c09857453c1d44c29884e413c9ae4be58ce219bc1e04be38da21b243084b9997c62f9438b8b98984b0abc15581b4981703ac1454ad181d61264a4c476185ce0ba4238443ba87a040218ed17121c10c6e1ca8d97185230942908761046a0c7469a8c0b1b2a3094614843b1b3e0c6c1ca8d9707b20e6c013801b004a072476b85470ffe196c32e86551f12450c6d08c3507023f7c6158105015235f425f8ad11b3530d61b083631f7930ae612839508760e6c0e485470cba196c6cb803f0a4230a418d801b0042009417182e1020a02346be8cdb050e082491a4c2588760c6c00d8021004a30ac61a8d93186e365461283811fbe090c16c82e1127a246c14382091afa336c07f80a9011930de1ca8d970876367c6148c351b263b5c3ff8f8918560c6c1ec8027003600946198c2f2286368419e8337064a08d47de88ef02b6254c69a8255006e05040b089071afa3ddc50880fe986b08bc00d8027063630d46128380986b0b6417081ea984b0c6c1ed802706c20d8c116431b863610ee18e82391a690c766158c29072a365c6128d93007e43da18dcc351b3e30ac6148c251b260c6c1ca8d970736500c21d8d35063a26cc2a382350cba365418b8940863b10ec69a8c291b3e30d46128d93072a365ca01869d1dae1ffc7c491431b42183411a831c986b180c6cf4c2b872a365c612852f1b251d863b08d34984b30941188d34984b08cc21dc3951b2e0e5c6cc93d91b3d0c6e18d83951b2e367c2948963071608bc18d8d9f072a365c1cd85290c0610ec4b189670c1a48dc32a831c981708c46c9443b872e36641cd843a86370e5c6cc839b18160c6c21dc43b1b41302e6198c2f0b8e1adc4b386071b450c6e11b83951b2e0e5c6cc82391a6a0c6c6c988a7879243e235bc6b70d863f8218dcd95072a365c1ed896b063a18242e589670a42078c0f48911126e161418d91108877155c2a68964863b36546d18c250d4a1a9c6cf8d9b070e0dec18e831b11ca10ec11f81871b260a1c6be443b9b2a368c18d86a51b3e0e546cb8d350072029c3bc87fb087608cc6c9443b872a365c1cb90cd1b310c766ca8da306f60e1c61286a51b3e0e546cb83db004e24dc18e8949062608e469a8039014e1df43de8233045a4b4412289690e26302a18ecd951b460dec1c38937184a1a9c6cd86a51b3e0e546cb83d907360e6417782391a6a00e418e815f02da12fc6be843b25ea3c3c453896898530e546cb839707923662612cda31b2a0e1c1bd896a98471ff476c87ff1f1205c435584a507aa16c2610c4770d46443260dc03322fd0a7e32c829e982f045498e4c1586ca06d2606c34f2355302e1bd826e97d7190c34185150c312f9e23b8b0896d717dc5b4c6a3277a3f725a3c40926152c4e2c88b129657302c75a4aef84122dc256fce95033211f406994890f05218e619935318dd121e24383de84d720ac7e841fd83fa2bbc3888ada83fb1c2c3918ade812f1edca72933e806f00dc70380971e6e0f3c67891bf1a8a00e4a1b84512532152c8b081fd1c1e14a4301826b1b16028c3be8f890f7a1ec43b185b910c6380c1058fa3000e1624139824b27bd218e43181fd1c1e00dc70385290c06025c79b83cf19e246fc6a2803901461df47c485b30b1e4fa470885b91f4a08bc70281e70d4a17bc3068e1290c707f470780371c0e025c79b83cf19e246fc6a28039286e1144051877d1f124fa470887bd00d2180c62c8c55048a48f41368fa3027608147018045012509ae7e78ff904ae06c204bc0371c0e07f47078529012e33c487a8d45046245dc7014097812e362c0fe8e0f006e381c7e7825b1c22417c8a5803d1c124fcc6eb409783fa383c01b8e070a521d846a28097007e305a04bc0371c0e07f470785290ec23514301905f074a38443ff88011f12025c2dc826b1f8633c2135c1fd1c1e032c11a8e050d4a1aac7098e0b0c1a41620fec0371c0e09ac6c5886303fa38245958e110c16166c59882391a892cc601c8be6965709ac6c581fd1c12218c8ae49fb8bfa084495841fd84d6362c60a81fd22c24104678860b04224ac470841fda69a384c60a839710c609ac6c58e0d13f6384412786e1165607f45b785bf0de61a4c1ef41fd9c26383470886e110c607f401b8e0725d22eec29782331c052cae5b592e9178d27ee9a68c15072e218c0fe80371c0e182c2cd85cb176a4a0488e868b0a5e12447018621047a1b5a431c26b1b1607f401b8e07079e3cdc6788397253250dc8df9161182a112c9a6854b1a8a3834709803901461df443087cd1c22182c2cd85cb25021a2c248911c8f9b0fa412786e10bb509ae01b8e0704d60f3c79b925319e201bc7fc80c922c211442aad48f036109ae01b8e0718b2315411c8d45007208cc11b8e031c0a082c2978e1721ea0a1c67893f51bad07f601b8e0703fa380c2aa8d4521f200dc70385551a8a07f41c58e03007e082c973852118b231541e78f3719e24a64a1b9161182a))))) (q (q (q (ReplayFast.packedGroup 6 0x26126a2ccaf1245209e41388a49a7f0e541cb8e710a9a39d2678c64f0a8933062b1897c997f0f6c7898f5f0c9e172a65ec2a90c463d7a65ac97d0b06244a653cca7137d32ce4be857112f132be48887171241329e4de871712c9328e4df8573124532864ad897d0e2e25fa5f5cbeb138e271438b8966993f24ec388894698db31b43878721139931be637870f0e362742637c9c90e0a271a636c96d0e0e25a25f5cbeb12d61c4c4b44beb8e421c6c4e548bf8e4226aa18dc50b1eb508fe11f8d5d072e39345f592430ef21fec18d93eb1cbd0c6e11b831a904f15c445e44f587b213d218dc23f1aba209c1c388bf072a390c18d8d0918030844265431b98020e5472180390be60f6c1cd839701920c6c879824f048a09941338e610abe17b2600c5f307e5209e11f8d5d117e0e5441388bb1c86490c3bc876f180203246364c01872a390c92187751d5600e41ed8027063643cc44282451cc208b42f790411e35209e1ca8e43015622fc00d803924861dd43bc8eab0ede1fec60083a51926209c8378c6da07a3422413c39506362214730860b104e397a600c3c9117f0e5c726455f9ec2244214dc1fb0abd08fe11c8e5f047e2fac1cb8e4d20d2342211fd515180208fc3b980cb17d60e6c1ca8e29117e0a1c14d85450cba22a2600c2311801315e89b895c9803300445fc8bf1bdd30063b98beb072a0e2c714829b81c6082c2978c010536246a60ac9b31236160c4da4c01850e14bc49e4beb872a390a0e6c01b067a02b2008c01103992dd61088b749777195429f4bad80724274051431391ca2524189896a975708341e7938695570abc7b94aa7954e0c2418b8aaa886f05b4a28442788fe0e5421b842718a52e162cd8c00970345cc7864b6f8826540a59ac47709f249ea57dc1611bb637e2557cc551e3e17aa419c833094929868ee83fa94a319ac2344a118736419a505c6f10bdd2806082843b25a1260e99f87b7081214849de84a49303096c2ef48378bf2377412780011dd520a612c85a7045a0bdc121482398ba090a40ec5c70e7e1b6240dc2e714211e4e344864d0e561b52359c4b7214d19d61708f7a81bb476406e8d3b02e23552309c68f0db51116327853e81bb47646a7406580ca0372221c48b2941107e1b283630185107608583510f95106e1fc8a0b103610721aac63b0e2a198a087c10f15461d343a783ee864f1d0c5514207821a46ca087c653170219445d5864d179a19dc33c810f040e2e4420d830706222e141b08384840f194c5c0810f14c20b2c3288bab01d219dc13a864f177619345e68207062e47143e087c70ece3c2440e844508b62ec424b871d1401043e33b8653170219445d5864d179a119c22f8bb1175a0c9c57d92fd10521fcc0878b91058e0d4418b8c1506f9043e3288bab0ca62e041938afb0c9a2f3433b84671762125c22f8bad0c72043c41180eb25862b32193c6770cf20c9c7ab8b90864f19445d58327022219345e686531702193c5dd82c7062e185c82481cb01c62cd492f8a2a864f044422f8bad07f219345e684671762125c33c864f1776194c5c086390c4619ac3e087c70ece1f5c40e888b245210645668355064e2dbc62b8a111782159c59a43558cee194c5c0864d179a0d941b48b91170a3054a3443278cee193c5dd8653170219345e6832717220c5c60a85290d610c9e5288307064e0d5220dc653170209d43278bbb179a191453080e905960a2c3e087c70ece3c243b2881d1116110c222845b1762125c20f841b0a521aca222ca610c8a10244c08983175a11ac33483f9021a19d42228aaf09ee2fac1f08477106e135a221c653236a2e02103cf2917020b2c13a810f032e0d443098bab0ca2118422b867d17622eb42798b350cd2131c2218bcd062e1c74a848f150fde081c3d444438f26110c71880e506922b323c9c307062a0c245668b85096e512a309cf2917020b2c325861323661e4c3e18f65238a0c245e68b850c9a3d547c28b350b92072c5dd410f8216043c530845f175931661728388982b0bac2338f1317621c745e64ad58a561ab2541c4b50e8a3d1a19ac4b70a91052e0a583690669237e1a2906486ab0d545c248278c1a1bbe2948e42878f446c1e344478ca22a8a153c669054e209c2234177aa0a3e020bac17502c205da2efd127018911b6636823508d913ae0a0803688db0d9c39d838905c211b475d84eb15062b549ca86910bca3e1c7ea80210036024c06644eb86ce1cec62c8c6d067a0cfc75d846d07120b8417284eb09ca0fb423844eb89d60f6c93e44eb87be008400d84eb0126187406694cb1fa913ae1f68c6e88db31b419e83250e760d9c1c482af08da177c2758bbf182a009427483de89d711b42f283670e760e2417082af1d7631b419f833d064a316437786f709d2138c7f788df09d523c66f181611aa1237e2f08f87097a009400d80ff193a23c42b888de993b031c3cb44eb86ce1cec62c8c6d064a0cf475d8389055e11b437786f709d613a426182e5060e3e1c4a188d911ea267c07284428ddf179434986ef193d11b61b3873b07120b9475d8c6d067e0cf462c93950dea36a464e84e909d61874012801b01fe2b942364c9f8362056c0118fbc993b1a4ca824c9b80ee086a64ac87724c531be1ef8025003603fc572847298db1cec1c34c5985b20cdc1c14c578cde) (ReplayFast.packedGroup 6 0x258c4f5896b0d0e0d247094dfb8e1225b24f5c9eb039a08fc6fd89690dfe1c544b689611ea21a1c1ed80271c260cc41f6822d1e8a073e1b785e5039d384e47b8687039a081c74888ac9bf7073410383951c7e08fc35288f711ce1a1c70989111bf60cc4748924a9c27384c1ca8e6325a2072c49b4e13872a3dc470e49eba502239a47bc687004e23dc00d8e132706073447383d906860d244f589691e5f19f43288f2e9c27073447b89631c2625a44f581df1ea315f448849eb92c60e6c013801b072e07ac7b089ea9c273d4447b88e707b2009c00d8e130972194497a867d03d5384e1ca823f039a3d444b582071c7e1a94473868700360094259895d1e52119c49b88cb020a384a7a8c8f711ce1a1c0e68207047e12d44b08f5112ce1c3438f896d0f2625a27a8c1cd12c6009c00d8f5112d23d54a0a4f51839a08fc384896d0abe27ae2b1896491ef239c103839b072a2eec103839507b20e6c77f8f2e91cf1a1c47b81cd13d6239c4b549eb839a081c11f83951ea20e2c4b191c113d53dc60e58343126d3d467a8823f0d3a07345f589690dfe25b42af89650ade256a7a8c395040e0e6c222823f040e0e545f681cd004e006c4b19383040a106c2b2895a91ef23dc7a6c23f040e0e548e14dfb87b60ba410c8615285123de47b8dfb1ce93d2e4db8563194d3d1601080bf018217946d44e75847e39d44d681cd17d63cde1f688c09e6b0d0c792c3951c1d37ee34388f71e4a37ec1a192d09bf73c9479a82070a8e37ea79ac945040e151c4db892303960e5470e454787360e542a34f25840e0e6c1ca8445004e006c79481eb1bf70e6c1cb8f611585151e3278546958734e44df48f78d0e239e10383490db11a1e0e68207047e23946fd88e711ea1a1c38e871111ee23e4479c64d0d121b4a343c68711c2239c47a88ed08ce009400d84610202283411782a08d0f23b447388f51bf607344728207072a006c1cc8025050a0b1c47988c501fe2b0c47b86d90c9a0c1c21e86d3239623a434788f90c963d9447186870f812b0e14288e711ea37ec0e688e5040e08fc1cd839507321a743828bed11f20d2c71f8f0f0d4619446fc80e911d123ce473846711e9239e6fd81cd11ca08fc013801b0042009438b870b0e4223dc47c88f30d123d64561857b11cd37ee0e688e5047e0f641cd8395073200946fd8f2511ea1c8c385872111da23e4479866d1d3a1a2405581570d823f840f3865911c623841848e2a9e4b07344728dfb040e08fc1cd83990cd6142c47687250e2223cc47c8f2381561b043c94dfb847e0f6425e88f7097e1c5c23088f49be327144e486ff138d312e1ec865115c92bee62586c0866f0f6c1b19426839b0e1c19e8df11bf62bec1c3823f039a0f640128337064a0cfc0ad83950036009445e88c111421bfc47888c301fe0b8c7bd4f1589c63c6a77dc01b004a03fc23181069bf70b947898387067a0e54551865107b212fc57d81cd004a0c940ad801b1e52041c56788a08abf0e6c1cb855e904f209c45c4df195f6081c1ca8e8511752bee1c3833d15f53056491897f0afe26da2bcc57918292bee103823f072a0cfc7428df111e60fb457d4df1840e0e54742802507b20c940ad833f066e006c77d83ed138e250478a80ff11ae23c4072823b1be237ec1c5852b13653c5611f84671d7627141b386ff13913bee01283d9064a056c19f8337047e006c77d80ff020e119475d83671dd53bee1ca823511e12bee47988ed11ee11b438188f8959f2bec5674eeb9dd63bec4d786ff13593bee384871513a13bae4e589cd0e0626aa76bc65708793a6e1cd83970bc63a6a70ac1411c293b564b5823f072e2fac4b38f2b0e3225944b083b508b6257a763ce7713a21c444d64e778e3a1c144d74e758e3a1c8c4e54ddb9bb6272c39189ac9ce31c94388891f237a2492709c0e91be538464e687051395383e1bd8e2a87070cfc1c14cbf9c1a32fc4914e0d923e0b844b34e098e2a25826edc7170e3a26aa65fc7131241081e65f85c7040d1d964bc8f611225157e2f0855688370e6c1cb855f12c9081e1038cbf1bb60e6c1cb876508363822705c57f0b0e26d2704c9bd0b0e25e23b2c207197e376c11f8765137a329c4df891d0dfe0b847bd89c28ecb0e6c1cb87650aad37de1cd839713623d8448d476587360e5c7b085e11242248c37f8924840f32fc1cd8397040e106e3058556840f32fc2e38f291bb624fc11f8395003600941cb89bf0c8e081c4e18703134e119c230845b11aa04144c6897913360b2c0748df7079a106a103cddb137e32fc103896508da22e2103cf29127e191c11f82c70e3a0c5c4d3846708c223544c68f650f8e1d94103845b133532fe11f86071bb60e6c1cb89bb1ec2156c15682b9197e15e4704838912cd376e11f86071bb6382c70689c50ade25ea706ccbf1c1a0b944b3856d1221382e6ed823f1c1638347078e110ada1c6c48d85c91245384648f857312f5383e2b08567123d382e6ed8e090ac615844e24e09847e38247054e0d85d232fa705c607138938261ba823f0ce61c845f585c91365381e33686891fc138164b4856312c5185e16386169c074e8c7a892aa9a7326dc2b2897e9983330469c8976998315946604ddb8c160e541cb8e390a9a39026ecc96f0aca262a6ebc5710ae625f26c5d2f1051135264be897f0dfe)) (q (ReplayFast.packedGroup 6 0xe5446d894501ca378a14ecf29028105d60ba89c70e4a26b20bac71b0e3a26a20a0c1cd047e05d414e814109662faa0a0c175039e0cbc14e89570616239c012815f07b2056c11f83950d0e1e9474e890b0282316c70387dd0cb222fa14ec17511ce0c4c14e88fb04fa1964703431382ea39d411f417591ce00940e7815f07b20cbc0ad81cd040e08fc1cd839512d223dc5f5896b062638fc2af869f0d461c54653896102ea23f41b884e30dee187429f8e0491ef07344b488e7040e08fc6558e070caa258c2be856308350a760e7815f0036009414e8f2e91cf00940e7815f07b20cbc0ad81cd047e0e54636881f11ce25a44b3896d0dfe25ac47b8afb189a37ec5674c4d839a239c57d893712d208fc4b686ff12d6207c0e7815f0036009425881071cc52bee11f81cd103e31b4473896711ee25a44b686ff12d60a7479a48f7839e057c00d8e7691cf08fc0e6881f1c22239c28588f71bf623ea47bc8f7047d239e11f8e11039a207c63681cf065e255c4e2830b01561e943ee8345117f057c1ca8399117e195c77d843c8fbb073c0af839b072a006c1cc8025195e12c43608943020e26440758c4c8f4b073c0af8207072a006c01286d9195e12c44a18107132203ac6f9432f839e057c0e68207047e0e5400d80250f4a207c3ee8e110d1e0cbc922810711f626444a180eb062a239c57d8df28fbb08fc0e687a5103e073c0af8207003600944b4896d0dfe25ac347832f248a24dc0838e630fb9207e40f903a8f4b073411f839b07323c3c3d28f4b1bb625a4704896a9e97073c0af820707b2195c25d87dd86661b623d2c1cf02be3c540f38333039e057c78a81e7039a081c11f839517d6157c653822f071633020bac949028202243ee87a502e93d1611a81e69e2b0f64012815b1e2a055a708ce110e2e1c2c4e84f35804a073c0af83d9040e0cbc0ad839511e10a76103832f039e073411f829d068a1b6214ec27d0cb2381c012815f07b2056c00d88f712da1c244b084b102020d1416e829d04620e5479a8d3d1aa13cd61ca8e2a9e5f041c2178dfa9e4b19b434480ab1fc137ee0e7815f003600940838657039a081c11f86d31df61a2440f8dfb12c1398e11f8207039a073c65583951cc625b43848961096225740758de29cef0fb40564cab872a02ac655860512cd398e344866d02be0f641cd8395073200943608fe10cae257425d80eb1d3a37cc0ab830f03ce252247dc23f07360e541cc87230e161c8447d8657087a12c440f89a90cda1a240558a5e91f723ec10386d9039e0e5448482070db2073c0af83d9004a473a70ac395121308d456748fb839e057c1ec8395097624246f1815f07b20e540128e131d3a055c0f388fb1c2a24d4075894c9c2b0c2c70a48fb91f603ac480490987b2057c25d839b072a0e6401286cf15f6384c3368e9d1e1e1b040ab80ab18b624240a089549c272654075894695f70e6c1ca8399189a2bea657c23f039a23dc4b44a7d8d8237ca197c6590d1e0cbc36a48f7872a0d1470748bf9322057c00d80251286041c07588be91cf264410386d9039e057c00d80250da619644a1810701d60ccc45fc3951bf2057c1ec802502b629f2343c15f07b20e5400d8025103e26ac33686891e4602ac7f086570cb212ec083899112861264292c0eb1bf1073e29281cf11ee0734103823f07360e54343853f0caa2fac45f8e110abe329c6eb81e31a8922fe1038395047e14940e68687073614fc32a8beb11ee376c38b8f368d0f22fc29281cf11ee239c34381cd047e0e6c013801b072e07ac7b08caf0e2e3d2c391839b072e3d8425a8e631d2132be1cd8397039e006c45f802703d63d842928cc11379327e1cd8395265111161cd83950889245e64f87250e1e26ba292c52511ee3c9411f45258a4a1a1c0e7820707360e54013801b088a4e0a292c9170a49073e0e788bf91ee1a1c79a823e8967376c20cc3ed1179073e47b88e70d0e073411f839b0732384c2908419117e2fac6ed84b30cc239dc4e589431c223c3c1f68f45072a073c65781cb1c39073e1ed8027039d39de20c88bf047e23dc73ac7171ce9073e0e7822c917f106447b88e70d0e08fc25a8e771e4622fc4d44f238e4a1c8c4e24e77847e23dc20c868711ce12d440f866d07360e541cc80ab0d82383a731c563134d207e40f89af0e1626aa40fc7230e22273220cc8f711ce1a1c103823f083212d4326881f122e1e4c33e89190e22249264fc9c90e2226a248bc66b11ce0e6c1cc886f997a1b0240fc4190c9a1a1c47384b51c2623dc103823f0f8e18c41a486d48f8f1934335839b072a0e643608fe10f261a3c64f81cb1cc60c244a8871112b11066709852108323054292cf2311cd106670988f711ce1a1c11f84190a4a1f1c73b85670afe157c4bc47c78f8e20661f688ae8f8f15fc70945258c861c7438d8493128226a422d81cb0966267430b898f07f221bc3e344199c26190c47b823f0e3a239c2498687040e0e5471f869f1e46243c48c82750966116c48a89170cd20fe420c8819103e1da43b385250c2d3c8e1ec8f2e9c2723dc4738687040e08fc709839b072a12d42a393cd1d23269439189b48a8f0e6c1cc866b0a8e2694392871113663c8c4dc4e1391ee08fc70989b70e361c744d989a507da22da709c20713d70e541c548f7840e0e5447b838b039a) (ReplayFast.packedGroup 6 0x4b14795845b08ce24944e189a311ba0b2422343f9859e0a34551861d0a0a3bf2191c8b7115e0e7c45841cf839e2622146c2cf05ca08fc04483230e6e0a32191c2cf01122a8c24e82e501ce19447bd8546859f02240ba823f12da0b3c19189610e32259c24e855f12c625942b2817512b50c8e1678175064624dc4ad817507f2116c4af846112ba039c1cf8963258a3b5448884670592232c03c8a0887f311844ae84b301cd0b3e0ba8969047e02244b68beb059e32821c2c199006d0d8e1cb8e4486473ca40ba823f17d602244b683230cba157c7028ca6864719b413e8fe117d625a42af8ca71c0a0e5497381e50ae23512167c55f059d0c462bf891085b30e541cc865108790a364e48719135d081e2e281e3071502260ba823f0dbe081c775828d1be20fe437f896905b202241928386811308fc37f89430d0219941ed83d9004e00944ab8359070e0cf447a815b011224841708ad90459022655583110592022449981ef06460e241b284eb12150c8e13a82ab05c6236407292ef0f820d6c19187ca81130b24188827506c63a6c56c89bd05c607c446c80e525de1f043eb87cb01120c8e086890b09c2267a16cc20702ea08fc1fc86ff12d20f6c01382d915b208b416c836106460e121fcc207047e1b7c1468df11e6e3baa146c7070e02272a103c6df047e144c103828d08c20fe419c8525128a039c1cb845b08ce26844bf88db073e0b2c4db92c51e56248c22389be8673118413e83388a4b08fc3808207051a11841fc80e7072e250422d8467133a25ec46b81cd05964b14795891f1376111e03c83b514110fe64c98701131d0a3614687010e0626a2146c9c70e1a26b2103c49d040e127405585130dbe08fc381828d134a118419c8467093a24f4230801b004a0414230898b11a603a4165897701ce116c4cc83f91bee0ed41e78a0887f30e5400d8021072e08140498f18851b08fc3818513051a0fe4292844713111496230839b072e15fc48a8f610aca26321fcc97508c225ba146c681047e1c0c33280e7073e0a344ba43398cd60f6c1ec801b004a119c3298fe10d360d84191833902022832146c0e7073e190c2338f2908b6233449c897107f209d4297852324420a32289c6df02ea039c11f896b0a4a1c04230896712ba12ce24e8963073e256a0bac0e7047e0dd40ba86df0e0a14947088c6f08c212744bf82a793260e7c4db417582ea0a9c4e5823f06ea328425985871a8912ce4e5823f19420e6c1cb8f61059f15bc65342a782ea0e5c15392c51e56127449189bf0ada271a153c175040f25fc4db80e7073e264c328867d182905d611f871d040e12cc1538ec702ea532c30e867d0d0d0a9e259820701ce118440c88bf1d36151c22d836f0bca532c6d486f90c3a19fc34a84c308ce19f4289831306a20b3c48a898d119e261c153894c859f0e7c48d89b111a626644a982a7859e07c408683b504ee0a9a289c91312de25dc4668971129625e416781f10c8a043433483f904ee0d3428948bf903208fc38d80e7039a25ea40cc23f0e360e6c1cc8397258a193c7958467093a31bc4c7891f11ae26ec22d8f0f0c8a0b3c33381f1133a25540868277069a0c343e587c11eca3ca44a047658eca0e7c3e3c91b0f4b15cc4d847659bb226322a3c98513720e7c4ca44b3840e08fc38e84b31d8e05d42a386878d0e12744d246879232157c2b389a68a8f08fc38e80e7258a19f44d2865113120e7c4ba44b38966081c11f871b126211844c7854713664b14131891e8a8f08fc38d80e7073e25ea259c2071032118407383ed11620e7c45b849d8b8a111220cc92f073e24aa189c907073e240214ec39b072e1d92103c23f0e2e08fc6ed837508322faa0e7c39f134907364d9839f131d05061ca83990cbe10f2073c23f072a081c0e681cf02be0504189829d093a039c25985251c7e151c4e886a31bf211847094547828208fc0738547072a073c0af849d09660a740e68705128a0c5434388db01ca37cc1a582fb1c291a1e0a0823f0626039c0e684670a49151e0e7815f0282039c24e84b3053a0734103823f072a25ac49b8e3f0d4637e407280eb119611944ae45259d8e25b44b5870312c1039e14e8313028219ac0e7815f039a081c11f83db07b2009c00d864d0a4a039c25d868708ca115c3d28fe10d1e1f74836844503d608b443785470f8e39c2437c96d129224dc465895f061e039455447dd922e25b438689668f4b02ac48b8caa81cf14940a0866b07360e64437852509620504233849d053a073c0af81cd047e0e546f18e0f01cd1a1e292849d053a0c4c0a0866b039e057c0e6823f07b20e6c1ca83990976258449d8465122e0c5446880ab01ca29f2292c1410c9a12740e7815f040e0f6c1ca86d90da63fa4484449d853a05040e7815f0036009424e431382823ca40a081cf02be006c0128313093b041c23280fe862707343438313126e25ac0a081cf02be081c11f839b072a0e642598bed06963c3c328895d093a1492343c141097f1934197ccbd1c0d0c4e0a081cf02be081c1ec83950626119425f832f039e057c00d829d004a05041898465020e0f6425f8395128a264c18a80eb1be637e424c89ad1e2a3852189c313039e057c0a084b31e990cbe1978e3e89670f6425e8461097d0cbe11f86a3072a38ea189c1cf02be0a7400d802501fe))) (q (q (ReplayFast.packedGroup 6 0xa6c35c86c50d920cd219bc29b11820f6445084bb0cae126411f86c90d720a7c4548315066b2574498429f91820a6c35c86c50d920e6c1cc827d0c6e0ac414f8335085e48ba19ac3d9068e352a14dc8c100360a6c056834907b2009c1cc8021004a0e5c96583f50b8e207416688bd0dfa1cb42b188a9066e498c347814b10e60cd445184f11e1222c497e88651165158e14d83f51182006c05682cd0e5a230c14c88ad0692207445e86fd0b8e009c0128021259619641a385790db6227c458867f0ac64bda31cc9630e2226e219bc0270036008401292cb117a230c455833711522234931457981fa15e22b1c35310e6223c19b86e6859b0d247a3429b859a0a6c24cc95511690e063ee891712c10a6e11f829b11820fd439f88bc85370b3414d829911820f6c0138673093208fc4ae8e070eb20d240c98195070204fc0718961135e171c1a986130db6090c4a8867f039208b417a8e9b0fb6269c3e286410ac624ec64f89a487030a6c0ca8193027e0b3424c823f12ba0a6433988c11c0e1d641c083d90b8e184c36d93550cfe18e43ec88ab069a0bd231cc2d3112221d4923863912b20d4c37384c3098a243c4a746398fda22441a6837d061218e419b928a8c73251c07e899487032304703829907b225b431c8193027e171c30986db26aa252433f835905ea1f64448928b0986243c1c046398692230224cc6730532230440f898b1c0e1c7c3918986859b230432682cd117a22d411f82990e4622b2166c29b059a230432c88a8859b230436381950c9a22f407188c10d861b1c37e8639059a0724121429b91820e5400d80250536126437e87490c72195c36386550c9a196487f86c301ba231447488ef11ea23840748de31bd614c416647498932257446083d91c0e22d445088c30e920cdc7d98c7a8e930e6c1cc86bb0e9218da24cc8b5047e0a6c460801b004a263c391899302020e0c3888299122a2574460896b1c0e267447c89951c2612624cec3db07360e6413e8a0d1c0e18dc7f4879711f1264e11f88c10cae25524c7c2991159126624c8de693170a644b088c1103e26ac7038721015626a24c3c0ab12cd25ae14c88c11e463c9440f49158cd619b440f429b853624544aec0ab07e92456013802500360084965891512aa08fc46083d907360e6435d8e071f66230c19b8c7a92ab0a6445688c10e4a1c4445d89419e4a230a48ac299115a2304363864d047e1c8c45e429b853223041ec802700360084012829b027e4d3c86e88ad11424b2c48a88a9058e0c5449886390cae2b444584931804e009400d8021259623041ec839b0732381c31b88c31f660cdc7184915804e009400d8021259623041ec839b07324be432c88b11c0e18dc24c88c31f660cdc65b438192be13144b6429ba042228214cc8c1053622c432b82991142006c056833f07360e641c38749070218dc154894087030ac415e83808e930f64012868f0d72056c81043418c9a381a14cc29911820d041c38749116922961a08386904f03dc413429991820d0414c84f707e9209e32b85788b87195c7034579872a0e6425b843c8a3b0e6c1cb851d0aad0e0e32688bc8537230445285c30c8a0a6c1028409070622ec19185e1104d0e0e46088a506ce170c344866d053608141cd83990be60e0c31b86550c9a15e21c1c8c105520e0a452c5c3047e2304461891511761c1c452491591820e6c1ca8915125f195486f49158812170c164432381ce127419148a5864e22f22e1c29b11821d1c3a188bb0b0622f219bc931125d0a6e20488c1114a0cdc322829b118622e42e188bb12aa1d0c48a4955918208fc3838f551179170e46087470b860b2219bc8a511820e6c1cb83371ec21d1c19f8e02866f229428e833705c2230439883828b87170c308494586ca04445df494185660e0249bc4c3098a243c4cd49318986131448788b29247041c3cb48db91b6248a497c4c9114514761ed801b004200941cb8c550a3a17aa495c39b073209f4a2f49158ad222f214dc39b072e0a6a460c8c125460a32166c2cd1e7a498a487c399072e047422942d785ae198a484c2d705a225a2483c6470c76250a480c1f7018123f66608df712f215ec4de48fb8ba6473247bc96912ae0bc6342834d061a0bc2283c17507320e5c08e84530a0e4dca0bac175051a25aa044c28d0112274245fc1e3117d239e26389a291bb0c5c186893491b7243c18b891091af35543558d4e917f0e6c1ca8cf090b700ec42d47dd89ee1f7245bc64b1815121e1cc8486915f19b456945138e1e144a436c47f26e1021e381808690330d24541473785ca1cda343c4ff10d919d60249362864f1934193464586ce4ea2146c69d051916169ff92b482130f940844571807e385a292c03527cd144e2f994be88f70f9c23d44b3871e45f21fcc39b072e3d82167c15b0f2d0a3614682cf011205d411f83f909660d9c289897d138a0e241708585197d144e1fc823f0e2625ec11f8713059e022414684b306ce05d41c485871c1912ce4e6871313910fe614682cf011208fc1cd839707f219d47b089cd1a9215bc4e143f9851a0fe42af84b31242244c270c56f123912ce2af8cb30abe111e2c3857313790fe61468089047e27346a4858712490ce64dc857f12490b2619180e6851b0a3423082cf0112039c1cb83f90672043c2a38995128e) (ReplayFast.packedGroup 6 0x4bfc2d682f10646250c1a1c56f127d0c8e1ec84b90c2e1f0c43a804b072e0f2473c92630662255a189c497064626aa178c1c913d5050602589910abe15bc4c640fb853a012c055835f06520d0c07d8141039e12fc4c882d30c76198c439887d0fae1fcc17883630d2a0c4a25fc04b0d8a18fc169866310e621d443e87d7106a1fcc1788ea106c619fc189c32d236246dc1894363929a0e7c4a941418cda0e6c1cc865f01fa3c3c31b81410cfe124c1b182d316090d8e07e8141092626d432186af097e220a07dc343053a012c055835f065208fc39683d9097a0d8c4d588f50592255c36289b509360d344c8864325fe03ec44588d90fe60fe6484837c86c7012c1528343853a012c055835f065208fc396866d07b2157c495867f0dd21a541a184bd07f20d8a07dc0fb02810fe627883f912a113c631d82d3053e21d441a86af0936238c1fcc34d23550d8e4d588f512ae126c1a684f1137a0e640108c17133e0ed41b14343809602ac1af83290cda24ac34a865d053a0fe427d80f5068644e227dc957069a13c646c890906fa1fac25fc7d711ed0fe6336892b0cfe012c055832905a618ec3318875106a1ab42d68c9e853b012c055835f065208fc396829d13950d7e02589690abe15bc4b243558c6e0d1e32d82a48683012c152c58705490ca66ed8e070b861954748839f13121c8c4c843238ade269a16bc6551c0d0b26336839b07321a54787892b0cbe0a6a152c55f11f90a7e11f872d06aa0a762b7855f137d052e05582a480970a74055804b053e021c0a582a58e660d040ba414b853e012c14e808712b625d44be872305a608fc396897f02960a941aa887d0fe60b2447f91b7060e0c5c97c893885930a7c4ba804b12b60a74043897d0e4608fc396897f02960a94169835510e61f5c43d883f004e006c0108025059228bc16ac49b09f90b26088829901ee497c48982631252088c178894a854b25f44bf895b05a625d4391896f092e491c43d883f12ea0e641cb84fb098649520a5c47312b625d44be8723047e1cb44bf839b0732052c18b830d1272252c32f8f0e829725d44be895b0e4608fc396897f0c76233416b887d0fe60b4c14c839b073246b4606837d11fe24a41a68f8f12965304787865b0591021e055895b12ea0e6c1ca89850e220d4c11f808712fa1d54169814b054a2334239865706fa1fbc62088770d6e0b5c31e853f12ed0a964ba89850e2208fc1ec839b07320a944b7845909da25c42628e3118f61aea152c2d30e22491c43e87f32371052e4ba8985010e25f4169871101560f641cc8397054a0b544b7924710e63c24191834712720c244a5814b09e223fc4328a2d12e10c8e18383d9004e006c0108025145e12ec18a830b1272252c32c85c70c250b56183802700360084012882725f228bc18a8938854b0e6c013801b0732008401284730cae310431b868f12960c2418589390af228ba043c711047e1cfc4bf8087060e0c5c186893912962dfc4898263044624a2043c711047e1cfc4bf8087112e1fcc44888350d023a844b791bb05a211944664087a5b2021c26184c511fe243c4b8404b853e012c15283670e623aec1f780ab1c0e195c3268472854b012c14f8975130a0a943a3823f0e120c9c4be42a58096261414f897512f61c3411f8743196a25ec386823f0e8615a2025c97f051a012c39d829d853e0fba025c97f051a0a7c0258913054a25e46eb829d12f10a96152897f051a0c8c4c2897512e213144bf8681051a1bf44be875305aa3a6c1aa892910e60d74a0f42a592fe2614340828d0dfa25d41528979064625f43a982d51d360d54494887306ba223c37380870986243c47f43238e9a1472152c97f051a375c14ec74d0ada25ea025c97f130a1a0414686fd053e25d410282e1065225ec055874d053a25f431d82a5009621cc44788fb010e24a435a88fe8097498c16b8939119a045402542a592fa18ec14686fd12e21314191889310ee20941aa926305ae0a946608939119a47fc96b80fb12dd0c8e340828d0dfa0a6447d83230dc624a447f85cd29810ca64bf828d053e17cc3a983f906bd0a7e14f897b065212fc2b4c97d07360e5c2b48f6112f115863a08f12897f0a7c19483f912f60d7e4bc88bf0ac225da194c29f12f6244c1af897d065225fc14687350a3a15b44bc432986be25f414f897b07b6009c3a0823f097e2614387895b05ca2b64194822c86bf244c14f858312f50c8e1af84d125c90b264be89130afa25da14fc3ed05310a6e362899085330a6414f829b06460b2445882990156230432b8e07131e0a7c60c823e8647118419142c9931e0a6414f823f0592127432042c988120a7c16446c592fa0e7c4da464197b20a64460865512810e0e466839f11a50cde1a28f4685330a7c11f829b0532230400d8025070622b445d88a9066e1c8445e84610c9a119c4588e07113e04140748c468ac7078ca3c449986923bea1c1c8c104fa19647038337853e08fc14c88ad11761c3c461429f866e0a7c14d88c10e8a27d219bc29b11821d0445e433584fa196431b429f8536230439787450a3a22e214dc299115a009c00d8021004a4b2c14d88c112aa1c8c1c1429b8536230419b84b711620e6c1cc823f0d8a1ae414f88a9058e0cd418488ab04fe052c78786371146230c338866b1166208445e43359182)) (q (ReplayFast.packedGroup 6 0x22544cd415b80960f240458025011205d407b874b025634e42b289a512c622544cc4141937215944e1408b804a02240ba80f702560e6c1cb860d0096155c045846511a6159446a408b83d2056c1cd8397004a02240ba860d0aae0a6402580f70e96052c09583d90a8e05040458f8308be07dc27684190792349c69185d305ae072a0f4c3cf0095056e1cd8397004a02240ba860d0aae012c07b815b08ca231c2b988d482b70e6c1cb8025011205d4306855700961d94095c025011205d41cd839501ee19dc9a6853e8113022439b80f681130094044812b0e9e03da095c02501120bcc07b4115855e4002012c02501ed03ee1cd839517750096193828b07b6006c010839702b608fc012838108ce118422d804b022a3cac96285eb012603ec09589111196259c4af896500f2173c4f8412b8e1e26ec2b9891e81f724942b989c2804b056c11f8025059219ac14c839b073202ac1f6906d093a1b0402580fb08ca115c16c80e3067219940f4895112c2265c468891904ee0d6403c82d1021a04ac3c887cb03de07c44968e9b134d07a631c8711062103ee07d804a804b00940adc7410e7e0fba012c2d50db208fc3c982c905320f64285838120da127418582030626031c0f484bb08ca115c1ec802502b613b40d781cb1c620a7c43788e483d312dc0f4431380363ae2101c2d50db20f6450682031e610c2e16a8793047e012c1c0849d20da24642bf89a485af24dc4d342d585320b4c1f680f70c9a1d0411f846105aa381c16b82e50b92045216bc2d30ac203da16ac2d301ee1d0432686310a1608dc36b42d38b8e0fba164c27f0d1e19ac3268fe0854b0cfc1c3429f853e23841858934853f0c5418488e285171934395832e81f7073c07d8c56840708fc07b8349070e0a2c10185c9093a1b643c984b507010a2e1a4823f08c21acc25b8689103a0e02101c349070e03dc326823f0096315c5e98e0703d2206408a41e9811208fc0258547039e1c444528c56839b191c30b921d0d5904560258c57039a1c3c2a340fb8e22151a07bc39b072a07a4145892f051602ac14f81e901ee0a641ec839b072a009c00d8399004200941cb82a507da53a49a687550a7e3bfc2ab8c9f0c3611cc23482e3022a310c1b2937f1fbe0b0c0838325040602f41cc8025072e1d444a280fb09ea4952152c39503d2081c145c0f70096147414589c50ad626f214fc0f703d2022432a839b072a172429f429d85520acc1c4429b849e0a3601c90f283d3012c1cd83971c16330447e8df71ec215ec49041cb839626bc473890c8397072c48284c51205072e26484d1132d05061c188ce81ef05040f480f7009614440e541e98cda0e541cc8689053e050439781e90cae12c436b8499087907a60a0872f047e0a340f480f700960734390829a851b0a3414e429f87360e6419a429d83d20a6c4b485c306ce1cc4154838883d303dc025828b03d20b5c15982a901ee271414e829f071225a214fc65507360e54134856312410a7639783ee851b03dc025828b87360e5c2c3856f0b020a2c48f41e981ee012c0a081e90a2205d2145cf61137507a639e81cb851a271c2c089ca828303dc1f740fb87b20c4a07bc29908da02ac02580f70e7205d42e182d7054a0a6a07bc35f053a03dc18b830d01f6250c164895681f7012c14e835f01ee0c5c0558329047e1cb41cd839701f62374111892704c6236c7b0834281f7012c152866d072a24ac0f492e681ef0a7402580ab06be0ca411f872d0be603ec48380f703960b4c14f88ed1276050459682d528f60f643e188350c2e0a2c356853101c62694189c65b15c90b5659680ab0cda0e6c1cc867f06a905061699263160e21d43e1883502810a7e1af804b053a03ec07b81cb05a602ac194829f10f620fc18982d511c10c4e02580ab06be0ca414e80fb01ee072c169829f10ea1f0c1ec823f0e5a241c30b828b01c60c4c24d849711d20d1c572431383920a7c43a8835120e08fc39680ab0be619b41cd839507321abc358867f0d0616b431b82f108120e2c33041cb87b202ac194823f0e5a12f448385f3072e26ac47a894309360b1c0e591b706fa242c1a785071266267c74d89bd076a4e9c73c41cb858e1fbc3f687c5106a22dc0a0c6170d5e1ac434182f081ef0a7407d8907009602ac1af83290cda0a641cd839902820c4c4a182c70646255c787865b136a0d0407b81cb06fa1fbc3e286170a621ac419884931d250d061af834f044624ca191c299069a1a1419189b501ee072c35692ff0a62124c30b80a90f821f5ca338f7883970a64444888b0f8a1fcc30b83f90392072c46c92a9124103de16380e301ee412446c87c30fda0fe2191c34d01560e6c1ca83990cb618dc97381c90c2e1f0c3b387ed11160fe497f88d9092603dc21e4313853a03ec483804b01560d7c19482d30cc6050414e80fb120e012c055835f065219b41cd8395073221d443e87c3106a1fcc1a0865b1e1e18dc33f92e70d5e07242498617087a24d407b834d07f22322178d16d1de64d7a0a0c29d01f6241c02580ab06be0ca411f872d07360e640a0839f05e219840e786c516f63c3c24b829f0f920d8a178c35f053a03ec02580ab06520bc444487c510ee0c4c30b81c90b8a27aa189c93b12860b4c14f42f1809602ac1af8329053a03ec0a0855f062608fc39689070d62) (q (ReplayFast.packedGroup 6 0x390a33fc371235119d65a18705168919a688393448cc74f0492145558aaa02fa2e1c5c307f5197e0048eac8c8f0dd42c2464180d23d9a31fc0430ad90b661fd882f05b118f62098a608c771ef485e410182023f6c10283c080230a1c0b680108c73428c7ba83ab1d79185e02394e28c2713e423b81308c134b9c2af86f7155d07c6143843710b607c43bc403b80760a1c91887af01dd07e60fc82188ae3082c14385708bcf11e40b491ec8023004407745d385e6220400290c28b9f50bc3f392928b873b3491845b18f023a522c3cee7054d160e29090c48b0305cc949457d881e105c41d4579a91a00da2a2d2e72a52124431085448407080c2e5456faa520c422b6c0d9005115a61058171054e0dec3f083988ac7032c7574279866a09e436b4561a2a20c42153c607054d10162888f4881c31014070455f85723c7c7a94557882642ea2a3c6b92251149e1178e308a3b070408d45078d52149c2d843b9877213f63b5901289f71a9c71944f588f24eb2236c59f08d913c67a981750bd5138611b8e3089a30dc4a8944c9a7e23f1a25fced9097d131606c8104897f516c2e544b78d5651d47ce44b588fa486c4068e98896305cca17438380c23aac40180b5070645a2254c6a3087e308426884090e4e19cc237414b8422052a250c7b1000d0f6611a83d8893b05c4719449b8b46297a1d7c03b02e20a1c008828721090a8e15184310cba0eba179c06105e5126623a831085230a448c0446d89120c42223c2c1057a06b47da44458c4210b492a441b890a4d2220cc48506850fe62d3832e87bf1c1451e43db85820af40d693b287b30d0471843b78cce19a41db43c1802e461a1d8cecb06210e6e3ef951087330a1c353832085bb19d480782dd25d90e5e2908b2a872b058c01b4383832e09148394065866a124200dc01b00c90e0600d8fea86c7006c5ee435f8036314a0bbc01b02ed046e00d811a823f006c08f41f9803607e21aec01b1d9d0d6600d9114829f006c0a7435580364d5a1a6c01b0bcd0d1e00d913c8687006c7e043418036443a19cc01b1f310cd600d868a865f006c8d3432d80364522195c01b22450ca600d8ec48647006c768431380363e1a0ecc01b03b10c4600d83de8053006c014430b82d200da179d20321a104262d3810885b3104c250427b8a56082c13d403f807e30d216bc01b07620eb4825853516ce12a461442d5846a537a164c16315bd0b1e0188baa854f0dec139429f846a38aa14cc17320ad0a2e0cb81a5214200da13dc5b9000e0c5c13942798c42124213bc6e10bfe10fc41c423f8b4208b2113c27904f61d72101c34525d907c63c6936e83df422479f41eb83320fa40b48eac83d350dc94c8f3f260e4c9422c950a83cb061c242815780360364024815722aa06d4113811a839f1c143858a3e839b16442fc8c508397006c8ab910f1e35060e16d81e525f505d600d90332a0a1bda0adc2d1083a219a0a5c20b1a25050623a94f6825730e43ad4129a68608b207dc4e9206503de5f1818281cf0f0ca5483c08117109c89a4089819a492a043c32b0459012e18b81cc804f180c8174021805a44ba00dc01b01ce0e6c1ca8397004218342ab80270096081410388fc804f0e6c1cb80210036039c306855705320fb4307874d0296111404380270afe1e92013c29900420fb400d80e70e9a052c043860f088a009c07d808b0aca022448d830716fd022e00d80e700421cfc1ed83d90e9a052c055866b004e03ec3298fe10d360e6c1cb860d0aae24741958b7e8113006c07380210e7e0f6c1ec874d029602ac33586531fc21a6c306808a804f008400d80e70e9a183c222829907da052c04380f7025219ac05583170112009a094c0210036039c30784450e7e0e6c1cb860d0aae2b0a07dc29900420fb400d80e70e9a052c043860f088a0e6c1cb860d0aae24f42b2893e8113008400d80e70e9a183c222829907da052c04380f7058e022207bc41b0aca258a044c0210036039c3a6814b0c1a1cfc1ed83d90d360224045c2fd1a7d0226010801b01ce1d340a5839b072e18342ab829907da021c307844502820e5471f89a7083626c4970852b0c2d012e025844709c22482025c0210036039c37e8397122625f46eb857d12f225dc74d855f252e24a44c285cd0c120d7407d8c9f12fe24e48e38c951125009e33b8fe0804b19c4528402180364d2c073401b80360094044934b02e9006e012808902ea0e6c1cb80f70e96056c02591f90aae328c00d89190ae6269a00dc021011600941ed83d9011203dc0a580ab0cd6072c3288fe10d36009c00d832d1419009e0e58021011603f400dc15b02560e6c1cb8025011205d407b874b23f2155c02587c7004e056c00d812b03d6009404481750c1e5492045c0ab01ee19ac0e586511fc219fc0458025011205d43a5814b1896239447c845701c60b44475810d098a04a2010c0f702b6022c0918025011205d43a583d9003600841cb815f093612f40258093079e0f2469041cb804a02240ba80f70e960f6425c812b07360e5c306804b0aae072a0adc025011205d407b874b02560f641cd83971ec2056c25c804b0397073c0e5812b004a012c15383970792376424b8e44839704ac4c6839f1361056e1cd83971ec2022c012808902ea03dc3a5814b0256115c02583c90282056c4df8965134e) (ReplayFast.packedGroup 6 0x4b20adc3eb099d055e0bc81568217042c0ad480d87d22032482c3c920bd1e4e301879287330dec1cc48d3a8de52da403c3c9100d143628688d292070f74a7848ff891a49aa09fc13f0f2d12a626384a8802300d4008412f86aa04ba1ccc17107310b5e02982d68c97192c568474f87d61d3a01fc5fd007d23f619a86d290e721cc71c47df911239423d9d04b07e20eb43d9930c85eb1f7c17a48fb868e391a47cc8891c7d1b760cb86dd070923de01983cf16e923d62458322878b0f14986801520950afe15f8559241923be12788ed910a4514a6648eb8b22418477280012956212a474c69314d9239e213930683a3082c2fe81d1000237720e8c20b049e17f40e848e599fa38fc5778e1c91c7390c2ff824f19fa390c83a8e0f23190bc62fc82f091bb23746b948e199f608ec67c48dd86f6358a46dcff714a507466ee826d001607443dd48078a52201a3b3c385006e11f43b344bd890a12f2452c41302e2229246ccfdd1c6d07463d581d083e707cc3d448d5a3ae07e225ec1810979234e216938a807700ec71845bb80a62f941a194e30b760eb2267ceab099d23467d78472919f086c7ca48cd80f2274a465c5a725291f3611787cc919308c468948c7846a3452423d1750a52084402a938d108d220e1bd8882918b34040b58cfa9187059c01b47f38a621fca343c197225515b61638e24888f013c2b643c7878e060424280df089a13fca5691d31f66456c8ac43c7889a11fc223868711820c447bb8371078e06b415f9460918313fc92d48bf857e405245ec5330a6e10ac01291a5229d22ee1c291e282d705ac01b48b98c3e37d245bc59f21ce30aa45ac16f19bd22b65f288b28d2f1a5c45648b38a6e43c42b048b1a2be1edc83e8073108922b634c83109157450c7bf9162915314a41c58a79015227b2452c6ab0a6245b445287ff07aa4da2452d1dd22d9228e24594ae9143082c2959366896f05cc052877d0ef63e2476c84b6913f3e741ea8298912f14ac91848958d561df43bd8f891db251d481844b782e64ec484184b691271fc48c741f1806a07c2447c87106020462446c5312811222e6e68db291131fc40514793850e082c2958792807f0f2401f475b86f61d6a441c03502da4b2243fc52b212d21f693c83fa90f705bc35190070a4a1dec1ea941290eb093c2c8935b27111f6e298882e8f2b058499990ea83531b640d486d2825b11e406990a11dea129407680ef2a220b2c3ed87950259197e0b48f6d000a197a386c3c3253e1c3231ec5290c792096301852923211fc6412877c8633093c2fc87830f123df43de91f5063209ba3eec38f0fb90e0e1f283828d6f169c3f88fc8852f0a5c35b487380c221be2fe820b1bb921968c480a4909b220401b483f8bea4a22417cbcf2485209e1088b70904b21842b34821903e0292099c2130265207e6a88d3d1c55207623e81990ecd206692c8775241d13c62d384f0901b0e140594809822e405a178c59105e11fce9c0916c8fdb180c57f427b8c0609ea3f0c4730fc211c2379c38d0de641d23f3c3c928051f861fe811e8fbb1bcc44244cf899e1d3a3e3c6030f8d1f663ba877b16123b642d7c5af2611133e43f84cf22c50746105852b03a11f5e92993bb110d1f360f38fa48f970894188429982e63b6c14c47c98c4253d2250c77d01d2128231cd3071e7e3dd431c94108f8f14ac91c463983c618e23e2cff7062107c60b681f08f874e6c3ba90068807008c20147c18826308c86347b38a2e421a3d7c2290446518c18841d980d2116408c81d92a151e9610588088f274ec43d980068f031434a1c45678bf2164412783eb165620dc2b385d68ecf458c379c78b0e810c9e3848b1f064e2d6230bc617229e3cfa349d52d0de61a4c1884747a7f2008c3a34765849e17fc7d1475ba056490a21bc287086e3a8c003473d8d4e1cf23acca5b00f22c9213cc27906211d5e5e18bc70dfe2f123a9c25f14151d269a993dc8e8f18bc3a44539813a1d1a201c01708050a5629c82948d3719b434d45478906151a3a2d47f0e891d4621793ee825f0db4097474f813630da35ec0ab0d791d2e9e8929a8e931894a874747871a42423a2d38513011076168841c8e8717fc3e64741813627da39ec17324e1109621290da8e77187c7af44038806047a35ccf17176d198635c8a28823f047c2294295852a1b3433047199c7a0e146cb413380d21ac41d581328dd31c643744739806600f401c8cc28e6b0eac392cbe50e491cc681687030e2a2d82397d01f146252543918a408e4f27944ef871d13b503e607c89e48e4b446c8b382c287bf28741ef8a3a8e3f0f3c87a470b93b6278c38589e68d5b1ab438f87210e1e290238fca390e1628f2376c7570eb61bb47fa470d823200a2374c71f0e4a2e8a373c5ef20691b8e3718ab71522098c54e46e38dc6099c1328a848dc729fc1348a988db72e4c36d8be10e422e5a36dc71b0e321c4c5ca430d954e2a7c552830d1541073e99d81cf292e287a364ca0515c2280a363d02d17d22d02362c37102e91ae651386ff14551ade21a81028d6b2e64a5c8be10e0a2e52358c67126a11abe5ce857b17351ab650e8a1f0e0e288a2f7c37106da17ba34dc6571e21144ea5e884d17e6144c3898ba48b8714bc2e14695879e431a347c2ab1ebd1a2e2978c1a8ceb19d458d46859c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f6492187750ef61dfc76c80d51cae0fe4a628e5081ab3aac8b48c8118fa0e342e68385083239440b78413221603545f393090d0614543218598841f104c88584770fb102c602f80b104f6083c6f580cb0ee6379c0af86cb29d20fcc2f98de91bde10462948b68841f017c13d80b1041e39443b9815f0d9653a47248e570b0a397a107c05f04f602c420884130ee6057c06586cb29d20fc427b85af1c8e083c72645af807a14a41e4906107aa0b622c2c3c90c25104601e8e450a520f241d287ff046208d43d88e21074f225c717427b9a7635640588d551aa614a430183c907f61f043ff8d4f1f1208bc1c58d4d176a21fc4a241bb8cf611ca05bc19501ba0e1c55b40b18162313c69d40b1989e356401e85a708320cbc6a98d57070a02c48b440b38792431a058c7830ff24cf202fc05f016602c405b81bb19ca3464803877d1f12343468d838b043621fc3e3860d1a3d06ee05b80b10166017c0dd8ced1a22511c69541bb816602dc058805f0a5206ec67492430efa3e2484b8cef0c1a33841c5821b0f8d06ee29483a72216468c3be87b10f7a3e247b5840f082e3044609838b0416086c75289ff104a180c846827b0f8e06ec1f682730b2a4c6c38e8b3a874f442c68740b781620e9c05940b18166017c0588e3f2532152c96d80b706ae029c3be8f890f7a1d8c6f18e3b2a3e38743c9820b0c063ba413985890b0a16e205bd299015e458494085dd267224aa058c05f016602c405b8deb1ca2102ea92910a816f458494c92810bba4ce46f5816123aa1dd43cc8e5721d600da058c05f016650dc21f92990b9a14a48b080b1016e377c6228c491bd2379c9218ae7104a082c3d2860307d211dc20584110eea1a8c35084971dda06ec408883b09a6092c8b540b7a502142c2f985dd2672377c3ed91a302be1dd44268de88163458429492990a9602c405b91a30efa3e243de87b10ec609ec412820b0c063bb413985890b0b092c8d540b79c42425471140b1a2c20e3494c809b250217cc2ee85e32672294c0b0847523aa1dd43cc803721d6426c7118fa301621d72059c05f016633f402f80b31a0a017c0598cdf0a52017c05980b70b0a53a467c8d011a120fec779887e8b0b02bc58c8be511a60e2c294821b035e33e46818385124d02de02f8cc7016746fc6a891bf1ab246fc69d92990aa250dc03486b1071602cc8b0844b1aae353429483ab1aaa307420985c316e6353c6ae86bb0a2218342c291030f8d02ce94c80af14ba4584940850b0be617742f09339035e35346ab8529070a2bf45818d5d0e061c44450405f80be02cc67e80b719da16bc6988505163234ac88580a1200e15fc3be87bd23f234cc11782a71c6516be2d784191a5611dca6884f929d234ca2d7c79519e902de05b8505163247e42d7896519de1d7e35188248b5f34bc41286a5045e345a2bec60510f502de05b857d19d208bc67186ab104915f605b8ceb24861dd4940850b083217cc66e88810a52057c41740b7874e02dc4b28d28816f490c3bd8ed90eea0e3405b8d01074f027c099c0af011102de0b78413221616bc5f340b3a86e114403486b1008a223c840813280bf259c02f80b3046202da107c52916e502de6618cd5082614a44a683fa80bf259c02f80b38462333202fc9670462334439c8cc319aa4a0452e8cd900be334c23f83131181017e2948bf917fa0e3404d83e90832253c1a18cc50f421e743cf87a308ea06643de87fb0f0e20541d380b70166164c2ca82470496017c2be822f0ebe332c10782a692cf50dc8df845100d21ac40228c1d0266223e2d38259111e3e924b2c5292215258e88388ae8e5b1cb4276455f8c16166c557855f02e925863518b3492bf17cc9d847cf87ca0e3c04d87cf0b1e43a24aec621281d256e1f68b4092b321fc75b8ed292af1ecc50280190db20ccc7de49558d4649c24a9c60116d11d7601a80d32436423c3ae49518f8e183466c494d8a52180c611894c929f169c20c832f198a334c069884102c625361178cca9297180c2958ed31d6e4ec23b8ce210062404c3b687711efa1eac3de827b129308d47174947a1a639124a2c60d1ab9174e2e980369217392484b8e4c89f713ec4858e5e928702940b9822f1c55250614c8e2a927f340449ed3171ca124ee80d8e369273340449bd24300ae084486c45b18422015c0199175242216c472b4935870a0e2c10d892719f113561c284d492674964861493199fa215c682492f9c8e44146f2492d890a0c42495c0371bc638f438c8e989253182c2cd83490b951826305859b047a1822032c0650621245e15b82b3036a4f3a26bc3e90c163aac40880b709ae091436f918286db166c30592130ac23cfa131c6e307da2ac454d82631515076e06c817b23ae461417d81db2602189c0e38fe506da245a16ec54905b913ee48584fa924f082c578492588125372033c06703f2024a490c1071f164bb2084c60d0211242e35586a31215247e71f88ef1c7124763f892429237378c6a8803511f1224e6638d051126337a48cc069264d245e033863e922b08d47194913850e2df23a5c46d0b421d2c2438909222d076e06c817b05f646140ed82c1057a50fa0adc81302b524460c38772921f093c21c48db97ca4d1446d490d888240fa485d4fb1c6d24262438ac8920f528c3559526899f1644998412d82ca) (ReplayFast.packedGroup 6 0x46fc43c94e9254252940af82cd258617cc10380e51ca238cc72f8e4906f61a9c1e48b8e81cb02bc02f92b3035e52941f880e5020213ec723852907922ee2080c3850462547c5808b691275039605781af1c9e391471783850792406c57c401b8166331c02f80af026e356460f8d571aaa11dc00d81af006e0e14072822f2042064c46b8a7b0db2183435b825904aa2204135829081cb356402f81371a9a14c40808d5d0c1a0392080c53100861a8c302909716e62da4a01884f0812057c3d68100803735546ab8d5900be02bc0ac801b048602bc0ac8d4f01b204dc4388d530a52180c1e493b11096213c42888030ff63b6440b924f074212a421f84091aba1444235401b815e017c6ac81590486056446b80d900860704438801b1aa6498430183c915ee2be43068f4682b304dc0bd829703b503961c587ec816702bc02f8419035e02cc77880cb1a0a058c68140b380be1064940860d198e02bc0d7850b085e010c09b92571e524924082838707823d546ac80371aae35746a781990d4a2bd202fc0e5077202cc6f180b300be05646a88e3b269a390c1188e1d0ad20a7a072c05f2a4602cc6f1805f0c16039494080b3006a017ca90934d09ee38f471d8e4308ee1cf411b8e2a81cb02cc02f8eaf01ca032c67e40e59aa202ce02f952301ca02cc03b805f0c1602bc1f9934d019a01dc1e78def04620a52072c0b301ca0ee602f809f074701dc096c0af019a3aba072c1590166017c07280570c164d342ab8077025a395214ac607119d039602f80b302b203942cd80330c160f2c874876b0fee48448638d5504620834710412d8462181c1e788ce816702cc096815900be548427b934d00be166c18884750072379c6f7873d046e37820acc0d100bd04b6059812d0166337a096c05f0c1621e469d4129882647bc084c4f72a4102ce02f860b2082017c305859b016604249409521269a13dc094812d09ee017c2cd860b2426391472a8c731c9e50dc61f83e9248610fc22d84550eea44143038811006e0c4423a934509a61b7c5c282451f461d6c71082951c5d04a62cd81291a010426059805f01a2182c2cd9521269a13dc084812d8826442c803816f0a4212fc3bd4109aa4213dc04f859b1c9e0d0c92184750eea441414684d7006e09140cb8b85046e3c6c084412989325342059c05f01660344a9084f7269a3abc2cd860b01ca032c1888d010826340c6848159006e181c246823119f2086c105852f167242645a440e580be548427b934d1d5e166c3059213015e03346aa84131aa6355c6ae8c1d286e30fc23b815908b6115422e80370c0e2f545d48a63223a15ec9a282d917a2039432e8b828167017ca90805f09ee0344305859b1d5e02cc065831108ea04b409440b38c16166c059812d879243a2059c7f701663552094c7f71056340420983fb0b06127a084c19502510346305928080bf04b471f805f025a378a02fc109013e034402f807704f702bc107c5052579067e1e683b88213017c01780d1025a01dc057819f00e20fe471c8e3b20260f343b681091efa390c43f81bd846238720cfc12d1aa103460968de3025a034471e805f013e00bc0968077015e3aa401b841906ae38ec053877b1db23f74721860d0a2203341fb40d1825a38f40968d5101a253a471d8e43238608d47158e0f070e1b640b8901081a3017c096850b01a200dc164829e81a302bc48b8c6b01a104b60968deb033e04b402f803300ee02bc03883cf037a2dbc72841bd9c92501427e419f825a37ac096805f033e356472b80771d5200dc1e780a1083224e20cfc19f16de24f20cfc50b079e31fc64180d10b6200da038d15f00e241f42a88be5089a14141f7832d015617842ee84f3295a121c7bb8637027a11ac3288470825b4c5c02f40b1879600cc8cd84bd08121a741d187ff1f124de202fc0b119fa017c0588d0481a324b48cd85a50935017e058805f01a204b49ec8ce707f22594690412d81a200e41c680b100be028c9ec8ce71a4644146798419041e3482068c0b100be03440cf812d19ce180c29483f91a42104c1fd8c23118d04b60588cdf033e02c40de803d079204241a083431a0211d420990c70fee1ff43cc878f1db209ec25286a30d5604b467b427b82ca00da0dec3f9033f02c402f8cff0162337c058819f1a060f242d38d010826431c3fb87fd21d23b643068c211a11067e06880b1083202bc68181af02c708c4294893481a302c402f8739199e330c06883f919a2104c0cf40d199a603440b18cd0833f0f2486387ff129a3e24664838b043621fc4a841638826334c2d383c9218e1fdc3fe90e91db218346108cd881a32fec5ff850b079214a41d284190fee33143cc880301a6253c8f488410716152c0af8163220e108466540b1816238fc02f80b104f6145404d8e391c76378c6328c6906ae0e3c030803510ca401c3be87750ef21dec7c48eab1db23ac4122824b048e16642619041293e17cc721887b0a4a21fc206841507aa164c2ca883b037a1d743d3801301a2067a2ccce3d0b0b3f74a748e428a2b02bc2d38419065e24aa13dc0b101aa38ec6a887730d9653a40af86031c7a390c5b482312a3d035692580cb1aa102c602f80b101aa37949ec8dea81ab02c402f80d51c9209ec1fc89651c8909ee921838d125e391c01b84191c8a083e0b7820e81ab)) (q (ReplayFast.packedGroup 6 0x396c1538e308203006c033805f288601a408580d900860ce431f8137025a051c921877b1db21dd488c8039071a2f9494c8c3f013e02bc23b8be70b1e05a488e952102024d1427b815f277e49c4203869d104505a6a1d8e33285e397a0a3d4e9026e510c0969119040a39547178587248504b606c8043052d042e03392990a9650dc21f805f2886081409b91610036490c3be87751f121ef43b188110216180c2948ee5104a09cc573858907a60f5438b84090ce611cc27b851109aa396a085c64107562f9494c8c3f00d2510c09b80430672042c2ee83ed0259042e921877d00d2010c19c87bd0216510c10281470a22180c41282730d3a191a0a3d2430efa1d8c3de92990a96180c294882504e609b42c4901b181904b606c8311268a4fdc9df8218821702bca1b844b28862f9494c8c3f026e010c8b0842f25024464285946d14ba495c2f185e1035e0624794906d05d20e1c87e810525e61cd4921815f019e11d41b9877505de1e6406ac147006d019e085801b00ce079471c40678036042c033860b1c7e1834057805f025a38e40b4817b0a0a06cc12c80a50efa1dd47c48e431d563ac4122909720fe4f0c2c7822f01a906ce02f801b00ce182c0858e3f0c1a02bc0968169068205ee71c8e4302f6079c71e417b815e38f40ac847709f225020b4c10b00ce182c30680af00be04b471d400582d201840f5800505e5042e033810b0036182c02f81b302f639220d9c60b1c9202bc305860d036604b609680b28217019c085801b0c160a52085c0670036042c02f412d8a0a10bc88c914110da4f24789864d1eee140a085c5f3026e0f24021806107ca00e41c680e3013604b427b83ed13ae424c92187750ef23aac40182270ff63ac48b483b7249e47cc123810b087e102450b846f235e0412096c13724861dd43bc88030ff6493c3f491f2816704dc021842f0a164f249638f2908060412033c067003602cc04f812c82c7166c30485cb12524e42059c067269a410405982b50c6a156c27840b380ce006c02f81631c72548427b90412502017c09b8043269a166c00d80af1c7638f4721847703ce02cc1888e0f1c56240c35380e483cf09642e94163a0824a049a680af02c6391492187751c9a391c93794351c5a02cc01b41638b360f2459840678036019c0b181e71952434c60741e78406058e00d806704fa0a0c02f8043026e4f4c07f840902be319c85a91d50eea3aac29481e680cf058c0338e39003607968698cfc80cf058c71f81631c7241040b1801b013e4a040338e3b03ca090c2d390e90eea250a0f2c60300c20f947158e3d02e6227c43280a5098e1df43ba8f8910064ec42b283bc80cf006c057816300be019c38c81e482c7058c101c01b04060a7c14889371a490a7e00d82958792434c4984203a7b205ee98b8cfe82c7017c00d928102c639240b1904102f506ce722875f1c9905ee057817b00ce490c3be8f890a52391414a8e2c82f7490c3ba8e45006e50d4723416380720f9403093d902c650ec8ea8ead0eea200c82083c90f9e493c2668e5682c741049ec806107ca00e405780671cae42941c28eac80cf04dc02180d9040605ec0b191d70366484c033429782f64d8446a4291879e349212cc30b1c75079e0579485240107968b487830eee468c1178e1c83670be42f78154831306243a881b30d81055e0af8409216903560e0822d03ce0e0a00dc0d5003608e46a840d58036017c05780d504b2012436583411f8a38fc67e8e3b00ae08d47158291046238e470e83cd1295035600d80af04b208d40ab87191c7e38f401b80d5077e38ec440882b0b09035623e83e90036017c024842f030e142c06a84c119fa180c10880571d2a4ab43c18231048a1e6c0a4892082af08d402f80af03ca4acc0658157091e33f471f8e2b1c761aac11882dd1c3a08241c5821b04d7547c5a6425980363542101d361268e118c1f7401b8036548c00d820304d60962148c505052109663658d05015e017c1a0850500920964148c44d20820f0c83e801f0bc206b4279425980be3f143658231046a24fc67c8cfb19fe1aac30187e68407080c6ac801b04b20fe46639161208217cc3068d551aa635746a686a30fcd096600d825907f208bc0c990212082183436c83871aba353c46b837b157506b6912811b035909666ac80af00be106400d8c1d198e307c6aa825902b2354c6a7860307924ee46a690410156122c2828fb301b2036c09b8290852b180c9d84291a77e0caa12cc48b0a0a036c226944120fa13b49fb85512009006e12c823900360e8c12cc01b04b209ae98b82310ad9096600d8203a62e35620edc76f262906d61c6907082c705ec8c283dd1e0645540da93350582047414b84251fe1006e00d82390036331c305859b00be02bc9a68043026e4a04a9084f7183a355c6aa8d5d08ee08dc1c38d4f0d4e0dec188890301ca06bc8108193070a29ca072c59b0c16484c06c848f0202057c25188310fca0c841428105086a1acc07293448203123c06c918521fe4d1436b80e58a2e172a059c13700864d342cd860b242603640bd936106220a3c87f80ff230a240c9a285170405006e02f80af0166006c0728d051a0604040d78385046208d446288a88203340c959823529d234146808cfb0d561b641c38d0909f20dec30292af173d039602f80cb0ee6) (ReplayFast.packedGroup 6 0x27c0b48c7729d23954219800501ba057c0c491851e7e4c1c0808423086239447f8860506220bec117934502f63882002c03b013e006ca748433015e05a40028de91cb6393c01a80a70efa3e240338f3f260e148420490970282042472b4067813e02bc0668eaf07e2395c27b8066800b00ec00d843302e202a40a380a9003610cc01d803702e205ac002892e815305c423b803b07d202bc00d809f29d210cc0bf80cd1d5e0fcc1f885f309ee02a40858e5f1bd647bc21c902f0812091492e904b05f64db2054c0a9113e015c01691f7014e49c43be87750ef21a8c3de8eab0ede37bc6468c91042202d403d8273048e049ca84835b0fd505fe0b8801b007653a42198f3f260e04042908409084610c423b817f1cbe07546f5417f82fe2dcc6f7417f88ee401c8f784f709f20fbc6478c930be622547f88e3706220bec11793451c5205eea408fe482e302bc00d803b013e05a42198c7518e231dc6f38c73006a029c3be87750ef21ec475588810ede00dc0b880cd1a023abc1f983f100ae478c728889d0be606741238211128e40bca7b807b078a16ec20e848f0aa2388410d8791216e14ac00391b313f905c601d80af0036027c0b484331bce00d4053877d1f1231cc63b94e91caa3cfc98381010a42108c2188e511fe2181418885b9091e4d1480d890d0a3238bc71082fb192d050600d814123dd05ae98384311e7e10cca1b9299075611540ec886907dd051e01b83e9070a22048fb8775200e337a033c0670035042e66f810b29c247ba054ccdf1a1200d44aa40678d460504938403b803653a4219803b02be019c981933f0f6e1dcc2048423086214840548037028e05ac0b28de91bde37845b982411bd5051e7278de71a020b244a440a98036057c99f84090f6e02bc8c281e7028e02a411a817a815314840548de902e20f620bdc49d1bd502a65b995171bdd019e01d815f003653a421980af1aae06246ae94d51aaa03740d980cd198e3abc1f98d5904221a8c2d3822f1fd2353410d852b140a3d644ff403b803653a421981e526064cfc3db84090a42019c01b817b02fe11e40f58de91cb6034c0548e571ed2090401d8e2283d7006c219930300ce05ec01b94e903d6342456f8dee83d7006c2198067006e4c0c0bd817f070a07ac41580af035e4cfc20484f91842129c35381ef03f23da4120821b1a16064453841f995be37aa0f7cd05048233ea0f5ceab0f32428474a8cde82ff393c6f38adf1a01019e00d933f0862108c3db930329d210cc0f3806718f631e472d8ff111660c4472b847501531a8c302898280cf006c21994e926064cfc211843103ce1edc0338c8f1bde324c7f888b30622397c247890d1c5208d40f74067815e006c21994e926064cfc211843103ce019c27c81eb03f205fc10180a91d5d080e1c386d91c6649743538fb883f34cfc21187b7009a4c0ca749185028e042c21884230866320c7f88311091e4d144868b0b208a49b454584611589042e6828c09180a042a0f5c01b086653a4981933f084610c40f387b70a42254a033c7b70a424cfc02694e908661dcc2b1887924e6032c03385f308aa118c9619093012a4b5c0f181f91e0a0aac61286f703d6397c6f78e2903df1e4c71b41eb96d237ac719925d1c4a0a1c57941e780361edc72a8c7718e6379c7f888b306223944247890d0da6388411a8e2f070e0a8c80d837b1225079600d94e90866355c69d8d5d07d2079401b838501a621043cf87990f0e20ac74a8cc71e7e4c1c83184091aaa308427c883d1ab210fca1b855e83cb006ca748d5d183a307c6ab80af29aa35540d980cd1d5e35647ee94f7106212342478f89121a076e43f8d4c836735546ae8c1d1e7e4c1c1b6852108122dcc6ac4189886605a43cb417b809a1dcc2b18191047652c42b781ee82d3418c0444147915a157a085c59b0ac10406023855f21020db2033c17f0ee5017e05583ee8037006c02f8067013e02bc0668eaf1c7e006c033805f015e027c0668cfd24963abc71d84051c863a147db902f0efa383c1178f892786425a033c05f0036019c057809f019a3abc68280392486076c3bc40e59dee4a12033d31700be02bc00d809f019a10149258d010ebe342202fc0670036027c0579161286e112c080810b00be1c640d780e52502096471f934d03660e1c0c9868514e503963058e3e80bf042c080806700be4a6403481370086458405791190672056471f8e3b1c7a38ac9a69521223a11dc72184f70d4e0dec072410b8202019c02f91610036042c0a38e3d006e2064715414780ce017c057801b0202458461f943702161c642258be5028e38ec71e803707d2197a085c06901b218fc0db87a510e23872080c05f00ce510c1029161003600e40858101031205a42bc877d0eea1ef40f28037286a395c9a6817a83cb006c01c806700be0404085818902d215e43ba9437089645840d990a5006e220472b41b38c16166c032911d0b96124411e92e6831300e4a1b844b17ca30fc8b09281028e182c71993ed006e24cc72b4169a2c200dc7278e51248611f41c295210eea13dc26b41478a1651b436087508203019c02f801b0216510c034813701b2446431f81b7025a04049a6943b227e21c471241018036019c02f810b028e490c3bd8ed90efa1ef409b9443025a4464102916102f605a4305810082f7))) (q (q (ReplayFast.packedGroup 6 0x20e9a6851111a1012e0f480cc802723a403c8b5c8013012c004801301c6027c05781eb1126033467c8f6924960fc49428cfd1a0213dca698d02801300245f2804b00264584a1b9299089618ac04992810a1617cc0418e23049e03da041c0ef01264a042f98083009503de2a583eb001200d407b93390b1e146c8ac85d702be42a442c40f7806e034c0f7408380124a642a5943707d6038c12792430efa21842eb858f2672020a077c00903d2004c0774093801207a4009809301df07c40ed409380124a642a59437087e45840258013012638847118477212a38949a68e290bfe1b8427c824f1071024e022800900d24a7c01480cf008a0024034804b006a093c2fe92430efa1de43de878d04da0814049812301de08cc3ef40ef806a05bc867404b8026002401a8e27253e03dc123838d02d6458403480451cb2490c882877d0eea1de401b8f890f7a1e3401480cf03aa394c0b780a10826442c84a847729a22f9c2bf817101de15dc27c8683009609ca0ead2812672163c77285bf1cb905ae0098e2701ee091c04f80af1a0e0f3c05080891ca503de0048c8b190e039c0d6844d0896187431681e91cb2341c75488db006d004e004801301ee53ac0f48d0681ef004c00480f722c253ac68340f783aa0724a8f81db0416490c0b5910b29d63a943ba8e351ca639640058eab2502142c07b880c83b700d40fc41d5a69a07547208e43046e093c2fe88831c550756105816b29d60952009c1eb21ae002412380e7089a112c72c8ea9006e07540098e5c83ab322c643934d116e22cc730933914a60ea4729847508120752009c00921ae091c073844d1cb23aa401b83e9253e14ac7db877d03b610e47c48e35048a0bec116858f21190026009824b21a60022125c0051c95091e00d8e4083e308cc70e401383d600260048cff000a341c04f80af0536221467e878302d21ddc8038d008013002479f801b0026392c79f801b1c82490c3bc87fb27d6433472e816d8466389a009c0091e7e00d4071809f0026246c14d88891c91004e0048f3f002607c4119816c83e30184856887282db0a6c70e4013a9d608cc70f400980121484002801302da4f5c720416d8a420014009824703e20a6c01a80e3013e38ec28588850f061ddc05388f102da51247154247a216401c8658e4083e3004c0028521006a07c488581f991f239020f8c521002607c4071809f0536246a0f8c0051c8232246428e531cba490c2858ae7051a1df43ba8409081e105c0fc824b1f121f947558e5922d20e140cc8197090a2ecc7d484bb0d3a38d40af91910b6e099c2c9859505ea0c7a009c005006a4c1c831865b03e2004c3ef8e52802701841f2803502de401c756877d0eea1de43bd81971f123aac3cc8ed91d620914442816f260e108c0028061071e00d404d8c8719163974a768ff700261aac01b8e3503ce0bec7f290b683e3102400280610a423da412390070eea3aac4428e2703e2095611b8e34848f394c4378e20801314840048e39221639140028e4b049e2cac9218e490eea23ec3cc90eb040600dc726841b0bfe220c7164009a0c6391480387790f1a1dd4755816f260e10240028e4b006a2cac7648e4900123da411b80ef1c3e0a1c7164241815e05a2113c50d0c21080e307928083f310248a0906b0d3a0e7c94085f3232107be0b09101006d07ae1f5890e83cf187431683030e8d07967db81db8ef21e343be87b104120046143801083b30e343a041b391b238c2009c0d31dea3fb4009417ba08202ac11b817a835b014ca73419da50211fc215905b0752450432a81898b520c420bfc01d0ce2100c52f94b5125900460088b47000d05ee2d084870e962b2421883a882e305bc419416b8a5e10da0a3d03f1c55050618a83171529042e3bf9242816b0cc47df818e80cf53dc033810101690426214904a82033acc0e39086816b3ef412182fd05f6414a04bd04b075211cc23580150f92193c7af8faf055e4c7203ac5a7244e53fc7d24067a9ee412c1d480191e0a1f247de85970921001600d80af000a019c04f9285086653a428281691dee03348208f3f2a424c1c05585210812108c218803b03120f6c7f880751c923794726857d1c8901d601b801b01360e3c03080751ca237ac23c900710ca1dd40cb94f70eba0e0c27284ee80eb01841c78037013601d423c80a50efa1dd47c48383212e17943ae8dee80eb01841c7801b0136379c8c794f70eea11d41c185e50eb9019e002801b015e01d42499285086653a428290410156025c0668071009a4cfc3db832d084610c401d83db1fe242dc9368519035a019c2f88f451fc902a61e68958812f006c002904101561414a9094e900ea02bc79f93070d961024211843100760f6c0c48d591aba00dc3518479094a20c41968f890882076a03ac005003602bc94284330a0a4104a9080ab00ea033403893031c8a0cb47288c771a02025c3b840758d96418c6aa406789de0954227811900ea284201dc48b1f660caa002c01b015e10cca74803b013e00140c4816901ba019c0b78de91bde0fa405480cd19be3abc21c8deb048a434c10886a3045e379410d8956815337bc6f48f3f260e0404290840916e637aa033c03b013e006c2198005015e05a406e818900ce03346808eaf07e617cc4a38f9105f608bc122936d0f65019e057801b0076) (ReplayFast.packedGroup 6 0x4dc786827d286509c613880091a9909c611c8e2483a3012c7104189819649da0b6c2391229051ea8c8772812708c4454407389121a4418840618792062499b404b853616b4002804b054601cc026904b01ce11541f786110be6115c1d68521012601842c8824f042241d407787830f121b7c7be87bd28163e4c138406180960a6c049806103a208c467c407385460a6c0498061000a124c14b8c0519fa051c6818073006e11e40b6414799fa0e342d683eb0096026c23b82610476051a151c09300c20a8c4fd8cfe8547024c477829a853f1b8427c8b5d140e0fb45a2429b80c2012c14b82391a090a5e4fd809284c30fac04d88e522de1bcc67c41a79c522bbc684416d871a093c1f5809b0bf21bcc3ee93b71a06507467f41479a0a4e5c67d409380c200146838093048e051c98b8e5c828f00140b680050126091c03082c71a0d024e002804b086637b40d3804b047208d472e87931c690186002804b01260a6c049804b237e0a7c724806104c2051c856829684c3012c1188093053e10cc79f804b237e0014057824f1c4a37ac724854d04164a5c11a8e3321da0a1c588826116c90a7e11c804a853708e472e4297809608e41188e24828f024c02582391c7d024e02591bf012614843db814704ab0e341c78e38828f012c04985210f6e1b2c04d8255028e38f429882311c45051e2c885210f6e16b48df80cb2276212c14b92772a3e17cc11d85b50d56051c8a58e2c852f164489d884b282e1bba12ac04b012614843db8005048e14c40d3c2311c4d024e02586cb237e032c00292a300961dcc0af81a701260e3c7238b6b1c99069e3b9815f1cb2254c73040938b22026c75a884b102644ec723824f2999012e00280091ab609540d3838d01260a5c025800901360fac2c885f51aa6093c8b092991aae152c23b87d084ab024c0258005001207a46a941a780123542049c0050012356c477829680e7122c282844d1eba024c27681a700e507560ea8ef31dc1012e12a804b00120a6c98b8d508537002466342558096095400280091af6335447b8d6e80970954004804b1ab10a5e00482551ab1012e0258295801207360028d5a809702bc1078009198e0a5400280af039a152c1e2804b07e10a56148847700120a546678aef0e9e357c425822f2946359214ac009245a0a4423b809b09661e0c76442839056212ca068b4718410956002825505060a460048d568507141414180af2082083c05591610b420cb419483db0c2e0a440048d528523002479c915c850b242479f4255846e00241488283050a00246a7847709860fac24986fd0bfe1b841bd83870e52226c44c882d1d562044409907504aa134c3a18cc7032e0e1421f9437285e354c0af80dd076a4c048608b908523002427c8285a69a3572141c0091ab509ee663914d1aa509be7cd94168497201ca6641d58a52502a0c4c495100905ae1d484730c9e0622077c057049e1762039c62d00e603ba084c0a51d4e47d2039d15f00e62f942268505285613b41b886f527fa44847d0402b80a20424997401b9bfa06747004009801200ac04f827a8013002400d81d502d5002600d826f00120a0a0b8d45d0205006e0b8816b073a006c12581370086142c2178203050a50cca21929904fb187c74b424b84fa09bc0b8816b073a006c1468e1f29d6092a146d16128864a6499689192a523a5a142c347040602ca13ec26f02d60e7400d829b114e389a0abc0ff02ae0412137c23302e107c6282846d04f905c60f8817102d60a6c92187751d563b248b180551e1a081441b8e491e1a081441b839d0036458448c83851cad07c60b8816b073a006c0f88e5d1c4e490c3ba87790ff64fac725916112323964117803724b238d20f8c16b073a006c0e48e6f041605ac1ce801b02e204dc02191a315ce3a943be87750ef2102400587b11d561fec0038285020a03644068e5922c24334125417182d60e7400d80091bda0fac0b581712532152c004824f1bd6490c8ef84ce83ab0e7400d81d482e305ac1ce801b001237b401c8009053622246ff416b82e23cfc290843302d62cac14641718012378c0f88f0d00aa05ac764878910c205c428285671c7e49a41f785f31d921e243de824f1bba09bc1058e1d1c8608f4707417182e238f20f8c1f1040a20dc0b5c00502d639020b8c4c302e20a3421981f19c7e10cc0f88433048e093c43991a328864d343be82051c861ef42ff826c851b00140048de31bd637b46a38283a9d6377a0f5c50b03b505c60158005001205c46f18ded072e3cfa0b8c5ad0866091c3f888f9234602940008e1d045e3b2418c8e2a805705c40f5802a84fb310431b425588ee4782015cd0304aa00ac01c8171013e02bc6828089269a3404684847709f21cf43b2826799f608bc67c425582e22474015c1f904aa05c40048ce511122cac015908a84ab05c400481f919da33940048f6929d633820fcc43319f907be6808d09096233ea0b8c00502e2394c07b800502d607547208e5907d21b7402b8bac83b71b443a841d5801237b20b8c0f7000a05ac0b88247263239720b8c16b048e4d3407b8171005a00140ea84771cc213e439e823d1c69075686b8e2682e3001472c416b800a00242198dec81ef001468340efa2be005483e844d17ca18ac04993fd24da3c845bb4009800a0022049d1530785)) (q (ReplayFast.packedGroup 6 0x34042fe801b001632eca8380c91f9e3a0412280311cda0e2c105852f04da27fc12982230f76086488182db14261ddc50d8a0f24860c240b68d788063006c0058cbb19720114837400b846e08cc00d82390bfa00c47108fcf048a14bc105826d0f761ee43bb87ab1006490c76080071ace002c14393371a824fcc6ba4031803617f42d08239062200f40188ca52a0e39ca01ecc992a0e3992018cfcf048a082c13687bb0f56082c7fc909f28ca00c479f8e3a80633f3c06485cd0a423bbc00392990062153465895071cf500c650a830f13c1006e0028d9a80130884014400584e200c498b803100960014004803d003634b4a4883191a4100c601e801b001200c413880050096015c6968d191a5222c44778d2080af00244fd829a807b006c004803104e2001402586cb237e3a344778e8680370a5c004c009003604ca004c0af250202ac27f847f1f664584138809b0126006c00285ad0012184428680571aee14a41e494050fee0d7c1d280db007a350a02bc09b00ae024a057c01b00620a4204dc01b0481024e00d803104e2001400480af1ae235b404980cd22c223bc6b440938012006c018927f1ad9006e00d809b01264c0c3658cfc803727ec00d409b803609c4413801b04e2024c00286cb1f8a02bc6028cdf078e00f44828cfe8037024c23f84ff1f8a001402580af01364c0c365801b195a34741e3802f033e39fa04dc271262e001404986cb1a0d024e01880051cb24c0c0188e3d00af09c412783eb0b223b944258813099e21543df85f911d615cc13640318136015c13891750062024c219804b1c7500c604980b1013609c401882dd08ea1bcc5778433037900c604980b1013605f445d87850ede142c21781870866015c00280b901de399c104803100f6048c11a942d21f903be04d931704e102e611880b1813609c402b9175013601dc04980b108660c0a058c005001210cc6b8409b812610cc0498271000a002404d829702fa02c46668cd7198a0e3440e40b18012073414b80930dba09c412791630f122184a7c854b25320c5a04dc09304e2012c04d80b1017234648df88ef1cf502e604981870ee633f2058c00500963a0c4888d1c8137024c0588385015e130c0d78271000a012c04d80b90c0634b429480cb254227bc10389ec817302c404d827101260e1405784c3035e00142d681870ee614a4118814b0716086c578409b84e20e3404983e9013616442fc80b9030e142c21791a08173093c138804b0632092c72240b18126012c0be92b301963402049c11903a24c0c05c80b103a2024c08c82710b5a0a9c48f40b9865602c605c81d10162143c08c809304e217e425e869d02b502e608c81d10162143c04984bd0d3a466c20494d704e2001498b86030fe62322049c1d10232130c13885ad015e4c0c0778773035e0e140af8093023203bc3b9815f04aa074498191bf048e093c05c40ef806e0fa412a811903a211f40778199260609c42d680f70b2233f4130838d04760a5467d40f781ee03be12a847d033204640e8930304e216b48f182c90f1603bc0c08e2b047623920c0c1d904e103be9818271262e091a058c271063e16440c0838d03a204641f4809b0bf2093c05886e1204e03bc42c8f7d0fa6450ca00847d006e535c47040b184e20c7c2c88181071a074408c825507d2069c71b80b1070a0a52058c31f04e217e40e8850b03020464a6b82a71a1202c472641a784e208ec0c58773034d0c7e18f818103a2046412a80051cc2389c285823504e200143028e3506f6223414386a510a21fcc3f184090642466c1ca41818302074408c93030656387411d88e30ee6535c0af83388303074408c93030656072408c82710b5a06043b988e4830304640e8930302be062c0c083398232095412788e3237e02e601b80b91c710cae0e881192606091a0e8c11904aa09c4025831f03a20a6c19583191c8a093ca668859046a1eac1d3432b95de09c218fc23102310c668df8d00852b00dc1ca90b882b709c49c4815b1095046608c8295062f093c138800911da354a08cc297015e492c0669437052a0c5c08c8871052e02bc0b48295062e0e1413885ad0012246c4558d4c862f02bc14b924b019a50dc22592990a964a045f2850b2672121405585f307d23fdc21684b90d3a21d41384303801227ec66642fd8a9a175217cc71d17610bd66a890b11aa509560048d3b04aa0bd41389303262e378a12ac0051bda0bd41388cdf260646fca6b82550ecd0bd60258de685e70f742ce859f0b7a3d6a151d2230b82410a14dc04b000a394a138c29b0472012c728829b054646fc682827104124a042f9800525623972151c2a305e6001472e829b049e341406587730d964a44778815f1cae00dc05c8dea85e70a8c002829b1d16349412780cb0ee61b2c9488ef102be3a2470c92071bfd0a8e14d9303000a0a8c73e88f71d150b760c38f3085470a8ca2b82708547001472e429b85460a6a163c2c1056204f462042a385460a5411b804b001235546a78d57058e080c6ae42c7849e012c0048d5507d60dec2ff85a1258248141c293391aa50a8e004804b068e3552138c2a304e10a9e5f288d2854708c4119829b8012356214bc04b001235520bfc60f008a142c94c8069286e2f9494f827d0e1a02ac2858485125a1af4014859f02fe12e213ec069085e) (q (ReplayFast.packedGroup 6 0x106417d81e71a0233ec0b980a50b9e1dd468488030c1a17b4288867b0a960ef421f95210fc211a409c90250a921bb2195c343006e11f46048c05049e01ac03682c3002a00742d3825b045a0bbc0638cc70d32407419882b5a4360a3c66f427784b63e34061801f00d648948f281b084db093c921877510221df47c4802b1a0e4f6467f8ee50a52180c1e985b915ce096c24b87d6841700ac942410b8056042c67f81ef87e609dc1f8410b8a9a00ac2e683f104020fca084c6f5035609b2015c5cd021200ac68181f90216341468486930bfe3da467c821b04160a7a084c10b19fa490c3be8f891a12505c682877b1db2124c0848d03046e07ba084c24f23e233fc025c03f046633e2015c24f050602943be87e5181230140258d09021234142368f69005633e466f8399046e33ea025c04b24d23412085c04b269a3412025c04b03f24c8408541f98b22093c0638cc70bf207e467e82b51a0210cc5898cdf116a33e4988886a856b07e467e824f018e331c589905b19f107e612780c7198e1644921877d1f123b92085cd0307ce164404c81f919fa042c0da41f99a060ad435486a103f2342404c832b273e1dd4803843319bd0cae1ce8c03180e0e3c1c983911076202c1e8851112e50ad623b83e7013247d48cf8edd10a20e3466f8ed919fa249424f41f99a0617e423b83e70b2202643518525233e337c1c681f88097093c04c8283014a1dd43be886100960aa68f88cfe809717e42848591049e0f8c9cd8479006e012c221428382be0c2c7dd88b4821317dc2c8824f0a4a337c0848fbb26824a3c0af82ef1f9a33ea084c6a30616042213fc0c707e508061f6850b1a02144468485051a0609dc34982011a0e1b8467f89c117820f2467e827f1a0a3da410d8cf904162d5a13fc47727360a0a100c201049d09de2858d010a0a340c23b85111a12093c1f684f7291649048e492530a96341c1228276837f008c0df8fd70585017e13f850500bd0a7690f835c84ff0a74140827f21c6026a14ec05f0a220acc31886fb18f2323c2858511015618c431182b505660aa415b8c73190e1b842ff829d17420dec63082370da6513c3518bf484df0dbc0ba426d86de030a018c03114d909065ae8b590dfe2d6a0b2cb250e062c8a0adc433048d039e29783cf041a306a026c17902b617340b28241009a093c04d826d023608ec0d394a31096200c8a6814b2096039c3db83fd0a7a14d446d426d846a090402681a702b6093c0bc82092946213c3c687ad075e10cc14a4241848e056c9fd824e82cb00dc2fc817902b6164404e84790482093c10883d70296059412383cf109214e42a583e720fa05b20b2c24102f211e40b2809d02b6093c1eb814b04da069c24985ad0b9a013482580e70f6e10c4226822f1e0a15048298ffa84db056c12781790672241c1238409267d090614a815b049e10cc0c4d3fb048d0616118811a82f317d42c8801b260605e47d6824682f3093c0adc15b00ee05e4831800a82f3056c11a933f08121dcc0af81a7120e11dc365816c82b708d40c4877302b605e414a415b82b60e341b886cb237e06141f38477034e00dc04e9396830b0604718836d04d9056e0c483710ee646fc120818502f2056a0c4c24706e216442d6826f031217cc1c1907684df0dc4365877302be0cac137824a870708c41874371819601dc925800a8523452c0a5415b82b606f4148838f06db0f8c9da40e58cae23f2042c3f301ca0334042863f00c9078e2cd860b03c6172a1add0991dae172a1aac63324e9089e305919c81d72dcc0758b6882b324b424285a1044e3fda07fc043026e036487f80ff02b243ea19cc5291dc2180c9d7432b82da3f74125432194922b1c03c8a90863f4f048ea43198d3a0422002c00510c50c5e0029430861f00146d24309800a34d2181c0051b910946002825085fb00146e142dd800a36e216dc0051b3d0b260028c3c854f00146c4429b800a361a14bc0051b090a560028d7c852300146c64271800a363a136c0051b2109860028d8284ab00146bf424f800a336a125c0051b45091e0028d96848300146c04223800a373a109c0051ba907660028da083a300146e541cd800a36c20dec0051b5d069e0028d94833f00146de4199800a36ea0c0c0051b8105b60028d9c82b700146da414b800a3662099c0051b8904be0028dd0824700146d5411b800a364a08cc0051b5904060028da681ef00146e940ef800a36da06dc005186102e60028c328163001461d40af800a30b204dc005185d024e9c2947f20a21d1202bc01d002a03fa025c6df05f900f6037870c806329ac37f8a6880173404005801b00620d540228231007a309c837403d8062006c117803d008a3fe40e0811b1f9e094c11880630192523c1aa8a7701ba084c097403d808a018c7e78245019217e47748205012100c600285f90b2216b42e68031048a00f402082351f9e032c3b991bf1b7e452c2a68db7260e3cfca58810120323c143e48f07252e08b46e3811f146e46c4860888b0a2227a201ecfcf009500c62fc85910062012c02b803d10a6358202bc52b041635ac2d9404b800a369c8c98d368063032c00280310bf2012c6d38db7041618e41368dbf0b161ee2025c04100c63f3c1298ebe8063001402085f90b223b7c8a588550f7e09b4102820b1b4e39a40638f6e8017) (ReplayFast.packedGroup 6 0x5fc0c282db013607642fc852905fe057c285882e813705fc0c282db01360a540b686030a52036c057850b250218341258ae7232220bc204840f082e1a7434f86a502be2ecc43580370b263a641cd93e4831717f404c838d1f6e1c7c1e7902f1f221dd43bc852d0a46485c1a7824908f61dbc207807f0c32049c3ea418582fe0c2416d8295030a062c0d3850b0ae20f3c1f880cb0055062e0c58773005608ec08d83cf22ed05fe0bf8239011105fe14a809b049a052c11c83090a1603441f7924302fe1df408d87b1046e14bc91881a6849b0ecc0688233007d083e3d487b504a1056602f815881370fe410782470136140423f8fb311ce0462107c20f049a0d1c16d424d87f207648b08290841f083c184802b023201c4869814a841f1b2c23f8343023100fe0a5811b048e00fc0ec420d8016074208cc01103b20464184823902f20b6a08cc09f041d00460ec8011049e0c24589824f061200440ec85f90b223e7408c407b805a1da43f58211217e40bc03d824d05a20df208cc1a7045e046a008c2db046e093c16d80110c1e4caa008c2db049e0c24015826d1c6e0044119811880230834a67877d0ef21ec43c687fb215e067c2198011054d09b6141826d03b2130c0158693043609da141c23305b509de2fd8211053d09b616d824f06120764015826d02164d3472d85fb205e0dec270426d8056093c18489f903b1099e02c925110cd093e0ec8239009a0b6a105d1210205080678f88ca83f308bc12d8f8d0186007c03590e310520bec0d841f38666438a0f7c50f2475079e1a1825b209601bc44380190786047403a90e2836b0f9c2c88099007242cc0da41c5855e4f2c3b0407586d2054c0d8406184b6017c211843129ee000c81f853500e9000e12d806680030f8c4828001000601820bdc17b264505760ae801d1f6105ee0bd8610836f4a1ca4592530d1a177444384e7062105ee196850508fe14347fd835f063611243964167818e0b52085c239021605948f880051aa6168411983291c3e0c2c18f817b1c71042e0b2850502160aa20b2c16522c2052a0b2c239041d0526016802a828b199c0f9412b8c9a1b4a085c0c907e102768ea904700fd022e0b2871d0e222d8a032d3530a663bbc15f85590c56221c15c8561036101462cd860b29d2157c2e583a908460192025c3ad06ba006412d91e5204500ae0288d07011633fc01583f307e21534100402b80a2341c127809d011633fc6048c05018e331c0158d0102560fbc17983110902042c0258cfc82570144683824f018e331c015850b1a01022e04e80511a0e093c0f780c70116331c307802b07de143c680408b80a2341c68485ff0116340c370824f2916152c929843f00de02741f38c09180a031c663802b1a024a04225850b05e60c4423a811719fa490c3be877510c220442ed8f2709b1045e285810b885622f41d4409d80a2341c0458d0503f21644681824f013a340423b810b198e0fcc1f885f309ee144468486930dc21a8c42e8a43002a1b641a491e6813b01446838d0503f2492a045c0511a0e093c04e80c7198e022c67e92430efa3e2408b93e91a09045e127809d00a2341c0638cc704160d1c680408b80a2341c127809d018e331c1058d0108fe022c1918d0481170144683824f013a031c663820b1a0230246028427011645040af8318813b0144683809d198e082c93f8d00813b08d41278115006e02740288d0719f608e4682927f1a0211e4a51884b27360aa208ac1a51f7e0ca411580c280a3093c2d3825b00a2340c7f181150c160d745c283590ea603ec11b84c8822b04542d3824f00a2340c1978d01018e331c14180a50ef63b643ba88030efa1f947c4825b1fc634246048c051a0a1a8c83f83d307aa128c27b91f119fe045c8118fcb003a005402a806b05de41cc2c086f119f6413417d8331056a00da08bc5a7049e096c0288d031fc634241978d01022a031c6638283014a1dec76c8d050d461df47c4907f07aa129420487750f323024602819703560694145803719be05140a482ef1f7a3f24a148019224210ea08ac5a7049e096c0288d031fc634241978d011f1a030c00f8197034a08b401b82ef022a0b54663411588f2093c14181450f421e7c3f2877b0b0251441334051849e130c028809384ee0d0a028c24f04b6031c6638051036e007c0e08cf9012613445c281168127093c0638cc700a2070467c801f2046065c0e38019036e008c2618c09180a024c01b81b108fa217c66f811702220abc12d85a70c160d745c286c50bda08dc08a90ef28ca12b42559043140204aa049c051038233e4127801f204607140e38019036e008c0638cc70986096c6048c050126059c1ae8b85046e1b140a6934519f61b0c14e85210cb6216c7c58cde82cf093c0638cc700a2070467c81b7022f1e946824051849e031c66384c304b6169c11681e72046489408b802900a210648f28d0129ee0d7467e826d1a0901460cb822d05de093c0638cc7098600dc0d8847d10be044466f804f00a233e467e92430eea1e640a28f6302ce33ec11b8087249234142048f6a83cf169c127825b045a031c663806f00da33fc0f3830105ee0dac67d8b850be2230c78f8d05105240fc8898cfc83cf093c0378cff07c202ec035806d00aa00542d3825b045a0bbc0638cc70986302460282c30656))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c3b982130332088c0af8607082100fe16d8233003601c40088493006610cc146803e80e301c416d808500d2020418480898c0214a400d86a32321021601a824a810301a4038803504960b6c00d86a30a521804040802b27023b82040c6010a52006c3518493006610cc09b82350196025436591bf0ee621e436c815f040e2ee45b483c9030101c603482390612182c00d8493006601c41f983ef019a010c09b9443187e50dc22a80810112021432e829315ad0216019860b07e608e406681372886006c249830900860fbca1b8455011204b422595230b3610cc7fe80850622078c2a240898a42060c0b881568103182c1f98239019a50dc22583ef08aa00cca2181370b36006c24985cb11be3ff404240719d5e548c11c830900d200e400d859b0c1600d4249952109ee0334038831701020f2488885210b961a7424c9270810304cc0c0926f039901c6019813709ee08e418480690072182c01a801b086618240b1823d1252102423092170bce47f407f83c904e100d601a934d05b501a60ad8032806b01a4184801b00e2032c01a407180d20c2402685111e920762034c0330866091c0348033026e027c2d685110dfa006c21980390a5201c41c580a315ce1df42048f8908e64fa4301919127621a7424b80f317ae1ccc1218bdb06621b945c3407180d200e4051877d1f124fa401981370a2214a4573840908e619dc23587bd008616b400d84330c063b948c8858f0d3a125c0ec860d17ae020479681dd0a7e1bac94c8633023d01a600d8035a9d2004200dc01b00d201c404481d9006a00cc28582db0bfa076c10181a70136092c81c802a8137142c0198043016609f494c4089806610bc285811922824a04021813727921cfc7948f55170101c606882da80d3006c03481d9006a00cc0be842f0a16017c940860d0112010c09b93c900e23ca41c38103020a057c06783c1014a41b433e82e90eea4bcc8a0861f0f3211d40d780b325321cd434685e101620dca044c035013e0222034c01b006a00cc285859100d21d442fa869d00e205247cf40718066142c3a886cf085e21b40f78043026e50cc05940698b22173400d80350b5a00cc0be842f0a1610cc02f80710d3a4bcc8a084c107ba11d4240815f0136010c09b93c92502310496385f30c22029433b877d0eea413c7c487990b660c3c0e1811f288601a410293d51dd2033c1228fa501630bbc06a409b831200aa038c035013e00cc0be843323ea21543bf9243104100d6184823905b60c240198ef1019601340ec84330a1610bc7e2818706c605f40d784c1006a2974019818709823bc40658239054a417436a864d0cb208c4015830f043608445788b0f151a2cec59b8b1d16960d4418a8a24806b00ac11c823b06660e2c187821b04222c5c57884eb151900ce04d801b006641040588033006a0464305860d005602ac05c82db0496141403892bd02964cfc02e83cd08460cb44ac890d023502c614a8033006a0464305860d00560b6c12582470672104c0d3857d020100d60558033006a08e41848295017205942d08285298a091a01ac295016218340198509006a3cfc93985210612401c3be8f8905b63ad40ec4035806617cc058860d006a1b2c8b0830912ca04a201ac2dd03321b2c8b08309007e00d4944822f037902c606d8295006603dc09180b101de1a8c3659161061204a6a6282fc8247048c16e40b1816200cc1fd88010efe1b2c8ea830881ef02c42f982db048e18f429483d510f903be07b8529033d036e14a82db260e102401986cb061215f412540b182be05bc3b983088067036c123816d006603bc058829508ee0c248858129025d00ce01980ef0162036c0b6813104c20f2411c829b02d2032c834802a82d308e414d8405054e1a8c11c829b0c0208e414d823128060952098c14b08ee08e409880cb0ee64c840af838305b104c611c802b20d20b6a019c0db0066091c07780b104720c240b6847702520a52019c0ef016204c418491bf29d200ac0b48033079e05fc0bc816c82ff0f3c019829b0c06211a0bcc4130496258416d416981b6091a098c0ef01b60a54123910b025f14a416d41238d46067a077c09b003502c606d809b02da048c14b80ef041a07440b4830901620b240c5412382da036c0bc8295048e004423b817f061246fc06587732642057c09882d9024601341e482fc824704bc2988231024505fe0b782db036a07620bcc16d01b60a5412382390612104c0bf40db82da026c00d80db02f200440f4814a82f3036c0bc802b02964c1c20491bf061253a40c2417982f253a4124824d00a6412c2048184849b092404d8077013e4af41e280cd07e63abc2f1806684930c2411c82db29d20c2499f87b7081214845b9824a82f3052c06dc09b01b6006a080c2350611036e08080db29d210240bc8185849611dc27c91ef052905e6a74840906121edc125852104722dcc16d410181b60404127830882d308e40e881790605040608080990136006c14a81d905b611dc3e1410182d20eb404d853b020210240bfc477052a47bc27c934d04950406080820c82d3026c023805300560044080c10103b1036e04d930701b600ac00881d12096014c080d4570201036e14a809b29d20ea499f83090a420ecc2af801b04960b6c0b78952815f5434422409b81364c0c0b4409b848e) (ReplayFast.packedGroup 6 0x14847db8b6d0efa1ef408b8c851912389c6f68209259a3a9495d8eed024e04940dc834f041d045e00b8521000617cc7db877d1f1216e434e87bd00ee00f410d811907da53a4108827306ea045c38e87170cea2d040ba864f0d1d045e00894e90866396c72a8def29aa12d401b403d8022026c04f80170a42014c82d904b007a39445b680611ca500f6029904b0812026c21980170a4200f46f58de916da2dcc076cded29d237ba01ec053000617cc04d803d1cae12dc293403d8022014c825840900be01dc219811900060fb416381ad0c5e005c29a853d039217cc04d847723de13e40768e5f29d2434c72488db007903b67db877b1db2412c204816f26121de43c687750f321df47c4802d002e148425b85b30d52163c188848f006e42849f280d325aa066c78580ed0596362a001c09b002e148494083ef0a22000c029904b019a251c7db877d1f12434c485400387de13dc940809b0866005c29080031bd6394472b8e2502de401c23b8209259a1284933400387de144427b9281013610cc04f80170a423edc5b6877d1f121ec40018e5b1caa37bc714847704124b3497180068007004494080170a42425c0018e52813701dc04f80170126084408b90410135045e2e2801681374d3400b80650abe1a4c94b843300be4a0404d83ef022e22cc21188ff08b62d4208bc18f0f2e2a1c547856b1521019600880170a6e10cc02f93532916494c2258117115a43c40c7879700ca182ca90845b1525046600883f3250a0fc400b811908aa412c00a80c1017e536408e948b08a610043e5411980224a14951805107e6005c92985c50022184412e8118823f38947148ddf1c42388c0b78b6882371a8c9cf86e1139d046678f8115a54a004207fce5313f23912040c08101fe29bc38e8a5a81ff1c0c3888a5881ef40a400840ef802201b44804087855a2b8a028c0110d8a09bc061404b85820af40d8403b8b4615ba00bc0111e7e00ac02f84330f6e40fc1d683a91d66005421884230856005c2e694e9009623f4028915f2082141401d8381058e086c0c787971fe242dc28f8f170bc2154c0629133058a090c183822d010e08441928a9515162a0454b8a7f151a2a1438186490d0247349708891051220d456a405180220ea4215801700961edc030404b8022005c1d4842b075a00543059521208203340258050802f00441d68015075210cc02f8f3f01ee005c9a680ff07da0b1c873831101de4eac34940ef802e4d34077810d846e0e1a077c01100be0ea400b8f3f086603dc07f83ed058e439c188903f0be64d342158431075a005475987b701de063c0a69345018a524c1228f1723d604346ae8fa31c5104362e3810081df017c1d480171e7e10cc07b80ff07da0b1c8738311269a10ac2118431075a0054759903f0f6e043408a80ef03fa115c23282a123d63d7c15782ad05561574a4990b7268a07c434b833503620c341a58a74821b0ea400b843308561edc0868115846e0372086c01701fe40fc79f802b269a0844219821b01de043415089f2821b2a042e38141046e38da07fd03f1e7e086c1f783a908c247f200bc3a9002e0fbc23091fd207e3cfc10d40f3802202f408e84e700ea08b200bc011075210ac21987b701e6063c79f80f707da0b1c02f85ab002e108c21883ad002a3acc81f802b0436184407f874d08ae119415091eb0e661cfc077810d0d2e405c186834b017a29d2086c6370922441c261855d03da084454b83530cca2a245228a951502043416892d904ea3c7207fd03f1e7e086c1d4842b08661edc079818f002e27ca079c01107523cfc21980f707da0b1c02f85ab0862108c7fb801708560eb400a8eb3207e1edc0798329091e03fc0ff8257022a1bec22c8457043618442ae872502320dfc0ca89f282331d54176834528a9045600892531e2d040635a81010e2a1c243918ba682030404388871d17ed04065d18703174903fe00891e50189005e1d4842b08661edc06e879702be3cfc07b83ed058e108c21883ad002a005c759805f01e6004407f80c5202e1a5c0a994210c6d03fe00880bd257103de00883a907e2033423083f3075a0054060903f1e7e086c35c40f3886219a42d540ef875240fc79f802b155a03bc55c8465148e01e410d8a8481df2ab42bd8ab2808f0044023806301924c1c1f88463011d036e9c2801081ab0bd46ad40d1855e44b2066d4ef0021032e008848b034a455c0ae8b1481731d5c05c8bcd0e0e2f2205cc7010e262f2a059c6db0dd202cc38e8715173902ce3748b9f0e462fc2058c011055e0aec0d085de814b277446689d88147004403581a1017d026e649800518f62fbc64540938a76086a038c1470056084400882310472031c038838b028e086c044d51f13fd02166a68d5b1aa24a746a9408194ce29943828a5480e3546478040698022031c08a404d8986124c1a38033002211fc2808fb300be0134063817a809b0044a59802b23e201346ac90d31c91013600894b300560cbc2c7917a807f00448f88e48806b53f4008403380660fe4008825b006a182c52e8237170a1b142644035802200d401f92430ef21fec064802b1dc2395a01fc093002100d600881671aad00ce727801b1aaa00448f88e4521a600ac06492848037059c008c03500e200fc008830900d202241254011803600440198433009a)) (q (ReplayFast.packedGroup 6 0x8cc3318e1a81574a040cf8307047206ac30780ab0be6084492184cb0efa1ef47c88273048a0dec1518fe502ba39320d6d28101560bcc18841ab82fe069e285819e81a35134068802b012a011430a41a58422022a0d1c2110d91039e2a180e682ff000c0268d50829707dc0c240f383a631f2042c6030bfa181c2f985050a22398472f8c931caa05942cd8eaf1aba019c86990f90142485c87a8e4d1c5237bc2048521000e045c228814b010a03cc223405584223e447d5824500aa026a0bcc127071103fe093817881ab1a343088355037500ee2cd860b0076546a042c59b044e08f413c405d8c1602f2026c0d51ab2017402680030466021206ac05d009a000c06a405d809a354c02e90691ab101760268d53079600cc305859b1aae0f8402e8233010635342f68ed30a960eea073c5a1045a08dc0ae404d879e084402682330d163532026cd590c0605fc2a5812280671414019804d01ce3532026c23300663564834811d1aa500ce019811d11ea042a019c04d07de00cc07f811d0217490c3bc876f079e068a07fd2430ef21dbc305903d021500ce2618033023a03fa0d1c857207a3922049c06d0126014a0c1c0ef030904d616082b100ee3102046c135030602320d0c06300ce061c022809100c1067e03383f0833b07ec17481848337296403c8b228187030c2f1812283333cec1c380dd032a2afc5568bbd11b9062602388a2830f018c03380528013018c021800900a504f6031804300c2014c048c091103600aa03bc0770279061603b821c811f01dc10b402b811e00aa048c09100550236046802a812b02540154135826a00aa0c1c215005504de09b802a827704ec0154041808200aa021c0430055019e033802a808b0114015406380c600aa079c281037d02d605a819481b30f7407940d781b2035a008c0110d2506060418fc882ff084442440b1856e02c20bec72b11e5032e0658f4e811f018c047409180c60242046c063011905ee049942882b70c940ad417985c20e220b8c019051d035e00e80d702910046039801082df136c271834d00c903ae075832882db051c308407181ee014a034c06900e103ae02380eb045601920b5c16b0e3a1c8c576416b82d627945768add0e420fb4575416b8e361c5c57489e307da2b6a084c1950326013c262408b811619d2008c109002105a60fc801082cf06dc008416584fe00420b1c1f3002102d605a801082bb1ebc008415ba1c600420abc7490021054e3a98010829f1344008414b8dce00420a4c5550021051e16a80108283110c0084133a09a0042098c745002104be8118010825b327400841298bbe0042093c41f00210496a6f80108227044c0084123a9160042090d48f0021047e0a78010823b47c40084119a84a004208bd253002103b67c6801081d73efc00840e9a0a20042066c121002103264438010818f3ec400840c5a3a20042061d1c9002103068f38010817f097400840bd9f8e004205dd037002102be7e580108153068c008409b818a0042036c06d002101ae0358010812f097c008409384a60042041c25b002101be12b801080cf0324008406380c60042032c0c30021018605f801080a703040084047834a004201fc1ab002100f605d8010805f02f40084017818e0042003c06f0021000e00880470056000c08c80c7183a307c00b800729d200bc6ac8093063a01942af402f8022011c01580030232031c0038c1d183e16b4017805305ae06b4825838100c100be0088119018e011c0158003000e53a46ae8d4d005e47c40ce8d531aaa0174054402f802216b400394e90232031c023801704b6019c285842b2096079c04b80192a1a0802003c0110232031c023802b0006356c00b84331a7600bc01e80071aaa416c940842b1a9a08243088ec31aa6522c0578082807b0044023802b0006046406384331a7600bc6ad8c1d183e005c7b480930a6e529c10889091d8601946a940078022011c01580030232031c2198d3b005e356c60e8017000e14441f782111d86354ca45925323e2112c228929f0a2e53644228887057254340d888db23ca196c29e816a800f0044023802b000604640638d591ab6005c2908d5d281a212c401800700a6412c308827b019a0fba003c0110232031c023802b0006356c00b85211ab23574a06884f0f5a17e42198d3b1a9a082400380eb1aae18448204003802e1484219809b000606747db877d1f1200fc01e8deb1bce2c4c84b80ec807f00440018fb70efa3e2403b84330a0a0b1c82085f323e2017c00b8521007e16cc2c78311090e122448690d31c3d00fe04d803f000500f6001809b007a00fe869803e807b00441048003208217cc0ce91f1002e14847db8b6d03ca3bb43be8f890f7a16e495d811d0d46251a001c03d000617cc04d8433002e148408b8fb70efa3e243de80e916da425c9d8811f01da0824776811d257503b621980ec823f005c29084330136000c2f9803d022e03a45b68493023e53a4713411d869e4b34752812703720df410f825081d33edc3be87b10f7a320463e8deb1cae38940b7847704124b347528eed2576001c093812503720d3c14380e90f52499c3f784f906f9045e008803d000617cc04d8433005a045c6f58e511cae3894a6a842b041200dc0b0904b1d32029c00a81970efa18ec0624117807a000c2f98433002e) (ReplayFast.packedGroup 6 0x1bf4196804b00ca53248ab80c7003e08fc308404b80260044033808b009601a4279403f80de004c00880670dfa00fc0388065034901c603780130b4e00440338311042213a4045406f8dfa01bc03881af0106169c37e801118b2004c033808b00960d0c03c808105d604c4054811100ea05ea038c6fd002201bc62c801300ce1be40d2406f8dfa0ae4155806f013602a400880670dfa01c4091801301260692054c0350136017c08a83431ebe188430e861f0922055c2ad409b835e1a4a049c2b900e6004e00880670dfa0fb4794846108ce14140d880130d260b9462c8f5715b20d84551809b0c9e44941088092814b053c07d809a812700d400e8011002e019c37e92c302ba05543cb8321152e1c0454a401380220fb403386fd0a0a119c349801280e7004403386fd154615743278211012601cc5a68b550aca2cca049cb3d1676159459440738dfa2a8c3278703021e2d5c2b28b4e80e30aac15c873b0ab101a603c845f0101012e0348b8f00962e42034c069175e1c445e640698e0a0be2009c06900e201cc3828013178d01ce5358bc500f22d6a038c71b04d21c3c5b1406980220fb4033806900e21d64380819a80e32e3c3808b9080d3400c52b8079163d01960ba80730de9014e94280d080a30844024c7310d8d004601a801100ca3be402980fd01ea1bf4942805101ae059411a8f47070e01241188a01039d014e01a801107e21bf4942805100ca035c0b282351e8e0e1c02481cf08ce11840824011806a019437e80110176036494280d700a6044c2338465026e0fdc32682cd066e171c0d48107002a0522029c3f300ca037c00886fd0176036494280d7000617cc06d817f00d204dc2308f2900ca035c06f8103020a057c00a8e9f00a61df41228ee280d300d42f9869d0c9a0b3419b85c70352029490590a504b22f7c96740118dfa004401a806500be1bf403482a50e5e1ab428282cd066e171c06b815901ca041c0818015022604e4038406980ca037c02f86fd0cc2073c0938087018a03fc89080930d91019605a86fd00a201a403286fd039e05e407f82e3012a019403486fd039e03fc0d1409380f2067a034c03500ca01a411a86fd0cd602ec06180d3017e042c198818f012602a40378372812700d411a818f0146017c04982c281a700d437e80bb00ca01a411a879702be0bec794834a81870ba437e80bb016a01940348235017e030c11b86fd02d21842061c181030502fe37e80b500a102ee1728178816b00d40328069046a1bf428280b501761e5c0d389df02f20b9407c4065806a01a411a86fd067e0d24032850501761e5c4ed89df0e221c8c4f389e301a605f2032c035066a1bf40348235067e01941f985c702560d2438580bf02d2058205fc035046a1e5c05183350b8e1b4c30f80e5025625747ac818b017e030c2ad8bb708a605b20c5c5c70c2105b60c5846e80d300d437e80691e8e0fca034c0350dfa05b40d6806900a106b601a816d0dfa0e1c06e819500a2069e282872682db00d437e838702da03740ca810a82db1bf41f9823902d9062e08982e700ed060e1ef8a0504d228820c0c3df0e361c045114177806a2de4718416f800600cc720415d803a00545004159806a186c31286d280cb4a3433f8064826f04dc5118a210e06286209bc13714861c7451a41378e0a1c44519410b93ce276c38289e481df00d40af82ce81bf04dc021802a81b703bc02f866b05d2060c0d0821881b31bf4008c051002205bc37883f502ee1794274806481a700440b7949a816b00d405a40c9800e06747959124818b0ac415e838881570844120408996ba2cfc388832680971c0c5c440358156012c01a86fd0c224a02025c01b034e00d437e85a7065e06bc0258419035a142c08a8101033a0692025c3430902036c02f804b02c6071c360404b806a1bf42d3832f0686120c28580ab03021b540ae864d088900d600180350096005c925404b8156069c02692430ef21fec0258ee11cbd012ea7480ab034e013492187790ede00cc02f808918fa320472e8e570bfa042c1e7818b1f221c7c003924b022e4a7c02a8deb048a549422580d90a1a012a044c1a72632013201ac035034e31ac72180c502fe434c06f8e38806b390c0d380ab011200d421787811c7e05fc40f85470422180c8698ee91c720914940811d0246032430688bf060a51847d34089834e02ac0448e3f006e378c478817f01a6084430190d31f6e3ba471c8775048a04743cc80c90d0e38f2044c1a70156005c11882110716326c04440dfa502037c30681588097013c0e084470052026c0258808836302f40d7c6c51e3602ba0d6c3871556056c5a9801f025d06ae188909f1f4d067e07f821113a90636022851c82c3019c09ac61107e502ae285819f01562f943358629068e04d4217925481570d1c11c81ab2502182c2f981ad0c1e067c34980ab02be12bc0b091d50efa1de43de87fb0466326c108827306ea022c8578e2882c3000c940860f033e02ac0af8161035a12bc30583470d26121411c818d1c8608f41088c9b067a022a0b0c239035607ac7218e2b1d3e08442c340aba502000c05581611bc610bc2e384c082c3067c940860b047206ac1a381ad090a183c34980ab01c605840018e411c8638f44fc86e1042238e454b80071936078438640ab8156067c11c81ab046e))) (q (q (ReplayFast.packedGroup 6 0x4e003806300be061c03083f30c1e324c0098d5c8023001c71b801100ce0054a999276802b00d400a8d4f00ce018c0308187000638ac7178c6318c204f404880dd1bc20114209952b1c350056033806300c2061c6318c61002701040484011800638ac0098011047238cc09293fb1c69004600180111c55004e0018e2b002e00466a792430ef21feca988007269a38da003c01d006a004c37e8007066a429c799801100ce00640168003013e1a74707837b079e00cc71881771c5e43e423b9271002a386a00ec035000e004c37e83350dae19347a18607070e00743578b8a803b00d400986fd1e8e001a00cc01100ce005c0bf4015806a057c81080dd009e4032009c22f0032004c02e80350dfa000c00394c7002a012464d82110692547c54640198026020c00a8049000e326c00e833f0031007600986fd000e0c4c052801f02c500661a486e2802b00d402f80030026001c37e815f068a0ccc01880190686166c35f86cd242a00541ff835b0c6e007401180a500ae118c1694023806a004c0038333006200640018343002a0ffc2cd835b0d9a485402f86bf0c6e00742e4815f0dfa4a342f480cd292648f40118170803b00d42cd815f002201245c285eb005e15449808c9b042200ec303850500c9005601a8031002600641a19215000e1724366859b06660d14008801700be000c0248015003a2e1462a8097007a1fd464d82110c0e0f3c597403d82be017c105401d806a0d0c0af80070dfa029494685e906b222bc3cb94072925005601a815f002e007400a803d02aa248a00cc0350062001c199834502be004400b805f00261bf44ae803f02c6020c05e8023003e006434d80a5020e03ba018c035000e0ccc1a286fd0022057c00b805f0006004c024830707da182c07281591936058c2d3817b015e501c3fa8797027e03a410883cf058a2ca4593864b1619004e00880670422001c02880130062012c303806d0022005c001817f00d21b8471386631c8101b62e38b5c80d3004400b817f0006388c71e84cb1dda391c12280e702450196044800680a300d437e86110006001ca63801323fa00d437e80070c9a23f2025c11d0022005c001817f02de00cc4fc8e38807f00d400386fd117100c600386fd0d12455ca648fe5006a004433680070dfa3d3c58a82bb05660aac0638017002a007434494c90c8a032c0098345069200c44ae817d0d36041c03b879704c613dc23940318d9a17041d8401399360122003c6fd000e021c1c3801305c20124117808e800f00440338007002e000c009820502fe3edc3bc876f006238e41e69054806300fc0088067002e05fc0038fb70eea02640188013040a00cc2658e47009601a40ce81151c96046c11b8e48809700440338017002600cc37e806c807f00d40088067000e005c0018013040a05fc72284cb1c75001e008806700261bf4003803f00d2012c0a7817500a2059c059404b8d26031c032403f833a048a018c0350062004c10280110006019c00b81932042012c01f8e0f02d605fc0ce84cb06f6048c716403f8022019c00986fd15622aec38a8ab9258a06745598ab50aca00fa025c505009600441f680710dfa026c01a801107da00c400b90210326019c001801300d2118423381df020601cc1bd8e0f00de0132039c0350062004400b902103261bf405b8abb0e022af2037c0351d3e1dec76c86fd0101012e00883ed046601c2018c03500de00c400980110dfa000c033801707da01c403c803d005e012c034807508b61184233811700e6447c06e81990126022c0d54093802601a437e92c518b9022e01a80690ca61bf474f82290ef60c3476c80819c6606cc717407980de004437e806700be004c03680690cd60ba40a58185057204a203ac0310dfa01bc008806700d2118422d88ff00260674962866b07da01c402f87c507ba4e3c9a24073806a065408481d7088d01c6008806700261bf4038817505720aac04740718022005c00986fd00d24b14411406f8a0a00c601a80310282004437e801703960622018c0310026004437e806700db05d4035c2b905560612018c01300221bf4080866b05d219f4310865100ce06740a58c9b030a048c058806d03ea114c223925f08d5004e00880670062004c008821100d601bc5af87230e422d0c1f68b5a80df004438b871b0e3a256c5ac406b802600445908b230e261c5458f83ed163501a6008810107da144a018c031208201a2028c4df022d00c6008803100920fb437e83870026014437e836700d60192034c0690dfa0432034c0310dfa0e1c034806b825e007c0ad406980d218142ff8e5c80d31bf4308804900261bf49ca80aa8093019c0084031802200bc0c3801100920fb40098049009600c43038240806301240258013006201e405c403180961bf47ab82e3002200bc01882651496293437f8a4e80971bf427186c48093084437e83650026012407d83110b4e019201fcacb155a1c74560401380261bf4037811d007e021c172873718b23d5c1b080af00e500fe037811d00be000c335803f00d2169c041812f00d601b4038860b0622012c1a0880f0de21f34099838b0cf2258a038c03500d200fc097806b015e020c2d3801100ce01bc08e801700be19ac37e85ed02a63cac09982eb05be032441182fb06621b8c02b812c80d3004c1f7803f00de) (ReplayFast.packedGroup 5 0x18c030805f000600046358e3f012204f40228de306ae387404192bf1c81000601a801300ce018c030818700be00046418e51012204f4022840b1bd5000600380350026019c0318061030e017c001801500320114048866f0c36189c3358c93000a31dc29f8001067618346454019806a019c02f8e2118be04f42058dde802b004c01c838d0132061c033806300be14c404180152216006475a884b10aa4e7c3bf80a70616046463d813d1bd10066033805f191604f46f64015806a002c7294013806a003c11a806700c601840c3805f0006307c6aa8d510026024409e8d59008a34ec6a6841305e2020c6ad40118c1e49da007c035000e0054008801900360084007817f24861df47c480330046395473086932946397c00f83228047144400c400f847208c40078029005e00d4003802328463952017c0071cc2142472c4029800e397c2848e568047001c00b84f72946214476c84f5006e03ac2888e5a801f00d4003838d0a2239547308e5f1c5211dc1f393970412003c9b54021800e006400185111c85006e00c84f700221444282801b006a001c72a8e5b08ee357414c8e5f0c1606c200cc015002200640108035000e000c7218e550672548472f4021806a001c00a80030032390c72a801100420ce472f4021806a001c73080031c860e3472a82391aba00cc92180991cb61a4c3ba913b0b1e0c4400fc007006a35740018e431caa490c3bc876f0eea02641c680331cb644ec0b983cf0bfa42fc02a85d128ca2b3200cc01106f20ddc00a83ef006a000c008860f0c1a006400f8e511c764fec729401f8022007c0018e3f1c821aaca51821110aa1dfc7db817f0462326c1c5826a8033183430780030d3a006401a8e511c76075472940198006007c71f8e41294621543bf8fb7003205fa00fc3cf067231f46408211003205fc05081730042099c04e4019802e0fc200ac01100c6005400180670032007c07680230052320c6358c8b007220fa014c067013e061c02f82430086018c046811e8047019c0318011002a006404f8061030e090c1128221008a0634014831102a2038200fc03500ce018c00f4019806a019c0318019003f002c0768e528033019c02f801f0032320c09e8dea8033007c033806300c2065c0c380030046010411880ad00320074004822502be00dc06780d7062211e40a184dd0f420fd47c4951f12bd008e03380df1a75007e071801d1ab2000c6a88c1f00be22940d08d4c803b00d40338041015a064400cc06700c601840c38041015a08940a68310802b019c0088035000e018c001805f030e01841f9860f19263954721813d012237bc02285c31c51)) (q (ReplayFast.packedGroup 4 0x43e400d801f022e009c1e780150e3e004c29085f30aea0fbc22d91fd005a01ac11e8fd8803f00540138c01079e43e4119801e804f013411c801480030004013403180be0242005c035001500be02f80f6800f001c6ae402d80022e32014c007006a3a3a001c035000610f2011c003000e390a010c0071bdd007e0038e6a8037001c7144019800e324a00ac0190002005472e85fd205d006600394e91cbd005600a8017802e4a8c00b814702690056001804d1add004e000902e801f019c06f400d806a019c1fb81870006025430a82e901aa11cc09181c4800b00d402f80030a22068430d8629087a0092000c00f0002001411a817e800b00040078005006a001c0018e3b1f6e1de43b7877d1f121dd46328c691c860264183934d1c7e004c08e8e3d0c0600543068e41273e16448fa8393001a0e4428386a100f5005600380032696390a009c00321a638e2002c001000a001c92187790ede1df43b1802d001e0c1c9fd83cf042242fc03f85fd01e6485c03e834f05a201641be87ef10ee05149c94005806a000492187790ff61dbc3be8763005a003c77083cf042242bc38f90d300fe485c03e852305a2016402d80051ca208f47104005800e00d410883cf0d2a4c147a087911086153c2c685f3010a0fba000c00f046e00d4009818700ce) (q (ReplayFast.packedGroup 3 0x1e30d8000800b00540124001802e0044000802e8007003c0014001800a000409d4005800a0004005801300120054007800c800b003c0008005000d005628880068023004400a80a280270044023801e802300540138001002e014c00f400f8002003a005c0150022001a004c013002a03b2003c007003600040228018800f005c0418009000e000400c8043003a00040058028803b008ca2380208033005c00f8001002a00640184009802a000411a8041003a030401580f10011009e00980150241007e009801500c1005e0008186802b0004033401380c6000600985ad002e00040bf4013802a4d3401183cf004e) (ReplayFast.packedGroup 0 0x240038003000a0002004c6290001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31722 : (runProg 6 (evenMask 217) (s31722,get4 s31722 0) p31722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4705 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h52 h80 h85 h86 h88 h100 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z4794 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2102 121),Z5958,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u52 Z2870 52),Z7281,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3868,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5075,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6339 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3106 57),Z7756,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z507,Z4220,Z507,Z507⟩,⟨(R u85 Z1487 85),Z5301,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u104 Z2463 104),(R (R Z6787 u16 16) u80 80),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3266⟩,⟨⟨Z706,(R Z4585 u100 100),Z706,Z706⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5616 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u52 Z2664 52),Z7043,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u85 Z1069 85) 86),(R Z4857 u8 8),(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨(R u108 Z2144 108),Z6046,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2933 121),(R (R Z7405 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z3980 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨(R Z2351 u38 38),Z6494,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3166⟩,⟨⟨Z560,Z4304,Z560,Z560⟩,⟨(R Z1526 u22 22),Z5370,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2541,Z6850,Z2541,Z2541⟩,Z3282⟩,⟨⟨Z761,Z4644,Z761,Z761⟩,⟨(R Z1733 u38 38),Z5749,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7080 u16 16) u80 80),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1141 86),(R Z4902 u8 8),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2181,Z6158,Z2181,Z2181⟩,⟨(R u57 Z2950 57),(R (R Z7451 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4044 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u91 Z1392 91),(R Z5150 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2381 u102 102),Z6704,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3194⟩,⟨⟨Z621,Z4456,Z621,Z621⟩,⟨Z1542,Z5400,Z1542,Z1542⟩,⟨(R Z2589 u116 116),Z6911,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3302⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4705,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5782 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u86 Z2788 86),Z7140,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3824,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),(R Z5020 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2261 108),(R (R Z6306 u16 16) u80 80),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2998,(R (R Z7488 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,⟨(R u91 Z1425 91),Z5179,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,Z6750,Z2415,Z2415⟩,Z3219⟩,⟨⟨Z676,Z4528,Z676,Z676⟩,⟨(R u91 Z1580 91),Z5416,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2648 52),Z6953,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3322⟩,⟨⟨(R u86 Z921 86),(R Z4763 u8 8),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u37 Z1969 37),Z5850,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,(R (R Z7191 u16 16) u80 80),Z2837,Z2837⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1001 24),(R (R Z4816 u8 8) u100 100),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2117,(R (R Z5972 u16 16) u80 80),Z2117,Z2117⟩,⟨Z2887,(R (R Z7298 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z181,Z3876,Z181,Z181⟩,⟨Z1329,Z5080,Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R (R Z6343 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),Z7788,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z511,Z4240,Z511,Z511⟩,⟨Z1501,Z5340,Z1501,Z1501⟩,⟨(R u104 Z2469 104),(R (R Z6792 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3270⟩,⟨⟨Z716,Z4596,Z716,Z716⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5710 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u52 Z2669 52),Z7052,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3724,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u86 (R u85 Z1077 85) 86),(R (R Z4866 u8 8) u100 100),(R u86 (R u85 Z1077 85) 86),(R u86 (R u85 Z1077 85) 86)⟩,⟨Z2152,Z6090,Z2152,Z2152⟩,⟨(R u121 Z2937 121),(R (R Z7410 u16 16) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4000 u8 8),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u91 Z1378 91),Z5132,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2356,Z6534,Z2356,Z2356⟩,Z3175⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4384 u100 100),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1530,(R Z5375 u100 100),Z1530,Z1530⟩,⟨(R u52 Z2553 52),Z6869,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3288⟩,⟨⟨Z768,Z4660,Z768,Z768⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5757 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7092,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1155 24),Z4917,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 Z2197 108),(R (R Z6175 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2955 57),(R (R Z7458 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u104 Z386 104),Z4072,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u27 Z1396 27),(R Z5154 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,Z6717,Z2392,Z2392⟩,Z3200⟩,⟨⟨Z644,Z4472,Z644,Z644⟩,⟨(R u86 Z1546 86),Z5404,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2593 u116 116),Z6922,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3306⟩,⟨⟨Z883,Z4720,Z883,Z883⟩,⟨(R u52 Z1821 52),(R Z5786 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u86 Z2797 86),Z7160,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1219 24),Z5051,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z6311 u16 16) u80 80),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7533,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z475,Z4156,Z475,Z475⟩,⟨(R u91 Z1429 91),Z5187,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,Z6758,Z2424,Z2424⟩,Z3240⟩,⟨⟨Z680,Z4544,Z680,Z680⟩,⟨(R u91 Z1591 91),(R Z5546 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2652 52),Z6992,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3341⟩,⟨⟨(R u86 Z927 86),(R Z4776 u8 8),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u37 Z1973 37),Z5854,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2850,(R (R Z7197 u16 16) u80 80),Z2850,Z2850⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R Z4838 u8 8),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨Z2134,Z6005,Z2134,Z2134⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7305 u16 16) u80 80),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z190 u100 100),Z3882,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1347,Z5084,Z1347,Z1347⟩,⟨Z2325,(R (R Z6347 u16 16) u80 80),Z2325,Z2325⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z544 91),Z4272,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1507,Z5347,Z1507,Z1507⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6803,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3274⟩,⟨⟨(R Z720 u80 80),Z4612,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5716 u100 100),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2703 37),Z7063,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3747,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 (R u85 Z1127 85) 86),(R Z4886 u8 8),(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u108 Z2157 108),(R (R Z6111 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2941 121),(R (R Z7439 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z317,(R Z4016 u8 8),Z317,Z317⟩,⟨(R u91 Z1382 91),Z5141,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,Z6580,Z2367,Z2367⟩,Z3182⟩,⟨⟨(R u108 Z595 108),Z4408,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u86 Z1534 86),(R Z5379 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2560,Z6875,Z2560,Z2560⟩,Z3294⟩,⟨⟨(R Z773 u80 80),Z4676,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5773 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2774 u38 38),Z7119,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1174 u21 21),Z4980,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2205 108),Z6226,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2975 121),(R (R Z7476 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4096,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1400 27),Z5163,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,Z3204⟩,⟨⟨Z657,Z4488,Z657,Z657⟩,⟨(R u27 Z1559 27),Z5408,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2632,(R (R Z6936 u16 16) u80 80),Z2632,Z2632⟩,Z3310⟩,⟨⟨(R Z906 u22 22),Z4732,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5803,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2821,Z7170,Z2821,Z2821⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5057,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z6325 u16 16) u80 80),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7688,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z486,Z4172,Z486,Z486⟩,⟨(R Z1469 u21 21),Z5202,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2432 u103 103),(R (R Z6764 u16 16) u80 80),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3257⟩,⟨⟨Z690,(R Z4560 u100 100),Z690,Z690⟩,⟨(R u91 Z1598 91),Z5572,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2656 52),Z6999,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3357⟩,⟨⟨(R u27 Z945 27),(R Z4782 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104),Z5869,(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104)⟩,⟨(R Z2858 u103 103),Z7205,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4852 u8 8),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z2138 u44 44),Z6026,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2929 57),Z7367,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3887,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1353,Z5104,Z1353,Z1353⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z554 91),Z4288,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1516,Z5361,Z1516,Z1516⟩,⟨(R u121 Z2523 121),Z6842,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3278⟩,⟨⟨Z739,Z4628,Z739,Z739⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5737,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2722 u21 21),(R (R Z7073 u16 16) u80 80),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 (R u85 Z1131 85) 86),(R Z4898 u8 8),(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨Z2161,Z6134,Z2161,Z2161⟩,⟨Z2946,(R (R Z7444 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z326,(R Z4032 u8 8),Z326,Z326⟩,⟨(R u91 Z1387 91),Z5145,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2376 u102 102),Z6662,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3187⟩,⟨⟨(R u108 Z607 108),(R Z4432 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1538,Z5386,Z1538,Z1538⟩,⟨Z2585,Z6901,Z2585,Z2585⟩,Z3298⟩,⟨⟨(R u1 Z833 1),Z4692,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1787,(R Z5777 u100 100),Z1787,Z1787⟩,⟨(R (R Z2779 u22 22) u38 38),Z7134,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1189 85),Z5010,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2253 108),(R (R Z6236 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2979 121),(R (R Z7481 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1421 91),Z5174,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2408,Z6730,Z2408,Z2408⟩,Z3208⟩,⟨⟨(R Z668 u69 69),Z4512,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1566 27),Z5412,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2642 u116 116),(R (R Z6943 u16 16) u80 80),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3315⟩,⟨⟨Z913,(R Z4752 u8 8),Z913,Z913⟩,⟨(R u101 Z1898 101),Z5841,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2830,Z7177,Z2830,Z2830⟩,Z3591⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5067,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z6330 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3094 108),Z7699,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z499,Z4188,Z499,Z499⟩,⟨Z1476,(R Z5275 u100 100),Z1476,Z1476⟩,⟨Z2438,(R (R Z6779 u16 16) u80 80),Z2438,Z2438⟩,Z3262⟩,⟨⟨Z702,(R Z4572 u100 100),Z702,Z702⟩,⟨(R u24 Z1617 24),Z5600,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u52 Z2660 52),Z7024,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3375⟩,⟨⟨(R u91 Z970 91),(R Z4788 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u57 Z2067 57),Z5953,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u24 Z2863 24),Z7251,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z985,(R Z4796 u8 8),Z985,Z985⟩,⟨(R u121 Z2106 121),(R (R Z5969 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 (R u24 Z2872 24) 52),(R (R Z7293 u16 16) u80 80),(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨Z172,Z3873,Z172,Z172⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5076,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6340 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3110 57),Z7757,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z508,Z4224,Z508,Z508⟩,⟨(R u85 Z1493 85),Z5302,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2464,(R (R Z6788 u16 16) u80 80),Z2464,Z2464⟩,Z3267⟩,⟨⟨Z707,(R Z4587 u100 100),Z707,Z707⟩,⟨(R Z1654 u88 88),Z5621,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2665 52),Z7044,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 (R u85 Z1070 85) 86),(R Z4858 u8 8),(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u108 Z2145 108),Z6062,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2934 121),(R (R Z7406 u16 16) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z3984 u8 8),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1358,Z5121,Z1358,Z1358⟩,⟨(R Z2353 u38 38),Z6498,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3172⟩,⟨⟨Z565,Z4308,Z565,Z565⟩,⟨Z1527,Z5371,Z1527,Z1527⟩,⟨(R u52 Z2544 52),Z6851,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3283⟩,⟨⟨Z764,Z4648,Z764,Z764⟩,⟨(R Z1734 u38 38),Z5750,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7081 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u86 Z1147 86) u88 88),(R Z4903 u8 8),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨(R Z2193 u44 44),Z6162,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2951 57),(R (R Z7452 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4048 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u91 Z1393 91),(R Z5151 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z6714,Z2382,Z2382⟩,Z3195⟩,⟨⟨Z640,Z4460,Z640,Z640⟩,⟨(R u86 Z1543 86),Z5401,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2590 u116 116),Z6915,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3303⟩,⟨⟨(R u65 Z866 65),Z4708,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5783 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2790,Z7142,Z2790,Z2790⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1206 24),Z5025,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2262 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7512,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,⟨(R u91 Z1426 91),Z5180,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,Z6753,Z2418,Z2418⟩,Z3232⟩,⟨⟨Z677,Z4532,Z677,Z677⟩,⟨(R u91 Z1584 91),Z5417,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2649 52),Z6982,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3326⟩,⟨⟨(R u86 Z922 86),(R Z4765 u8 8),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u37 Z1970 37),Z5851,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,(R (R Z7192 u16 16) u80 80),Z2839,Z2839⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3653,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 (R u24 Z1002 24) 52),(R Z4821 u8 8),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨Z2122,Z5974,Z2122,Z2122⟩,⟨(R u104 Z2888 104),(R (R Z7301 u16 16) u80 80),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,⟨Z1330,Z5081,Z1330,Z1330⟩,⟨(R u101 Z2317 101),(R (R Z6344 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z7794,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4244,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1503,Z5341,Z1503,Z1503⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6795,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3271⟩,⟨⟨Z717,Z4600,Z717,Z717⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5713 u100 100),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u52 Z2670 52),(R (R Z7053 u16 16) u80 80),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨(R u85 Z1083 85),(R (R Z4867 u8 8) u100 100),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u108 Z2154 108),Z6094,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2938 121),(R (R Z7434 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4004 u8 8),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u91 Z1379 91),Z5136,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2359,Z6558,Z2359,Z2359⟩,Z3178⟩,⟨⟨(R Z589 u44 44),Z4388,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u86 Z1531 86),(R Z5376 u100 100),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u52 Z2554 52),Z6871,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3291⟩,⟨⟨Z770,Z4664,Z770,Z770⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5760 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7093,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1156 24),Z4976,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u108 Z2198 108),Z6194,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2956 57),(R (R Z7459 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u104 Z392 104),Z4080,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u27 Z1397 27),(R Z5155 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2394,Z6720,Z2394,Z2394⟩,Z3201⟩,⟨⟨Z647,(R Z4476 u100 100),Z647,Z647⟩,⟨Z1549,Z5405,Z1549,Z1549⟩,⟨Z2594,Z6926,Z2594,Z2594⟩,Z3307⟩,⟨⟨Z898,Z4724,Z898,Z898⟩,⟨Z1822,(R Z5787 u100 100),Z1822,Z1822⟩,⟨(R Z2800 u102 102),Z7161,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3837,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R Z1223 u22 22) 24),Z5052,(R u24 (R Z1223 u22 22) 24),(R u24 (R Z1223 u22 22) 24)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6312 u16 16) u80 80),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7538,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,⟨(R u91 Z1430 91),Z5188,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z6759,Z2427,Z2427⟩,Z3245⟩,⟨⟨Z681,Z4548,Z681,Z681⟩,⟨(R u91 Z1592 91),(R Z5547 u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2653 52),Z6995,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3351⟩,⟨⟨Z933,(R Z4777 u8 8),Z933,Z933⟩,⟨(R u37 Z1974 37),Z5857,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2853 u103 103),(R (R Z7199 u16 16) u80 80),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(R Z4843 u8 8),Z1018,Z1018⟩,⟨Z2135,Z6007,Z2135,Z2135⟩,⟨(R u57 Z2915 57),(R (R Z7306 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z191 u100 100),Z3883,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1350,Z5085,Z1350,Z1350⟩,⟨Z2329,(R (R Z6348 u16 16) u80 80),Z2329,Z2329⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z546 91),(R Z4276 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1510,Z5350,Z1510,Z1510⟩,⟨(R u57 Z2490 57),Z6804,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3275⟩,⟨⟨(R Z721 u80 80),Z4616,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5734,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2706 37),(R (R Z7068 u16 16) u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 (R u85 Z1128 85) 86),(R Z4887 u8 8),(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u108 Z2158 108),(R (R Z6112 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2942 121),(R (R Z7441 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4020 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1383 91),Z5142,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2368,Z6590,Z2368,Z2368⟩,Z3183⟩,⟨⟨(R u108 Z600 108),Z4412,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u86 Z1535 86),(R Z5380 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2573,Z6882,Z2573,Z2573⟩,Z3295⟩,⟨⟨(R Z774 u80 80),Z4680,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,(R Z5774 u100 100),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z7122,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1186 85),Z5003,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2222,(R (R Z6233 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u121 Z2976 121),(R (R Z7477 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4100,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1401 27),Z5165,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,Z6726,Z2403,Z2403⟩,Z3205⟩,⟨⟨Z660,Z4492,Z660,Z660⟩,⟨(R u27 Z1560 27),Z5409,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2633,(R (R Z6937 u16 16) u80 80),Z2633,Z2633⟩,Z3311⟩,⟨⟨(R Z908 u22 22),(R Z4733 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1880 37),Z5805,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,Z7171,Z2824,Z2824⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),Z5062,(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z6326 u16 16) u80 80),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3052,Z7691,Z3052,Z3052⟩⟩,⟨⟨Z488,Z4176,Z488,Z488⟩,⟨Z1470,Z5236,Z1470,Z1470⟩,⟨(R Z2433 u103 103),Z6770,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3258⟩,⟨⟨Z691,(R Z4563 u100 100),Z691,Z691⟩,⟨Z1603,Z5574,Z1603,Z1603⟩,⟨(R u52 Z2657 52),Z7000,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3359⟩,⟨⟨(R u27 Z954 27),(R Z4783 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104),Z5870,(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104)⟩,⟨Z2859,Z7238,Z2859,Z2859⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4853 u8 8),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z2140 u44 44),Z6030,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2930 121),(R (R Z7400 u16 16) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3888,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1354,Z5108,Z1354,Z1354⟩,⟨Z2345,Z6390,Z2345,Z2345⟩,Z3155⟩,⟨⟨(R u91 Z555 91),Z4292,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1519,Z5366,Z1519,Z1519⟩,⟨(R u121 Z2525 121),Z6845,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3279⟩,⟨⟨Z740,Z4632,Z740,Z740⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5739,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2729 101),(R (R Z7076 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1138 86),(R Z4899 u8 8),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2162,Z6145,Z2162,Z2162⟩,⟨(R u57 Z2947 57),(R (R Z7447 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z331,(R Z4036 u8 8),Z331,Z331⟩,⟨(R u91 Z1388 91),Z5146,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2377 u102 102),Z6664,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3188⟩,⟨⟨(R u108 Z611 108),Z4444,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1539,Z5397,Z1539,Z1539⟩,⟨Z2586,(R (R Z6902 u16 16) u80 80),Z2586,Z2586⟩,Z3299⟩,⟨⟨(R u1 Z840 1),Z4696,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1788,(R Z5778 u100 100),Z1788,Z1788⟩,⟨Z2780,Z7135,Z2780,Z2780⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1190 85),Z5011,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2255 108),Z6254,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2980 121),(R (R Z7482 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1422 91),Z5175,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,(R (R Z6733 u16 16) u80 80),Z2411,Z2411⟩,Z3209⟩,⟨⟨(R Z669 u69 69),(R Z4516 u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1570 27),Z5413,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2644 u116 116),(R (R Z6944 u16 16) u80 80),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3316⟩,⟨⟨(R u86 Z914 86),(R Z4757 u8 8),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u101 Z1899 101),Z5842,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2831,Z7178,Z2831,Z2831⟩,Z3593⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3863,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5071,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z6332 u16 16) u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u108 Z3097 108),Z7735,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z501,Z4204,Z501,Z501⟩,⟨(R u85 Z1481 85),(R Z5276 u100 100),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6782 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3263⟩,⟨⟨Z703,(R Z4576 u100 100),Z703,Z703⟩,⟨(R u24 Z1621 24),Z5602,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u52 Z2661 52),Z7034,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3376⟩,⟨⟨(R u91 Z971 91),(R (R Z4789 u8 8) u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2086,Z5954,Z2086,Z2086⟩,⟨(R u52 Z2864 52),Z7254,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z4797 u8 8),Z989,Z989⟩,⟨(R u121 Z2109 121),(R (R Z5970 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u24 Z2874 24),(R (R Z7296 u16 16) u80 80),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z173,Z3874,Z173,Z173⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R u101 Z2311 101),(R (R Z6341 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),Z7767,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z509,Z4228,Z509,Z509⟩,⟨Z1496,Z5334,Z1496,Z1496⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6790 u16 16) u80 80),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3268⟩,⟨⟨Z714,(R Z4588 u100 100),Z714,Z714⟩,⟨(R Z1655 u80 80),(R Z5671 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2666 52),Z7047,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u85 Z1072 85) 86),(R (R Z4862 u8 8) u100 100),(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R u108 Z2147 108),Z6066,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2935 121),(R (R Z7408 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R Z3988 u8 8),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1365 27),Z5125,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2354 u38 38),Z6512,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3173⟩,⟨⟨Z567,Z4312,Z567,Z567⟩,⟨(R u86 Z1528 86),Z5372,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2548,Z6853,Z2548,Z2548⟩,Z3284⟩,⟨⟨Z765,Z4652,Z765,Z765⟩,⟨(R Z1735 u38 38),Z5751,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2740 101),Z7085,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z4905,Z1148,Z1148⟩,⟨(R Z2194 u44 44),(R (R Z6173 u16 16) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z7455 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4052,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1394,(R Z5152 u100 100),Z1394,Z1394⟩,⟨Z2388,Z6715,Z2388,Z2388⟩,Z3196⟩,⟨⟨Z642,Z4464,Z642,Z642⟩,⟨(R u86 Z1544 86),Z5402,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2591 u116 116),(R (R Z6917 u16 16) u80 80),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3304⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4712,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5784 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u86 Z2792 86),Z7144,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1208 24),Z5040,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 Z2265 108),(R (R Z6309 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7525,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z471,Z4148,Z471,Z471⟩,⟨(R u91 Z1427 91),Z5181,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,Z6754,Z2420,Z2420⟩,Z3233⟩,⟨⟨Z678,Z4536,Z678,Z678⟩,⟨(R u91 Z1585 91),Z5516,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2650 52),Z6983,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3337⟩,⟨⟨Z924,(R Z4766 u8 8),Z924,Z924⟩,⟨(R u37 Z1971 37),Z5852,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2841,(R (R Z7193 u16 16) u80 80),Z2841,Z2841⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 Z1005 52),(R Z4827 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2124,Z5986,Z2124,Z2124⟩,⟨(R u104 Z2893 104),(R (R Z7302 u16 16) u80 80),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z188,Z3880,Z188,Z188⟩,⟨Z1331,Z5082,Z1331,Z1331⟩,⟨(R u101 Z2320 101),(R (R Z6345 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),Z7835,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4252,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1504,(R Z5342 u100 100),Z1504,Z1504⟩,⟨(R u108 Z2473 108),Z6796,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3272⟩,⟨⟨(R Z718 u80 80),Z4604,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5714 u100 100),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2672 52),Z7058,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3743,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4876 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2155 108),(R (R Z6109 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2939 121),(R (R Z7435 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4008 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u91 Z1380 91),(R Z5138 u100 100),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,Z6562,Z2362,Z2362⟩,Z3180⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4396,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1532,(R Z5377 u100 100),Z1532,Z1532⟩,⟨(R u52 Z2555 52),Z6872,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3292⟩,⟨⟨(R Z771 u80 80),Z4668,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5767 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2753,Z7094,Z2753,Z2753⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1157 24),Z4977,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u108 Z2201 108),Z6196,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2973 121),(R (R Z7460 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4084 u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u27 Z1398 27),(R Z5156 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2395,Z6721,Z2395,Z2395⟩,Z3202⟩,⟨⟨Z648,Z4480,Z648,Z648⟩,⟨(R u27 Z1554 27),Z5406,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2600 52),(R (R Z6932 u16 16) u80 80),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3308⟩,⟨⟨(R Z904 u22 22),Z4728,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u52 Z1828 52),(R Z5788 u100 100),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2806,Z7162,Z2806,Z2806⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3839,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),Z5053,(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R u108 Z2272 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7554,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z481,Z4164,Z481,Z481⟩,⟨Z1446,Z5190,Z1446,Z1446⟩,⟨(R Z2429 u103 103),Z6761,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3246⟩,⟨⟨Z688,Z4552,Z688,Z688⟩,⟨(R u91 Z1596 91),(R Z5548 u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2654 52),Z6996,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3352⟩,⟨⟨Z936,(R Z4778 u8 8),Z936,Z936⟩,⟨(R u104 Z2057 104),Z5863,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2855 u103 103),(R (R Z7200 u16 16) u80 80),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R Z4844 u8 8),Z1029,Z1029⟩,⟨Z2136,Z6018,Z2136,Z2136⟩,⟨(R u57 Z2917 57),Z7343,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z192 u100 100),Z3885,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1351,Z5086,Z1351,Z1351⟩,⟨Z2335,Z6358,Z2335,Z2335⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z548 91),Z4280,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1512,Z5352,Z1512,Z1512⟩,⟨(R u57 Z2493 57),Z6830,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3276⟩,⟨⟨(R Z723 u80 80),Z4620,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5735,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2708 37),(R (R Z7071 u16 16) u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 (R u85 Z1129 85) 86),(R Z4888 u8 8),(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u108 Z2159 108),Z6114,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2943 121),(R (R Z7442 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4024 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1384 91),Z5143,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2371,Z6594,Z2371,Z2371⟩,Z3184⟩,⟨⟨Z605,Z4424,Z605,Z605⟩,⟨Z1536,(R Z5381 u100 100),Z1536,Z1536⟩,⟨Z2577,(R (R Z6886 u16 16) u80 80),Z2577,Z2577⟩,Z3296⟩,⟨⟨(R Z775 u80 80),Z4684,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1773,(R Z5775 u100 100),Z1773,Z1773⟩,⟨(R (R Z2777 u22 22) u38 38),Z7128,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3539⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R u85 Z1187 85),Z5005,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2250 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2977 121),(R (R Z7478 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z415 1),Z4104,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1403 27),Z5171,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,Z6728,Z2404,Z2404⟩,Z3206⟩,⟨⟨(R Z665 u69 69),Z4500,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1564 27),Z5410,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2639,(R (R Z6940 u16 16) u80 80),Z2639,Z2639⟩,Z3313⟩,⟨⟨(R Z909 u22 22),(R Z4735 u8 8),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1885 37),Z5811,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2827,Z7172,Z2827,Z2827⟩,Z3579⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5065,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,(R (R Z6327 u16 16) u80 80),Z2276,Z2276⟩,⟨(R Z3075 u44 44),Z7695,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z497,Z4180,Z497,Z497⟩,⟨(R Z1473 u21 21),Z5266,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2434 u103 103),Z6776,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3259⟩,⟨⟨(R Z694 u16 16),(R Z4564 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,Z5578,Z1606,Z1606⟩,⟨(R u52 Z2658 52),Z7003,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3372⟩,⟨⟨(R u91 Z964 91),(R Z4786 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),Z5871,(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,⟨(R u52 Z2860 52),Z7242,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4855 u8 8),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R Z2141 u44 44),(R (R Z6042 u16 16) u80 80),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2931 121),(R (R Z7401 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3890,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1355,Z5111,Z1355,Z1355⟩,⟨Z2348,Z6394,Z2348,Z2348⟩,Z3158⟩,⟨⟨(R u91 Z557 91),Z4296,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1521 u22 22),Z5367,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u121 Z2529 121),Z6846,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3280⟩,⟨⟨Z742,Z4636,Z742,Z742⟩,⟨Z1712,Z5747,Z1712,Z1712⟩,⟨(R u101 Z2732 101),(R (R Z7077 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1139 86),(R Z4900 u8 8),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2168,Z6147,Z2168,Z2168⟩,⟨(R u57 Z2948 57),(R (R Z7448 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R Z4040 u8 8),Z334,Z334⟩,⟨(R u91 Z1389 91),Z5147,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2379 u102 102),Z6666,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3192⟩,⟨⟨(R Z612 u80 80),Z4448,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u86 Z1540 86),Z5398,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2587,Z6906,Z2587,Z2587⟩,Z3300⟩,⟨⟨(R Z852 u21 21),Z4700,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1791,(R Z5779 u100 100),Z1791,Z1791⟩,⟨Z2781,Z7136,Z2781,Z2781⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3822,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,(R Z5014 u100 100),Z1193,Z1193⟩,⟨(R u108 Z2256 108),(R (R Z6293 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2981 121),(R (R Z7486 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1423 91),Z5176,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2412,Z6748,Z2412,Z2412⟩,Z3210⟩,⟨⟨(R Z670 u69 69),Z4520,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1571 27),Z5414,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2645 u116 116),(R (R Z6945 u16 16) u80 80),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3317⟩,⟨⟨(R u86 Z916 86),(R (R Z4758 u8 8) u100 100),(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u101 Z1901 101),Z5847,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2833,Z7182,Z2833,Z2833⟩,Z3595⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3864,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5072,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z6337 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3100 u116 116),Z7738,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z504,Z4212,Z504,Z504⟩,⟨(R u85 Z1482 85),Z5292,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R Z6783 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3264⟩,⟨⟨Z704,(R Z4580 u100 100),Z704,Z704⟩,⟨(R Z1629 u16 16),Z5606,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2662 52),(R (R Z7038 u16 16) u80 80),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3378⟩,⟨⟨(R u91 Z977 91),(R Z4790 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2093 121),Z5955,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 (R u24 Z2866 24) 52),Z7255,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z999 52),(R Z4798 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2112,(R (R Z5971 u16 16) u80 80),Z2112,Z2112⟩,⟨(R u52 (R u24 Z2877 24) 52),(R (R Z7297 u16 16) u80 80),(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1324,(R Z5078 u100 100),Z1324,Z1324⟩,⟨(R u101 Z2313 101),(R (R Z6342 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),Z7782,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z510,Z4232,Z510,Z510⟩,⟨Z1500,Z5335,Z1500,Z1500⟩,⟨(R u108 Z2467 108),(R (R Z6791 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3269⟩,⟨⟨Z715,Z4592,Z715,Z715⟩,⟨(R (R Z1656 u80 80) u88 88),Z5687,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u52 Z2667 52),Z7050,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 (R u85 Z1073 85) 86),(R (R Z4865 u8 8) u100 100),(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨Z2148,Z6080,Z2148,Z2148⟩,⟨(R u121 Z2936 121),(R (R Z7409 u16 16) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3996 u8 8),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u27 Z1377 27),Z5127,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2355 u38 38),Z6526,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3174⟩,⟨⟨Z579,Z4372,Z579,Z579⟩,⟨Z1529,(R Z5373 u100 100),Z1529,Z1529⟩,⟨(R u52 Z2552 52),Z6854,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3285⟩,⟨⟨Z766,Z4656,Z766,Z766⟩,⟨(R Z1737 u38 38),Z5752,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7089,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1154 24),Z4910,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2195 u44 44),(R (R Z6174 u16 16) u80 80),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2953 57),(R (R Z7456 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u104 Z383 104),Z4060,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u27 Z1395 27),(R Z5153 u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,(R (R Z6716 u16 16) u80 80),Z2389,Z2389⟩,Z3197⟩,⟨⟨Z643,Z4468,Z643,Z643⟩,⟨Z1545,Z5403,Z1545,Z1545⟩,⟨Z2592,Z6921,Z2592,Z2592⟩,Z3305⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4716,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1815 u100 100),(R Z5785 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2794 86),Z7158,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1210 24),Z5041,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u108 Z2268 108),(R (R Z6310 u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7529,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z472,(R Z4152 u100 100),Z472,Z472⟩,⟨(R u91 Z1428 91),Z5184,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,Z6755,Z2421,Z2421⟩,Z3234⟩,⟨⟨Z679,Z4540,Z679,Z679⟩,⟨(R u91 Z1586 91),(R Z5545 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2651 52),Z6986,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3339⟩,⟨⟨Z925,(R Z4767 u8 8),Z925,Z925⟩,⟨(R u37 Z1972 37),Z5853,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2847,(R (R Z7196 u16 16) u80 80),Z2847,Z2847⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 (R u24 Z1007 24) 52),(R Z4832 u8 8),(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨Z2126,Z5990,Z2126,Z2126⟩,⟨(R u104 Z2899 104),(R (R Z7304 u16 16) u80 80),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z189 u100 100),Z3881,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1345,Z5083,Z1345,Z1345⟩,⟨(R u101 Z2322 101),(R (R Z6346 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),Z7842,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4264,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1506,Z5346,Z1506,Z1506⟩,⟨(R u104 Z2475 104),Z6800,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3273⟩,⟨⟨(R Z719 u80 80),Z4608,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5715 u100 100),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,Z7059,Z2700,Z2700⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 (R u85 Z1126 85) 86),(R Z4882 u8 8),(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u108 Z2156 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2940 121),(R (R Z7438 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z300,(R (R Z4012 u8 8) u100 100),Z300,Z300⟩,⟨(R u91 Z1381 91),Z5139,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,Z6566,Z2365,Z2365⟩,Z3181⟩,⟨⟨Z593,Z4400,Z593,Z593⟩,⟨Z1533,(R Z5378 u100 100),Z1533,Z1533⟩,⟨(R u52 Z2557 52),Z6873,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3293⟩,⟨⟨(R Z772 u80 80),Z4672,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1762 u100 100),(R Z5772 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2758,Z7118,Z2758,Z2758⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1158 24),Z4978,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2203 108),Z6222,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2974 121),(R (R Z7474 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,⟨(R u27 Z1399 27),Z5159,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2398,Z6722,Z2398,Z2398⟩,Z3203⟩,⟨⟨Z656,Z4484,Z656,Z656⟩,⟨(R u27 Z1558 27),Z5407,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2620,(R (R Z6935 u16 16) u80 80),Z2620,Z2620⟩,Z3309⟩,⟨⟨(R Z905 u22 22),Z4731,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u52 Z1834 52),Z5796,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2811,Z7165,Z2811,Z2811⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3841,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),Z5056,(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z6316 u16 16) u80 80),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7564,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z484,Z4168,Z484,Z484⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨(R Z2430 u103 103),Z6763,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3251⟩,⟨⟨Z689,(R Z4556 u100 100),Z689,Z689⟩,⟨(R u91 Z1597 91),(R Z5550 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2655 52),Z6998,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3353⟩,⟨⟨(R u27 Z941 27),(R Z4780 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),Z5865,(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104)⟩,⟨(R Z2856 u103 103),(R (R Z7201 u16 16) u80 80),(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R (R Z4849 u8 8) u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2137,Z6022,Z2137,Z2137⟩,⟨(R u57 Z2924 57),Z7347,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z193 u100 100),Z3886,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1352,Z5087,Z1352,Z1352⟩,⟨Z2341,Z6362,Z2341,Z2341⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z550 91),Z4284,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1513,Z5357,Z1513,Z1513⟩,⟨(R u121 Z2516 121),Z6833,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3277⟩,⟨⟨Z724,Z4624,Z724,Z724⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5736,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2714 37),(R (R Z7072 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 (R u85 Z1130 85) 86),(R Z4896 u8 8),(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨Z2160,Z6130,Z2160,Z2160⟩,⟨(R u121 Z2945 121),(R (R Z7443 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4028 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1385 91),Z5144,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,Z6656,Z2374,Z2374⟩,Z3186⟩,⟨⟨(R u108 Z606 108),Z4428,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u86 Z1537 86),Z5384,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2584,Z6895,Z2584,Z2584⟩,Z3297⟩,⟨⟨Z830,Z4688,Z830,Z830⟩,⟨Z1786,(R Z5776 u100 100),Z1786,Z1786⟩,⟨(R (R Z2778 u22 22) u38 38),Z7131,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1188 85),Z5008,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2252 108),(R (R Z6235 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2978 121),(R (R Z7480 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1404 27),Z5172,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,Z6729,Z2406,Z2406⟩,Z3207⟩,⟨⟨(R Z666 u69 69),Z4504,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1565 27),Z5411,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2641 u116 116),(R (R Z6941 u16 16) u80 80),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3314⟩,⟨⟨Z911,(R (R Z4741 u8 8) u100 100),Z911,Z911⟩,⟨(R (R u37 Z1888 37) u38 38),Z5839,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2829,(R (R Z7173 u16 16) u80 80),Z2829,Z2829⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5066,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),(R (R Z6328 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3090 108),Z7696,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z498,Z4184,Z498,Z498⟩,⟨(R u85 Z1475 85),(R Z5273 u100 100),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2435,Z6778,Z2435,Z2435⟩,Z3260⟩,⟨⟨(R Z695 u16 16),(R Z4568 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u24 Z1608 24),Z5599,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u52 Z2659 52),Z7007,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3373⟩,⟨⟨(R u91 Z967 91),(R Z4787 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R (R Z2063 u100 100) u102 102) 104),Z5872,(R u104 (R (R Z2063 u100 100) u102 102) 104),(R u104 (R (R Z2063 u100 100) u102 102) 104)⟩,⟨Z2861,Z7248,Z2861,Z2861⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4856 u8 8),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R Z2143 u44 44),(R (R Z6044 u16 16) u80 80),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2932 121),(R (R Z7402 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z247,(R Z3976 u8 8),Z247,Z247⟩,⟨Z1356,Z5115,Z1356,Z1356⟩,⟨(R Z2350 u38 38),Z6398,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3160⟩,⟨⟨(R u91 Z558 91),Z4300,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1524 u22 22),Z5369,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2537,Z6847,Z2537,Z2537⟩,Z3281⟩,⟨⟨(R Z747 u16 16),Z4640,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1726,Z5748,Z1726,Z1726⟩,⟨(R u101 Z2734 101),(R (R Z7079 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1140 86),(R Z4901 u8 8),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2170,Z6150,Z2170,Z2170⟩,⟨(R u57 Z2949 57),(R (R Z7450 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4043 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u91 Z1390 91),(R Z5148 u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2380 u102 102),Z6702,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3193⟩,⟨⟨Z618,Z4452,Z618,Z618⟩,⟨(R u86 Z1541 86),Z5399,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2588 u116 116),Z6907,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3301⟩,⟨⟨(R u65 Z859 65),Z4704,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1811,(R Z5780 u100 100),Z1811,Z1811⟩,⟨(R u86 Z2783 86),Z7139,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1194,(R Z5017 u100 100),Z1194,Z1194⟩,⟨(R u108 Z2259 108),(R (R Z6296 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2982 121),(R (R Z7487 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1424 91),Z5177,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,(R (R Z6749 u16 16) u80 80),Z2414,Z2414⟩,Z3211⟩,⟨⟨Z671,Z4524,Z671,Z671⟩,⟨(R u27 Z1572 27),Z5415,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,Z6950,Z2646,Z2646⟩,Z3321⟩,⟨⟨(R u86 Z920 86),(R Z4761 u8 8),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5848,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2834,(R (R Z7188 u16 16) u80 80),Z2834,Z2834⟩,Z3596⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3866,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5074,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z6338 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3105,Z7739,Z3105,Z3105⟩⟩,⟨⟨Z506,(R Z4216 u100 100),Z506,Z506⟩,⟨Z1483,Z5299,Z1483,Z1483⟩,⟨(R u108 Z2462 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3265⟩,⟨⟨Z705,(R Z4584 u100 100),Z705,Z705⟩,⟨Z1645,Z5607,Z1645,Z1645⟩,⟨(R u52 Z2663 52),Z7039,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3380⟩,⟨⟨(R u91 Z980 91),(R Z4793 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2096 121),Z5956,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u24 Z2868 24),Z7262,(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31722 ok31722)
