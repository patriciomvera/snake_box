import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s23065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371720692151699734552) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 8559955857719852957704) (lf 15503515811) (lf 15503515811)) (node (lf 118211661586583) (lf 1044957166320730192) (lf 118211661586583) (lf 118211661586583)) (lf 16980549845)) (node (node (lf 13490004101) (lf 8265006123018195828766) (lf 13490004101) (lf 13490004101)) (node (lf 3154485289) (lf 90169349013516) (lf 3154485289) (lf 3154485289)) (lf 9371954918370892693662) (lf 9445881521099734106302)) (node (node (lf 6641530511650192507012) (lf 9372062987713613070400) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953542829) (lf 130851414065166) (lf 12953542829) (lf 12953542829)) (lf 9076870068535266394310) (lf 3195173)) (node (node (lf 6375596059) (lf 891811142845382682) (lf 6375596059) (lf 6375596059)) (node (lf 1477237857281687560) (lf 129752707727386) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 1135039063399366828) (lf 3260781))) (node (node (node (lf 1335431) (lf 1080987066072563736) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 9445471630853560107016) (lf 128104447402149) (lf 128104447402149)) (node (lf 14967070931) (lf 8560289170271767347292) (lf 14967070931) (lf 14967070931)) (lf 13872528070710259515448)) (node (node (lf 774704907278172292) (lf 9297942731852075089960) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 127552744914956) (lf 1482805) (lf 1482805)) (lf 140752589668572) (lf 141304359002305)) (node (node (lf 14429642887) (lf 9372081032898448162936) (lf 14429642887) (lf 14429642887)) (node (lf 1135009372759752860) (lf 8559982885914686996500) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 132506789404901) (lf 3391797)) (node (node (lf 4362330141) (lf 1112518861339328548) (lf 4362330141) (lf 4362330141)) (node (lf 1925259) (lf 990882084149657636) (lf 1925259) (lf 1925259)) (lf 140203773452463) (lf 3449251))) (node (node (node (lf 10000375941) (lf 1080956280014962716) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966965370924) (lf 8191345235418162102280) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 12839492374438441861148) (lf 17114816731)) (node (node (lf 1163400) (lf 1117024660258488360) (lf 1163400) (lf 1163400)) (node (lf 1466535) (lf 8781713105571002810380) (lf 1466535) (lf 1466535)) (lf 64328745918501) (lf 3326211)) (node (node (lf 10404369013426366930962) (lf 98415686582284) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17114325167) (lf 9932767252) (lf 17114325167) (lf 17114325167)) (lf 8855486620552901755048) (lf 3490121)) (node (node (lf 11208532131) (lf 129754385449040) (lf 11208532131) (lf 11208532131)) (node (lf 14966972559) (lf 8781650068370359042084) (lf 14966972559) (lf 14966972559)) (lf 1007699) (lf 1008898681950724136))) (node (node (node (lf 13355786375) (lf 9298167905236374257692) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 8781289767206029213708) (lf 130303739076749) (lf 130303739076749)) (lf 105784551419033653416149022) (lf 141304224653533)) (node (node (lf 46732801155093) (lf 9298276000423524368428) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 8117306060842591354894) (lf 12416622761) (lf 12416622761)) (lf 16443547813) (lf 3211535)) (node (node (lf 6241361933) (lf 16577052686) (lf 6241361933) (lf 6241361933)) (node (lf 98531217821735768226848834) (lf 7305649328194964455450) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 68726792478765) (lf 3277149)) (node (node (lf 125905424130181) (lf 76974940848136) (lf 125905424130181) (lf 125905424130181)) (node (lf 1744981) (lf 8781650087062056714310) (lf 1744981) (lf 1744981)) (lf 9224480056518695862450) (lf 6862900447727854010392)))) (node (node (node (node (lf 155655) (lf 9150422813661565763608) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 693629114774667272) (lf 1384489) (lf 1384489)) (node (lf 1108003719927611542) (lf 127558113624156) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443416757)) (node (node (lf 7379454317793297612932) (lf 1080987066475216926) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 167128854790184) (lf 108861046964236) (lf 167128854790184) (lf 167128854790184)) (lf 70925010329693) (lf 70927023841401)) (node (node (lf 7822230220957683957892) (lf 1117024662405972040) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953493677) (lf 8781641049076476379150) (lf 12953493677) (lf 12953493677)) (lf 9076870067985174806694) (lf 3457321)) (node (node (lf 52228882915343) (lf 990890334647713818) (lf 52228882915343) (lf 52228882915343)) (node (lf 15638012041) (lf 8781641055673546145818) (lf 15638012041) (lf 15638012041)) (lf 13503584176538449985582) (lf 3211631))) (node (node (node (lf 729663413244969092) (lf 1135039057694261272) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 128104447385737) (lf 9127460872) (lf 128104447385737) (lf 128104447385737)) (node (lf 16846119067) (lf 8781695135152958406748) (lf 16846119067) (lf 16846119067)) (lf 1153058410315284664)) (node (node (lf 1216014783430770703) (lf 8265006128515753967656) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622757) (lf 8191345237617185357836) (lf 12416622757) (lf 12416622757)) (lf 15504023779) (lf 141303956250849)) (node (node (lf 84122774184073) (lf 806234502379896840) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 7305649324896429572116) (lf 8523358271) (lf 8523358271)) (lf 132506789404873) (lf 3359031)) (node (node (lf 6510092319) (lf 1112510067527876678) (lf 6510092319) (lf 6510092319)) (node (lf 7449747535) (lf 1153011673150914596) (lf 7449747535) (lf 7449747535)) (lf 8855513644349823500462) (lf 3375485))) (node (node (node (lf 1220741) (lf 1080958479038251036) (lf 1220741) (lf 1220741)) (node (lf 368677) (lf 9445723832432693313544) (lf 368677) (lf 368677)) (lf 121510733455517) (lf 2072701)) (node (node (lf 1812111379) (lf 6641611587432091074604) (lf 1812111379) (lf 1812111379)) (node (lf 2023615) (lf 8117234003248553295886) (lf 2023615) (lf 2023615)) (lf 128108474425509) (lf 3211529)) (node (node (lf 8043618172539944263818) (lf 16577036300) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 532537) (lf 120956211920916) (lf 532537) (lf 532537)) (lf 893035) (lf 3342667)) (node (node (lf 1351717) (lf 14899142750) (lf 1351717) (lf 1351717)) (node (lf 184723389923400) (lf 120959567364166) (lf 184723389923400) (lf 184723389923400)) (lf 2056437) (lf 131956428857440))) (node (node (node (lf 13355901063) (lf 9372080982320913285148) (lf 13355901063) (lf 13355901063)) (node (lf 385063) (lf 8559955859918876213260) (lf 385063) (lf 385063)) (lf 123710025195679) (lf 16980549869)) (node (node (lf 83418980732527781374738436) (lf 9150422825756193669166) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526425) (lf 108861181181966) (lf 12953526425) (lf 12953526425)) (lf 61029942616135) (lf 3326223)) (node (node (lf 121506572230805) (lf 1112518859862933518) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023044231) (lf 8707601877799440515098) (lf 127008023044231) (lf 127008023044231)) (lf 13429788191944845590572) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 8781280757807751200776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1531287650685304852) (lf 8781713137456840015942) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 8121131093) (lf 6346436649659320827928)))) (node (node (node (node (lf 548883) (lf 1080969473886257176) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 8707556831907562078216) (lf 2751766537) (lf 2751766537)) (node (lf 6241869907) (lf 127558247841886) (lf 6241869907) (lf 6241869907)) (lf 974951)) (node (node (lf 1155085) (lf 9150611968144450551838) (lf 1155085) (lf 1155085)) (node (lf 434227) (lf 8707754992490189996044) (lf 434227) (lf 434227)) (lf 8657838175) (lf 70927023808577)) (node (node (lf 5838725143) (lf 1080987070233313366) (lf 5838725143) (lf 5838725143)) (node (lf 16980123821) (lf 8781695092272004923406) (lf 16980123821) (lf 16980123821)) (lf 66527500738633) (lf 3309867)) (node (node (lf 122608365592719) (lf 1112497970618089508) (lf 122608365592719) (lf 122608365592719)) (node (lf 876611) (lf 8781695098869074690074) (lf 876611) (lf 876611)) (lf 132507192090799) (lf 3342703))) (node (node (node (lf 2483101701) (lf 7084261378811794538524) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 1062924286098538504) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 68725718605909) (lf 9445804944504986124382) (lf 68725718605909) (lf 68725718605909)) (lf 8389615675)) (node (node (lf 13892837519) (lf 8265096200508301541416) (lf 13892837519) (lf 13892837519)) (node (lf 9002839869819446395028) (lf 9445723834631716569100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15504007331) (lf 9482770506747171569856)) (node (node (lf 101165338640532) (lf 12013600776) (lf 101165338640532) (lf 101165338640532)) (node (lf 8523341855) (lf 8191093040436098662420) (lf 8523341855) (lf 8523341855)) (lf 132506789388489) (lf 3522871)) (node (node (lf 6510092313) (lf 1466448) (lf 6510092313) (lf 6510092313)) (node (lf 5302181903) (lf 129753378816036) (lf 5302181903) (lf 5302181903)) (lf 132507192107241) (lf 3359103))) (node (node (node (lf 1543577607) (lf 8486340029205837201436) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 8707908112678497615880) (lf 7315234853) (lf 7315234853)) (lf 1008927827197329564) (lf 14020102025499227619436)) (node (node (lf 10403111059) (lf 9150449846254446313516) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 693632413309550606) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 134706081112293) (lf 3326217)) (node (node (lf 1946378261) (lf 806225706689396750) (lf 1946378261) (lf 1946378261)) (node (lf 581699) (lf 130851816718356) (lf 581699) (lf 581699)) (lf 16040960235) (lf 3260753)) (node (node (lf 88255274378863047984037892) (lf 16577790056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107619411) (lf 130855172161606) (lf 6107619411) (lf 6107619411)) (lf 2023651) (lf 6641530511643681980440))) (node (node (node (lf 9740205143286557491204) (lf 6420241643651337650206) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468943) (lf 693631313797922828) (lf 7449468943) (lf 7449468943)) (lf 122610245099679) (lf 2089087)) (node (node (lf 83418980840616371656237060) (lf 9150422829054728552500) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9150449853405299277976) (lf 8781541969884674048014) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 131407277777123) (lf 3162395)) (node (node (lf 10537312397) (lf 891811142442729492) (lf 10537312397) (lf 10537312397)) (node (lf 1035945575462789254) (lf 10335420442) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104396091621) (lf 3408231)) (node (node (lf 3154452519) (lf 8559928836122088685576) (lf 3154452519) (lf 3154452519)) (node (lf 16443482325) (lf 15838576720) (lf 16443482325) (lf 16443482325)) (lf 8389566517) (lf 8264898033328603856920)))) (node (node (node (node (lf 1204357) (lf 1080973871932833816) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 8117306057544056471560) (lf 7046897705) (lf 7046897705)) (node (lf 14967087323) (lf 129757942218856) (lf 14967087323) (lf 14967087323)) (lf 2023655)) (node (node (lf 1206988891270258692) (lf 6862972514117985091624) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1482931) (lf 1044912086343876620) (lf 1482931) (lf 1482931)) (lf 8657838161) (lf 70926889394241)) (node (node (lf 14429659287) (lf 9298276029010826690656) (lf 14429659287) (lf 14429659287)) (node (lf 864793395117523100) (lf 693635711844433940) (lf 864793395117523100) (lf 864793395117523100)) (lf 13282196222757368004648) (lf 3244337)) (node (node (lf 999903581552459918) (lf 12013830180) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1925327) (lf 8191246171619522560036) (lf 1925327) (lf 1925327)) (lf 140203907735727) (lf 3539315))) (node (node (node (lf 9463472261) (lf 6862945485923151052828) (lf 9463472261) (lf 9463472261)) (node (lf 3959791651) (lf 127552476479496) (lf 3959791651) (lf 3959791651)) (lf 68725987057693) (lf 17114833147)) (node (node (lf 9530605704) (lf 9150593959243499175976) (lf 9530605704) (lf 9530605704)) (node (lf 1515687) (lf 9445732841830971326476) (lf 1515687) (lf 1515687)) (lf 59930430972003) (lf 3195139)) (node (node (lf 50031738740763) (lf 1062947927477813256) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114341567) (lf 108861583835156) (lf 17114341567) (lf 17114341567)) (lf 136905372803273) (lf 3547567)) (node (node (lf 1297089473536032792) (lf 122057803939920) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 14966972615) (lf 8707854084876131860516) (lf 14966972615) (lf 14966972615)) (lf 132507124990184) (lf 756688304778575896))) (node (node (node (lf 2617368583) (lf 1080981568782778396) (lf 2617368583) (lf 2617368583)) (node (lf 7315234829) (lf 78074720927756) (lf 7315234829) (lf 7315234829)) (lf 1826911) (lf 16980599021)) (node (node (lf 1220629) (lf 1080987067414741036) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 8781343811501069385742) (lf 8120639541) (lf 8120639541)) (lf 15638241445) (lf 3260685)) (node (node (lf 51129237069845) (lf 891811142040076302) (lf 51129237069845) (lf 51129237069845)) (node (lf 15302459524) (lf 9445723839029763080212) (lf 15302459524) (lf 15302459524)) (lf 16846282987) (lf 3539287)) (node (node (lf 125905424130211) (lf 1112519964609069148) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698602707) (lf 8781641079862801956934) (lf 14698602707) (lf 14698602707)) (lf 2056371) (lf 8412417942723020161048))) (node (node (node (lf 10268778631) (lf 9150395795362336374814) (lf 10268778631) (lf 10268778631)) (node (lf 104465350049934) (lf 8559982881516640485388) (lf 104465350049934) (lf 104465350049934)) (lf 9371954918371161194702) (lf 115457138711704186634616894)) (node (node (lf 117108525703317) (lf 9150593972437638709312) (lf 117108525703317) (lf 117108525703317)) (node (lf 11585104751532957909018) (lf 120955809267726) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 131407143526599) (lf 3211553)) (node (node (lf 990878240020267148) (lf 1062947928283119636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453641) (lf 1062934181703188506) (lf 44535120453641) (lf 44535120453641)) (lf 1135039063399416036) (lf 3309929)) (node (node (lf 11745435815) (lf 666607517010395144) (lf 11745435815) (lf 11745435815)) (node (lf 1761367) (lf 1044956066809086032) (lf 1761367) (lf 1761367)) (lf 16712114405) (lf 7084324427007554584600))))) (node (node (node (node (node (lf 155653) (lf 7896017195049270280216) (lf 155653) (lf 155653)) (node (lf 11745419399) (lf 8707529810309797806088) (lf 11745419399) (lf 11745419399)) (node (lf 122609976533143) (lf 1153043558988234832) (lf 122609976533143) (lf 122609976533143)) (lf 16980549813)) (node (node (lf 92919001325701) (lf 1080969474288910366) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362461229) (lf 8191093036038052151308) (lf 4362461229) (lf 4362461229)) (lf 9371950412022486253726) (lf 9445881521099733975230)) (node (node (lf 7822122132367603810436) (lf 9372081002112122585152) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840493) (lf 8191345238716696985614) (lf 12550840493) (lf 12550840493)) (lf 9076870068535266394278) (lf 3227941)) (node (node (lf 2080563215) (lf 98416626106394) (lf 2080563215) (lf 2080563215)) (node (lf 15638012103) (lf 130852219371546) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 3309933))) (node (node (node (lf 1204363) (lf 9150593950447406153752) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 108860778528776) (lf 128104447402121) (lf 128104447402121)) (node (lf 16846151899) (lf 8707863122861712195676) (lf 16846151899) (lf 16846151899)) (lf 13872496543863466164280)) (node (node (lf 1171471) (lf 1080962877890134056) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530148) (lf 129751768203276) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 17181712606) (lf 141304358904033)) (node (node (lf 1253401) (lf 135802974158899) (lf 1253401) (lf 1253401)) (node (lf 1135012671294636188) (lf 8707556838504631844884) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 136904835916005) (lf 3473717)) (node (node (lf 6509813789) (lf 108863664291910) (lf 6509813789) (lf 6509813789)) (node (lf 128657491869834) (lf 999889283538616356) (lf 128657491869834) (lf 128657491869834)) (lf 140203773255855) (lf 3506553))) (node (node (node (lf 11074117765) (lf 9297915703657241051164) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966965354530) (lf 8560280116893024223240) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 12839492372788973043740) (lf 16846250171)) (node (node (lf 1147016) (lf 1135039058768003112) (lf 1147016) (lf 1147016)) (node (lf 1466519) (lf 5682263785514463297550) (lf 1466519) (lf 1466519)) (lf 13134604255219359170596) (lf 3547567)) (node (node (lf 87421711769747) (lf 135799081926668) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325151) (lf 990873288056635412) (lf 17114325151) (lf 17114325151)) (lf 9150634525732254580904) (lf 3162443)) (node (node (lf 15235063971) (lf 140754065293392) (lf 15235063971) (lf 15235063971)) (node (lf 16040714383) (lf 8781713118765142343716) (lf 16040714383) (lf 16040714383)) (lf 811091) (lf 131952670171176))) (node (node (node (lf 10134610055) (lf 9371954881531346681884) (lf 10134610055) (lf 10134610055)) (node (lf 15906218125) (lf 666609716033650700) (lf 15906218125) (lf 15906218125)) (lf 105785658228184424664121374) (lf 17249050861)) (node (node (lf 46732801187861) (lf 9372062976718496792620) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 8191093037137563779086) (lf 12416622745) (lf 12416622745)) (lf 9003074085041039229092) (lf 3244303)) (node (node (lf 51129237020685) (lf 990890333842407438) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 738675006653104154) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1639378441399517284) (lf 3293533)) (node (node (lf 125906229502117) (lf 8190984947447971807240) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132995624981) (lf 9445732873716808532038) (lf 51132995624981) (lf 51132995624981)) (lf 2007157) (lf 7084261376612771282968)))) (node (node (node (node (lf 286727) (lf 8265006119719660945432) (lf 286727) (lf 286727)) (node (lf 2751782921) (lf 84671522357256) (lf 2751782921) (lf 2751782921)) (node (lf 1108007568553853078) (lf 129757136912476) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9298276040562678857908)) (node (node (lf 1155211) (lf 9150593953745941037086) (lf 1155211) (lf 1155211)) (node (lf 167130062766124) (lf 8117459182130410602508) (lf 167130062766124) (lf 167130062766124)) (lf 6510338141) (lf 70927023841377)) (node (node (lf 7822230220957885309060) (lf 1080987070099095636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953493661) (lf 8707863079980758712334) (lf 12953493661) (lf 12953493661)) (lf 1908841) (lf 3162411)) (node (node (lf 105014032031887) (lf 1062947928685772826) (lf 105014032031887) (lf 105014032031887)) (node (lf 127556839325832) (lf 9445723842328297963546) (lf 127556839325832) (lf 127556839325832)) (lf 13503584176538181550126) (lf 3244399))) (node (node (node (lf 1089541) (lf 9372080980121890029592) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 990866690986868744) (lf 128105521160329) (lf 128105521160329)) (node (lf 9224371956933029675162) (lf 8781713149551467921500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1121531563521933496)) (node (node (lf 10671480967) (lf 1080969474959999016) (lf 10671480967) (lf 10671480967)) (node (lf 12416622741) (lf 8560280119092047478796) (lf 12416622741) (lf 12416622741)) (lf 15772459235) (lf 141303956250817)) (node (node (lf 101715094446217) (lf 1112479277041090568) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341791) (lf 738671708118220820) (lf 4228341791) (lf 4228341791)) (lf 132506789404841) (lf 3408183)) (node (node (lf 4362313753) (lf 1112516664597741638) (lf 4362313753) (lf 4362313753)) (node (lf 5436465167) (lf 120957285662756) (lf 5436465167) (lf 5436465167)) (lf 9372026984762365821102) (lf 3391869))) (node (node (node (lf 1351813) (lf 6862972507520915324956) (lf 1351813) (lf 1351813)) (node (lf 368653) (lf 8560289124092278980616) (lf 368653) (lf 368653)) (lf 123709890928797) (lf 68727732019293)) (node (node (lf 10134659219) (lf 8264925065921484406828) (lf 10134659219) (lf 10134659219)) (node (lf 1368215) (lf 8707529813608332689422) (lf 1368215) (lf 1368215)) (lf 15906676963) (lf 3227913)) (node (node (lf 8043618171440365453450) (lf 1112511163147206668) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1056833) (lf 122055723565076) (lf 1056833) (lf 1056833)) (lf 909419) (lf 3178833)) (node (node (lf 55528894308389) (lf 16577708126) (lf 55528894308389) (lf 55528894308389)) (node (lf 184724396580942) (lf 122059079008326) (lf 184724396580942) (lf 184724396580942)) (lf 2007267) (lf 131956428505155))) (node (node (node (lf 13356032135) (lf 6862945487022662680606) (lf 13356032135) (lf 13356032135)) (node (lf 516143) (lf 8707529812508821061644) (lf 516143) (lf 516143)) (lf 123710025162911) (lf 16980549853)) (node (node (lf 83418980840616371656237074) (lf 8265006131814288850990) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16711688377) (lf 8191246159524894654478) (lf 16711688377) (lf 16711688377)) (lf 57731273252903) (lf 3178773)) (node (node (lf 10537361549) (lf 806229005626982420) (lf 10537361549) (lf 10537361549)) (node (lf 1035945575865450695) (lf 108861986488346) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1639378441399468076) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 6051171642093026263048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832804051) (lf 14764703824) (lf 14832804051) (lf 14832804051)) (lf 8121131061) (lf 6420223625954293252120)))) (node (node (node (node (lf 548899) (lf 9150449835259330035736) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 7305649318299359805448) (lf 7046766629) (lf 7046766629)) (node (lf 8255152219) (lf 129757271130206) (lf 8255152219) (lf 8255152219)) (lf 974935)) (node (node (lf 147336437276676) (lf 7379472340983537303592) (lf 147336437276676) (lf 147336437276676)) (node (lf 483379) (lf 9445624755439914237964) (lf 483379) (lf 483379)) (lf 70925010313297) (lf 70927023611969)) (node (node (lf 10268893331) (lf 1080989269927690336) (lf 10268893331) (lf 10268893331)) (node (lf 16980025517) (lf 8781713106670514438158) (lf 16980025517) (lf 16980025517)) (lf 66527500738601) (lf 3326251)) (node (node (lf 855771350710796430) (lf 98417297195044) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 876635) (lf 891802891542118436) (lf 876635) (lf 876635)) (lf 140203907735783) (lf 3482023))) (node (node (node (lf 1409392645) (lf 8264852999531353325596) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 1152996279988125704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 68725718605853) (lf 8781713156148537688168) (lf 68725718605853) (lf 68725718605853)) (lf 8523833435)) (node (node (lf 13892968591) (lf 1080980470076440616) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123072213014) (lf 8560289126291302236172) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15772442787) (lf 9482761497348356702400)) (node (node (lf 101165338640520) (lf 16577003528) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575611) (lf 8707601874500905631764) (lf 12953575611) (lf 12953575611)) (lf 132506789388457) (lf 3359035)) (node (node (lf 1297071879068287000) (lf 974928) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 7449862223) (lf 130852890460196) (lf 7449862223) (lf 7449862223)) (lf 141303419363565) (lf 3383707))) (node (node (node (lf 2617319431) (lf 9150422815860589019164) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 8781695088973470040072) (lf 7315234829) (lf 7315234829)) (lf 1135030266232520860) (lf 14020102025499227619420)) (node (node (lf 14161207443) (lf 9298023798844391161900) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 84671925010446) (lf 1515577) (lf 1515577)) (lf 15906709733) (lf 3178765)) (node (node (lf 1946378253) (lf 806229005224329230) (lf 1946378253) (lf 1946378253)) (node (lf 15369674953) (lf 8560280123490093989908) (lf 15369674953) (lf 15369674953)) (lf 15906726115) (lf 3293521)) (node (node (lf 88255274414891845003001860) (lf 16577822828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430150867) (lf 140750776959046) (lf 14430150867) (lf 14430150867)) (lf 2023635) (lf 6862891440528599253016))) (node (node (node (lf 9740205152082650513412) (lf 1080958479172468766) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449468943) (lf 84671790792716) (lf 7449468943) (lf 7449468943)) (lf 140202699612319) (lf 70927023726687)) (node (node (lf 117108257235091) (lf 1080987067951611956) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 9530114062) (lf 1531963) (lf 1531963)) (lf 128108608643271) (lf 3195163)) (node (node (lf 121506572181645) (lf 1112497969544347668) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575865442438) (lf 990876586591518746) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507057823917) (lf 3457383)) (node (node (lf 6912548903) (lf 5682263782215928414216) (lf 6912548903) (lf 6912548903)) (node (lf 14832803989) (lf 15972810832) (lf 14832803989) (lf 14832803989)) (lf 7852564533) (lf 1080956279746527256)))) (node (node (node (node (lf 1335429) (lf 1080980469002698776) (lf 1335429) (lf 1335429)) (node (lf 7046766601) (lf 8191093033839028895752) (lf 7046766601) (lf 7046766601)) (node (lf 14832853203) (lf 130857453863016) (lf 14832853203) (lf 14832853203)) (lf 2023639)) (node (node (lf 10537246853) (lf 8264925063722461151272) (lf 10537246853) (lf 10537246853)) (node (lf 1532083) (lf 1062926485121794060) (lf 1532083) (lf 1532083)) (lf 141302345490653) (lf 70926620958785)) (node (node (lf 10671546515) (lf 9372063005305799114848) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671697354924) (lf 84672327663636) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 13282128667113555558440) (lf 3309873)) (node (node (lf 999903581552427150) (lf 16577232932) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1695883) (lf 8781541981979301953572) (lf 1695883) (lf 1695883)) (lf 132507191861423) (lf 3252619))) (node (node (node (lf 10000343173) (lf 7379454319987958022172) (lf 10000343173) (lf 10000343173)) (node (lf 7181131821) (lf 129751499767816) (lf 7181131821) (lf 7181131821)) (lf 68725718556701) (lf 16980599019)) (node (node (lf 9530605704) (lf 9298167911833444024360) (lf 9530605704) (lf 9530605704)) (node (lf 1515671) (lf 8707908114877520871436) (lf 1515671) (lf 1515671)) (lf 59930162520101) (lf 3227907)) (node (node (lf 50031738707987) (lf 1062924286836965384) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325103) (lf 8117459186528457113620) (lf 12819325103) (lf 12819325103)) (lf 132506789159081) (lf 3162439)) (node (node (lf 1335331) (lf 135804584968272) (lf 1335331) (lf 1335331)) (node (lf 16040714439) (lf 8781641061171104284708) (lf 16040714439) (lf 16040714439)) (lf 140753663541484) (lf 774702703288090648))) (node (node (node (lf 4764852231) (lf 8486511165991677591580) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 8190993956846249820172) (lf 59926403915789) (lf 59926403915789)) (lf 69825364451415) (lf 16980599005)) (node (node (lf 29138736029715) (lf 9150593961442522431532) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362543145) (lf 7305649321597894688782) (lf 4362543145) (lf 4362543145)) (lf 16443613413) (lf 3293453)) (node (node (lf 51129237069837) (lf 1112497969141694478) (lf 51129237069837) (lf 51129237069837)) (node (lf 125358554284164) (lf 8707863083279293595668) (lf 125358554284164) (lf 125358554284164)) (lf 1126030764565946594) (lf 3178845)) (node (node (lf 125905692565667) (lf 1112518865902731368) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134419) (lf 9445723866517553774662) (lf 14430134419) (lf 14430134419)) (lf 1859795) (lf 1080949682676662296))) (node (node (node (lf 11342520455) (lf 8264979101420431556638) (lf 11342520455) (lf 11342520455)) (node (lf 130854635823270) (lf 9445426597056309575692) (lf 130854635823270) (lf 130854635823270)) (lf 8265145767599913156766) (lf 141304358985967)) (node (node (lf 117108257235077) (lf 9298167925027583557696) (lf 117108257235077) (lf 117108257235077)) (node (lf 16845889723) (lf 122055320911886) (lf 16845889723) (lf 16845889723)) (lf 131407143526567) (lf 3244321)) (node (node (lf 1302559) (lf 1062930883906732052) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 1071941381092147226) (lf 57729259986953) (lf 57729259986953)) (lf 1080994218402152620) (lf 3178861)) (node (node (lf 11342766215) (lf 81372987424776) (lf 11342766215) (lf 11342766215)) (node (lf 12618104422856248672278) (lf 1062970465587003472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114389) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 286725) (lf 1080962876816392216) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 6051225685288554807304) (lf 15503581351) (lf 15503581351)) (node (lf 1108007568553951430) (lf 1062977062656868432) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16443547861)) (node (node (lf 13490135177) (lf 8412724190796216795166) (lf 13490135177) (lf 13490135177)) (node (lf 4362461225) (lf 8707601870102859120652) (lf 4362461225) (lf 4362461225)) (lf 1843297) (lf 9445881518900173848766)) (node (node (lf 7822230220957885309074) (lf 1080987069293789256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16980074677) (lf 8560280120191559106574) (lf 16980074677) (lf 16980074677)) (lf 9076843046387410583718) (lf 3309861)) (node (node (lf 4228112399) (lf 84670381948954) (lf 4228112399) (lf 4228112399)) (node (lf 13490512009) (lf 8560280126788628873242) (lf 13490512009) (lf 13490512009)) (lf 13503584176538450182222) (lf 3342701))) (node (node (node (lf 1335435) (lf 9298167903037351002136) (lf 1335435) (lf 1335435)) (node (lf 101716168319113) (lf 8117459179931387346952) (lf 101716168319113) (lf 101716168319113)) (node (lf 14967070875) (lf 8781650099156684619868) (lf 14967070875) (lf 14967070875)) (lf 141303956283577)) (node (node (lf 1216014782356905990) (lf 8264979106917989695528) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11363716797751741530132) (lf 130851279847436) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 17181712604) (lf 141304358904001)) (node (node (lf 1677893641) (lf 806225706286743560) (lf 1677893641) (lf 1677893641)) (node (lf 4362592315) (lf 8781343814799604269076) (lf 4362592315) (lf 4362592315)) (lf 128108608659657) (lf 3506485)) (node (node (lf 4362330137) (lf 16577511494) (lf 4362330137) (lf 4362330137)) (node (lf 5436465223) (lf 1062939679261327396) (lf 5436465223) (lf 5436465223)) (lf 9372026984762366017742) (lf 3187075))) (node (node (node (lf 1155205) (lf 6420241642551826022428) (lf 1155205) (lf 1155205)) (node (lf 1342130966965370914) (lf 8707854069482969071624) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 12839492374438441811996) (lf 16846119099)) (node (node (lf 1204243) (lf 9298275998224501112872) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 6051198666989325418510) (lf 1564839) (lf 1564839)) (lf 130307766132963) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 9395658764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 1044916484390387732) (lf 1581121) (lf 1581121)) (lf 1925227) (lf 3195211)) (node (node (lf 15235080355) (lf 16577691740) (lf 15235080355) (lf 15235080355)) (node (lf 1513262256791076936) (lf 13288210502) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 111830139851395718072385586) (lf 131952939196460))) (node (node (node (lf 11208351879) (lf 9298275991627431346204) (lf 11208351879) (lf 11208351879)) (node (lf 129753983254668) (lf 81373255860236) (lf 129753983254668) (lf 129753983254668)) (lf 105785658228184424395685918) (lf 17249050845)) (node (node (lf 46732801122309) (lf 9372080991117006307372) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622837) (lf 8707601871202370748430) (lf 16711622837) (lf 16711622837)) (lf 1892455) (lf 3260687)) (node (node (lf 86322065875085) (lf 1044933529370951694) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 90170288537626) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1639370194860933164) (lf 3342685)) (node (node (lf 6641602578041397330052) (lf 8559919828922833928200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 64327672045589) (lf 8781695123058330501190) (lf 64327672045589) (lf 64327672045589)) (lf 8389599349) (lf 8264852997332330070040)))) (node (node (node (node (lf 548871) (lf 8412580072309605793816) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 8117261021547782684680) (lf 7046766631) (lf 7046766631)) (node (lf 1794139) (lf 130856648556636) (lf 1794139) (lf 1794139)) (lf 991351)) (node (node (lf 1171595) (lf 9298167906335885885470) (lf 1171595) (lf 1171595)) (node (lf 167130062766120) (lf 8191246158425383026700) (lf 167130062766120) (lf 167130062766120)) (lf 70925010329681) (lf 70927023841345)) (node (node (lf 2080579607) (lf 1144046260975550548) (lf 2080579607) (lf 2080579607)) (node (lf 16980123829) (lf 8781650056275731136526) (lf 16980123829) (lf 16980123829)) (lf 57731273498665) (lf 3195179)) (node (node (lf 122606218076303) (lf 1112518860668239898) (lf 122606218076303) (lf 122606218076303)) (node (lf 745551) (lf 8707863086577828479002) (lf 745551) (lf 745551)) (lf 132507192090855) (lf 3285391))) (node (node (node (lf 872488965) (lf 6420178592157042720796) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 999873890375827464) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1810525) (lf 8707908159957497610334) (lf 1810525) (lf 1810525)) (lf 8523849851)) (node (node (lf 11745222791) (lf 8265042157312772997160) (lf 11745222791) (lf 11745222791)) (node (lf 12148056213) (lf 8707854071681992327180) (lf 12148056213) (lf 12148056213)) (lf 15369789603) (lf 9482770506747171700960)) (node (node (lf 828746454143238280) (lf 891811141637423112) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341883) (lf 90169885884436) (lf 8523341883) (lf 8523341883)) (lf 128108608430249) (lf 3424567)) (node (node (lf 6509797401) (lf 1062958375723958342) (lf 6509797401) (lf 6509797401)) (node (lf 6375989319) (lf 122056797306916) (lf 6375989319) (lf 6375989319)) (lf 9372026984762097385646) (lf 3416479))) (node (node (node (lf 1105927) (lf 6862999529118679597084) (lf 1105927) (lf 1105927)) (node (lf 892973) (lf 8707863076682223829000) (lf 892973) (lf 892973)) (lf 139103053717661) (lf 70926889492573)) (node (node (lf 10403094675) (lf 8265006130714777223212) (lf 10403094675) (lf 10403094675)) (node (lf 2023591) (lf 6051225688587089690638) (lf 2023591) (lf 2023591)) (lf 130307497681061) (lf 3260681)) (node (node (lf 8043618172539877081226) (lf 1112516660705427468) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248559289) (lf 127553281785876) (lf 17248559289) (lf 17248559289)) (lf 876643) (lf 3211601)) (node (node (lf 88253503491431971867082756) (lf 15570108467) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 184724396580936) (lf 127556637229126) (lf 184724396580936) (lf 184724396580936)) (lf 2007251) (lf 5829873772398985314328))) (node (node (node (lf 1122313) (lf 8264898036627138740254) (lf 1122313) (lf 1122313)) (node (lf 385039) (lf 8781316788803793485836) (lf 385039) (lf 385039)) (lf 140202833862863) (lf 16980484317)) (node (node (lf 83418980840614172431630340) (lf 1080987067548958766) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 8560181040999756775438) (lf 16711622825) (lf 16711622825)) (lf 108203214782563847118798886) (lf 3195157)) (node (node (lf 121506572230797) (lf 806234503185203220) (lf 121506572230797) (lf 121506572230797)) (node (lf 963883583378350214) (lf 8117459189826991996954) (lf 963883583378350214) (lf 963883583378350214)) (lf 139104127639781) (lf 3391845)) (node (node (lf 8412526040113556504708) (lf 639585919246123016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510330785941) (lf 14898937936) (lf 121510330785941) (lf 121510330785941)) (lf 8389566565) (lf 6641584554839210524696)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298023787849274884120) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31338833158153) (lf 738665111048454152) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241869851) (lf 130856782774366) (lf 6241869851) (lf 6241869851)) (lf 2040055)) (node (node (lf 147337511018500) (lf 8264916056523206393896) (lf 147337511018500) (lf 147337511018500)) (node (lf 417827) (lf 9395896332) (lf 417827) (lf 417827)) (lf 6510321745) (lf 70926889590881)) (node (node (lf 10671562903) (lf 1080990369439334496) (lf 10671562903) (lf 10671562903)) (node (lf 16980025501) (lf 6051225691885624573972) (lf 16980025501) (lf 16980025501)) (lf 57731139051561) (lf 3178801)) (node (node (lf 999886538786652302) (lf 135800692539428) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1486246157188972610) (lf 108862657576996) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507192058031) (lf 3359091))) (node (node (node (lf 2483134469) (lf 8412426952121298173980) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 120955406614536) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 68725987057749) (lf 8255266875)) (node (node (lf 7600842271574514024582) (lf 9298113868637915480104) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515699) (lf 8707863078881247084556) (lf 1515699) (lf 1515699)) (lf 1053968771944571042) (lf 3162371)) (node (node (lf 101165338624136) (lf 990890333439754248) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953575599) (lf 8781388850795878055956) (lf 12953575599) (lf 12953575599)) (lf 136904835899561) (lf 3522875)) (node (node (lf 1297089471254331416) (lf 2023504) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 6375989263) (lf 140748495257636) (lf 6375989263) (lf 6375989263)) (lf 141303419363561) (lf 3408255))) (node (node (node (lf 4764803079) (lf 9297996768450533867548) (lf 4764803079) (lf 4764803079)) (node (lf 3020201997) (lf 9445777875628221857800) (lf 3020201997) (lf 3020201997)) (lf 1135028616763703452) (lf 141304224768221)) (node (node (lf 14161240211) (lf 9371810775139363586092) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 8559982882616152113166) (lf 4362543157) (lf 4362543157)) (lf 130307766132901) (lf 3195149)) (node (node (lf 6241361947) (lf 806234502782550030) (lf 6241361947) (lf 6241361947)) (node (lf 15302557896) (lf 8707854076080038838292) (lf 15302557896) (lf 15302557896)) (lf 16846266603) (lf 3342673)) (node (node (lf 88255274414894044227608580) (lf 999920069864292403) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698586323) (lf 8191345269503022563398) (lf 14698586323) (lf 14698586323)) (lf 2056419) (lf 7084252369413516525592))) (node (node (node (lf 9740205152083657170950) (lf 1080959578684112926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384938639) (lf 8117261023746805940236) (lf 131403384938639) (lf 131403384938639)) (lf 140202699579551) (lf 115457138711704186634747998)) (node (node (lf 117108525670547) (lf 9150620990736868098106) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341787) (lf 1062927584633421838) (lf 4228341787) (lf 4228341787)) (lf 131407277777095) (lf 3277083)) (node (node (lf 14832345237) (lf 16577101844) (lf 14832345237) (lf 14832345237)) (node (lf 1646665) (lf 999883785980477466) (lf 1646665) (lf 1646665)) (lf 139104396091565) (lf 3539303)) (node (node (lf 6912598055) (lf 6051198663690790535176) (lf 6912598055) (lf 6912598055)) (node (lf 16443416725) (lf 17180917840) (lf 16443416725) (lf 16443416725)) (lf 7852433461) (lf 6420241640352802766872)))) (node (node (node (node (lf 1138823) (lf 8412724187497681911832) (lf 1138823) (lf 1138823)) (node (lf 89464347826474012186542088) (lf 8707601867903835865096) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16846135515) (lf 130857722298476) (lf 16846135515) (lf 16846135515)) (lf 2039929)) (node (node (lf 11610988677) (lf 1080959579355201576) (lf 11610988677) (lf 11610988677)) (node (lf 1466531) (lf 120955675049996) (lf 1466531) (lf 1466531)) (lf 140752589668572) (lf 141304359002361)) (node (node (lf 14429642899) (lf 9372081019704308629600) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671697354908) (lf 8117261028144852451348) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 13282196222757367775272) (lf 3326257)) (node (node (lf 8191210140077751713934) (lf 1112510065246175268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1925339) (lf 9445624768634053771300) (lf 1925339) (lf 1925339)) (lf 131407411994799) (lf 3375481))) (node (node (node (lf 11074084997) (lf 7822176177757792567324) (lf 11074084997) (lf 11074084997)) (node (lf 7181131823) (lf 130851011411976) (lf 7181131823) (lf 7181131823)) (lf 12839492374438441861204) (lf 16980599003)) (node (node (lf 9530605704) (lf 9371954888128416448552) (lf 9530605704) (lf 9530605704)) (node (lf 2023609) (lf 8781695091172493295628) (lf 2023609) (lf 2023609)) (lf 64328745951333) (lf 3293443)) (node (node (lf 10404368998033204142098) (lf 1112470481216372748) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325087) (lf 8560181044298291658772) (lf 12819325087) (lf 12819325087)) (lf 9150666052579048063176) (lf 3227975)) (node (node (lf 303139) (lf 127555362160720) (lf 303139) (lf 303139)) (node (lf 13893165199) (lf 9445723847825856102436) (lf 13893165199) (lf 13893165199)) (lf 140753663541480) (lf 837753102903230488))) (node (node (node (lf 9597689991) (lf 1080987066340999196) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 8559928838321111941132) (lf 11611185293) (lf 11611185293)) (lf 69825364451359) (lf 141304224719085)) (node (node (lf 29139004465171) (lf 9298167914032467279916) (lf 29139004465171) (lf 29139004465171)) (node (lf 8120705081) (lf 738668409583337486) (lf 8120705081) (lf 8120705081)) (lf 134706081079461) (lf 3326221)) (node (node (lf 1946329101) (lf 98415820800014) (lf 1946329101) (lf 1946329101)) (node (lf 15302557828) (lf 8781650059574266019860) (lf 15302557828) (lf 15302557828)) (lf 1941613) (lf 3195229)) (node (node (lf 95119098552453) (lf 6051162634893771505672) (lf 95119098552453) (lf 95119098552453)) (node (lf 14698569875) (lf 8560289158177139441734) (lf 14698569875) (lf 14698569875)) (lf 1859763) (lf 9150287705672744402968))) (node (node (node (lf 13490004103) (lf 8486340030305348829214) (lf 13490004103) (lf 13490004103)) (node (lf 130853629116558) (lf 7305649320498383061004) (lf 130853629116558) (lf 130853629116558)) (lf 9371954918371161194654) (lf 141304358887647)) (node (node (lf 117110136316053) (lf 9371954901322555981888) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845856923) (lf 127552879132686) (lf 16845856923) (lf 16845856923)) (lf 127008828350631) (lf 3277089)) (node (node (lf 2080595991) (lf 1112518860265586708) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874249) (lf 120956614574106) (lf 57729796874249) (lf 57729796874249)) (lf 1135039063399415980) (lf 3195245)) (node (node (lf 15503532199) (lf 8117233999950018412552) (lf 15503532199) (lf 15503532199)) (node (lf 122609976631495) (lf 1071977664975962192) (lf 122609976631495) (lf 122609976631495)) (lf 16712114357) (lf 1080958478769815576))))) (node (node (node (node (node (lf 548869) (lf 8264979098121896673304) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 7305604282303086018568) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1108007568553951382) (lf 122060555403356) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443547829)) (node (node (lf 13490266249) (lf 8486511167091189219358) (lf 13490266249) (lf 13490266249)) (node (lf 4362444841) (lf 8781388846397831544844) (lf 4362444841) (lf 4362444841)) (lf 53332690051153) (lf 2105473)) (node (node (lf 7822230218758660702340) (lf 1080989268317077576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980074669) (lf 8707854072781503954958) (lf 16980074669) (lf 16980074669)) (lf 9076870068535266164902) (lf 3326245)) (node (node (lf 6375596047) (lf 135800021450778) (lf 6375596047) (lf 6375596047)) (node (lf 128106595147913) (lf 8707854079378573721626) (lf 128106595147913) (lf 128106595147913)) (lf 13503516619794991923246) (lf 3162479))) (node (node (node (lf 1335443) (lf 9371954879332323426328) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 8191246156226359771144) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698569883) (lf 8707908158857985982556) (lf 14698569883) (lf 14698569883)) (lf 9445854497302812360888)) (node (node (lf 1216014783430647814) (lf 8486340035802906968104) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11363716796102272647188) (lf 140746884644876) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6913040483) (lf 141304224751857)) (node (node (lf 3825410057) (lf 806229004821676040) (lf 3825410057) (lf 3825410057)) (node (lf 4362592287) (lf 9445426601454356086804) (lf 4362592287) (lf 4362592287)) (lf 128108608659625) (lf 3522869)) (node (node (lf 6509813785) (lf 990900781685899334) (lf 6509813785) (lf 6509813785)) (node (lf 6376005711) (lf 1071946878650286116) (lf 6376005711) (lf 6376005711)) (lf 9372026984762366017710) (lf 3219847))) (node (node (node (lf 11074183301) (lf 8264916049926136627228) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8781641045777941495816) (lf 1417261) (lf 1417261)) (lf 123709890978005) (lf 9372081034554964132026)) (node (node (lf 1543675923) (lf 9372080988917983051816) (lf 1543675923) (lf 1543675923)) (node (lf 1564823) (lf 81373390077966) (lf 1564823) (lf 1564823)) (lf 15638241507) (lf 3178761)) (node (node (lf 8043492070650799079562) (lf 9396215820) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532543) (lf 1062930883168305172) (lf 532543) (lf 532543)) (lf 7449976939) (lf 3293515)) (node (node (lf 1017911383462019235) (lf 14898937907) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1513262256791076936) (lf 1044943972181082182) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2023669) (lf 1116994971498381370))) (node (node (node (lf 13355835527) (lf 9372062967922403770396) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 8191020978444014092300) (lf 1433647) (lf 1433647)) (lf 140202833862875) (lf 139104664527069)) (node (node (lf 83417800140907063963435012) (lf 8486340039101441851438) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526441) (lf 8781388847497343172622) (lf 12953526441) (lf 12953526441)) (lf 57731273482311) (lf 3293455)) (node (node (lf 10537361557) (lf 1062947927880466446) (lf 10537361557) (lf 10537361557)) (node (lf 127008023060679) (lf 8191093043734633545754) (lf 127008023060679) (lf 127008023060679)) (lf 1639378441399517228) (lf 3162463)) (node (node (lf 8412526040113757855906) (lf 8707493781512778776584) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12544308438262509879316) (lf 9445777909713082318918) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8121131109) (lf 8412426949922274918424)))) (node (node (node (node (lf 286739) (lf 8486367048604578218008) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 8559982879317617229832) (lf 3825541157) (lf 3825541157)) (node (lf 6376104027) (lf 140752253354076) (lf 6376104027) (lf 6376104027)) (lf 1040503)) (node (node (lf 1269899) (lf 9371954882630858309662) (lf 1269899) (lf 1269899)) (node (lf 167130062749736) (lf 8560181039900245147660) (lf 167130062749736) (lf 167130062749736)) (lf 6510338129) (lf 70927023808609)) (node (node (lf 5838675991) (lf 9372062998708729348180) (lf 5838675991) (lf 5838675991)) (node (lf 12953428125) (lf 8707908115977032499214) (lf 12953428125) (lf 12953428125)) (lf 66527500754985) (lf 3244331)) (node (node (lf 122606218043535) (lf 891811143516471332) (lf 122606218043535) (lf 122606218043535)) (node (lf 876623) (lf 8781650062872800903194) (lf 876623) (lf 876623)) (lf 140203907735787) (lf 3309935))) (node (node (node (lf 1409359877) (lf 6862900449926877265948) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468516) (lf 1044909887320621064) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 68725987057755) (lf 8781713150650979549278) (lf 68725987057755) (lf 68725987057755)) (lf 8389615723)) (node (node (lf 11745353871) (lf 1080973873006575656) (lf 11745353871) (lf 11745353871)) (node (lf 16443154597) (lf 8781641047976964751372) (lf 16443154597) (lf 16443154597)) (lf 15772475619) (lf 9482770506747171700928)) (node (node (lf 84122707067016) (lf 1112497968739041288) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228243487) (lf 8117306064141126238228) (lf 4228243487) (lf 4228243487)) (lf 136905372803301) (lf 3473719)) (node (node (lf 6510092317) (lf 655411) (lf 6510092317) (lf 6510092317)) (node (lf 7449731143) (lf 127554355527716) (lf 7449731143) (lf 7449731143)) (lf 9372022478413690945710) (lf 3539325))) (node (node (node (lf 1006706695) (lf 8264979100320919928860) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 9445732839631948070920) (lf 3020201997) (lf 3020201997)) (lf 1135030266232520916) (lf 68727329366109)) (node (node (lf 14161191059) (lf 1080969475228434476) (lf 14161191059) (lf 14161191059)) (node (lf 2023575) (lf 7305604285601620901902) (lf 2023575) (lf 2023575)) (lf 15369789605) (lf 3293449)) (node (node (lf 1286173) (lf 1112518859728715788) (lf 1286173) (lf 1286173)) (node (lf 140750441922744) (lf 129752305074196) (lf 140750441922744) (lf 140750441922744)) (lf 1007723) (lf 3244369)) (node (node (lf 88255274414894044227608610) (lf 15570231400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5839167571) (lf 129755660517446) (lf 5839167571) (lf 5839167571)) (lf 2007219) (lf 6198808653873847435288))) (node (node (node (lf 9740061028098481635332) (lf 1080956280149180446) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 909359) (lf 9445399575458545303564) (lf 909359) (lf 909359)) (lf 140202699612375) (lf 9445872513900345131228)) (node (node (lf 83418980840616371454885892) (lf 8264979113515059462196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622809) (lf 8707754993589701623822) (lf 16711622809) (lf 16711622809)) (lf 108203214755541699262988326) (lf 3227925)) (node (node (lf 14832345243) (lf 1112479277846396948) (lf 14832345243) (lf 14832345243)) (node (lf 1035941177416278150) (lf 8560181047596826542106) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 130307900350637) (lf 3359079)) (node (node (lf 8412526040113757855876) (lf 78074452492296) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14295916693) (lf 15570108496) (lf 14295916693) (lf 14295916693)) (lf 8389566549) (lf 7084306412609045069848)))) (node (node (node (node (lf 1106053) (lf 9371810764144247308312) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 90169080578056) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376087579) (lf 140752387571806) (lf 6376087579) (lf 6376087579)) (lf 2089207)) (node (node (lf 147337511141389) (lf 1080958479843557416) (lf 147337511141389) (lf 147337511141389)) (node (lf 417811) (lf 990868890010124300) (lf 417811) (lf 417811)) (lf 8657838173) (lf 70926889590849)) (node (node (lf 10268893319) (lf 1117024664016584800) (lf 10268893319) (lf 10268893319)) (node (lf 16979959965) (lf 7305604288900155785236) (lf 16979959965) (lf 16979959965)) (lf 66527500509225) (lf 3211569)) (node (node (lf 999903581552459926) (lf 11006271524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1794255) (lf 8117459195324550135844) (lf 1794255) (lf 1794255)) (lf 140203907735759) (lf 3391859))) (node (node (node (lf 2483200005) (lf 6420223628153316507676) (lf 2483200005) (lf 2483200005)) (node (lf 7181033517) (lf 122054918258696) (lf 7181033517) (lf 7181033517)) (lf 53332555767837) (lf 8255135803)) (node (node (lf 9597722761) (lf 1080987067146305576) (lf 9597722761) (lf 9597722761)) (node (lf 1564857) (lf 8781650055176219508748) (lf 1564857) (lf 1564857)) (lf 1876069) (lf 3187075)) (node (node (lf 50031738724379) (lf 1044933528968298504) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575583) (lf 891794095449096212) (lf 12953575583) (lf 12953575583)) (lf 128108474212521) (lf 3350935)) (node (node (lf 1297089473536049180) (lf 135804450734160) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 7449731087) (lf 8191345250811324891172) (lf 7449731087) (lf 7449731087)) (lf 141303419347177) (lf 3441023))) (node (node (node (lf 1543626759) (lf 8265006121918684200988) (lf 1543626759) (lf 1543626759)) (node (lf 7315234853) (lf 639588118269378572) (lf 7315234853) (lf 7315234853)) (lf 1135030266232471708) (lf 17249050875)) (node (node (lf 7748434236364146507923) (lf 1080973873275011116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 8707556835206096961550) (lf 3825639449) (lf 3825639449)) (lf 16443580645) (lf 3244301)) (node (node (lf 15944730714125) (lf 1112479277443743758) (lf 15944730714125) (lf 15944730714125)) (node (lf 14228717700) (lf 8781641052375011262484) (lf 14228717700) (lf 14228717700)) (lf 16040943843) (lf 3490133)) (node (node (lf 95119098552483) (lf 1112516666074136668) (lf 95119098552483) (lf 95119098552483)) (node (lf 14295916691) (lf 8560280150977884684358) (lf 14295916691) (lf 14295916691)) (lf 2056403) (lf 8264843990133075312664))) (node (node (node (lf 9740205152083657170948) (lf 8412526032412612132894) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458745999) (lf 8191048000041778364428) (lf 131404458745999) (lf 131404458745999)) (lf 140202699514015) (lf 115457138711704186634747966)) (node (node (lf 117110136283283) (lf 9298276008120105762874) (lf 117110136283283) (lf 117110136283283)) (node (lf 8254873627) (lf 1071934784022380558) (lf 8254873627) (lf 8254873627)) (lf 128108608413863) (lf 3178785)) (node (node (lf 14832345229) (lf 990890334245060628) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874311) (lf 1044919782925271066) (lf 57729796874311) (lf 57729796874311)) (lf 139104127590573) (lf 3228009)) (node (node (lf 11342766243) (lf 7305577260705321746440) (lf 11342766243) (lf 11342766243)) (node (lf 1098999269653364884) (lf 999920069864292432) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980582645) (lf 6862963498122637312024)))) (node (node (node (node (lf 1204359) (lf 8486511163792654336024) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 8781388844198808289288) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832853147) (lf 140753327095916) (lf 14832853147) (lf 14832853147)) (lf 113643749955258445950943288)) (node (node (lf 11611119757) (lf 9150368779262130241576) (lf 11611119757) (lf 11611119757)) (node (lf 1466515) (lf 122055186694156) (lf 1466515) (lf 1466515)) (lf 15101313244) (lf 141304359002337)) (node (node (lf 14429708439) (lf 1117024664285020260) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671697289372) (lf 8191048004439824875540) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 13282196222757233557544) (lf 3375413)) (node (node (lf 2080612377) (lf 999889283538378788) (lf 2080612377) (lf 2080612377)) (node (lf 1794187) (lf 11006509092) (lf 1794187) (lf 1794187)) (lf 140203773485231) (lf 3408249))) (node (node (node (lf 1122437) (lf 8264898035527627112476) (lf 1122437) (lf 1122437)) (node (lf 1342130966160048162) (lf 140746616209416) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 12839366271999406669852) (lf 17114816747)) (node (node (lf 1163404) (lf 1080989266169593896) (lf 1163404) (lf 1163404)) (node (lf 1564851) (lf 9445777877827245113356) (lf 1564851) (lf 1564851)) (lf 59930430971941) (lf 3318163)) (node (node (lf 10404369013426501156891) (lf 1112497969007476748) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819226783) (lf 8781541973183208931348) (lf 12819226783) (lf 12819226783)) (lf 9150666052579048063144) (lf 3293511)) (node (node (lf 319523) (lf 135805256138832) (lf 319523) (lf 319523)) (node (lf 16040845519) (lf 8707863092075386617892) (lf 16040845519) (lf 16040845519)) (lf 140753663525096) (lf 783713205909569566))) (node (node (node (lf 11208302727) (lf 9150593952646429409308) (lf 11208302727) (lf 11208302727)) (node (lf 15906218149) (lf 8707502790911056789516) (lf 15906218149) (lf 15906218149)) (lf 105785658228184424664186958) (lf 17249050869)) (node (node (lf 29139004497941) (lf 9371954890327439704108) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 90169483231246) (lf 12953526453) (lf 12953526453)) (lf 15906676901) (lf 3162383)) (node (node (lf 6241361941) (lf 12013649934) (lf 6241361941) (lf 6241361941)) (node (lf 1630279) (lf 8781695095570539806740) (lf 1630279) (lf 1630279)) (lf 68726792478821) (lf 3244381)) (node (node (lf 125905692598437) (lf 630578719991365640) (lf 125905692598437) (lf 125905692598437)) (node (lf 981902380739747986) (lf 8707863110767084290118) (lf 981902380739747986) (lf 981902380739747986)) (lf 1728691) (lf 6198817661073102192664))) (node (node (node (lf 92919001325703) (lf 9150422816960100646942) (lf 92919001325703) (lf 92919001325703)) (node (lf 130854635823246) (lf 738667310071709708) (lf 130854635823246) (lf 130854635823246)) (lf 9371954918371161129118) (lf 140204578824415)) (node (node (lf 117110136348821) (lf 9298276011418640646208) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998078618) (lf 129751902421006) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407143297191) (lf 3326241)) (node (node (lf 2080595983) (lf 806234503587856410) (lf 2080595983) (lf 2080595983)) (node (lf 12101532530700077023240) (lf 127553684439066) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1135037413930598572) (lf 3244397)) (node (node (lf 11745419427) (lf 8191020976244990836744) (lf 11745419427) (lf 11745419427)) (node (lf 122609976631447) (lf 1153042459476590672) (lf 122609976631447) (lf 122609976631447)) (lf 16980549861) (lf 9150359763266782461976))))))
set_option maxRecDepth 524288 in
private def p23065 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33e239ac7390e691cae3d0872a8d831cdc36047138e6e1c4a383c7370e0d1ba639b86e8872b1e9c1ca40158f4e0052380c7a70e011d5e3b587568e831dac3a047778f5a1e5a3b6c7ad0f551d9e3d6876c8d771e6c35d47478f361dda39ec79b0e791cb63d2872c8d6b1e9435a47458f4a1e1a3a1c7a50ecd17163cc85c4872b1d141ca472f8e8e0e52396c74307290ace39782b28e571cb415946b98e560aca00ac6b900291b0636080148d7b1af400a46bb8d76005235ac6b5002931361d88c4c997300fc1ac4c8f87b632e2645c619191d32160478c8a9907186464142358c3208d20a4c08f0291051604781448297023c0a5414d811e053261dc08d187502d604680b485ff0a6c17f46818c2e1a020a3c08f028d028604580a08c57185431546858c2e1a1206bc29f01ad141630c85048a13186428445018c32140261bc619186d140e30c8502838f0a740e34c358c3630d2202c61b0809101e30d84068817186c20545358a6a3212652c1570192329404c4d4580960fc4270835c9a6f0eec1d1478f883a34da3b4c7690f1d350e26384d70bc135061c583589a7f15241298c529a7b19cc2c446d18e6e1b4269dc377079133861bc83c898b3015467041ef8566171462c872a83cf089c168401b83de006c0f34d3987aa10aa69bc41b0bc134d611582d08e630acc39c87308f1b129423f46f38f4e1bca37ec78d0df934ce10d80749a631b2436ac7a70da934be0ef82309a5b012c1ac4d2b805a3482678c08f19e131f63208682918f31f414748c5918a22ec34788c69a530adc13d4d27892e1102378c6f101d21e943754d25824a2d4238ec7370e39348e1e985e09a43086c63d47978f2e171268fc04102ca03340844d1d871233123c6c78d0d99346e33f85e09a3310fc68bc75d0e991df63be87a70e99345607486ed8d9201de3d386ec80eb01dc00080749a2334442274d1387e20fac6834d1187e2343e1f58d089943186c65046ef8f361bba686c0c90281342e0fc827a8def1bc43d286f68dff1cdc37f4d099a0e0e8a64fc61b193d341e2ac85570bc131ce1be8c7299fb023467e4be187520e9c5f04d058cfa16aa653c38d194d1b7639b86dc9a071e3437e4d018e2e0a2a385c70b0f4a1c523aec7a70eb933fe03680c28813186c2044cfd816a33ee02e80c299f3106433e849b08fd33de02284d906b133d604780cd191533ce1a5828a99e30334212814699df00b404a4ced879a0a3c675c71b0ea533a630d86170905339e30d861708f13396112808899c70a840f54ce1805a01ca66fc1531986032465246f58f1a1bd266ec4951539197e01f80888caf195c32f85e099b701841c2836e99b309e42d74cd784263202669ccd301291d8e3c1876299ab0a7c14e802899a731042b34cd1892a301a667c3a71795333627a838306dd332e09181b101120824147471b8ed21c6a664c7550eca0f1c1c6843e998f08ac0958088998b01241f98356998700cc0ae8092998307cc0ee4cbf892a0f32629c03318a602623c1c7690f051206025835a88fb12041cb847c997b0e641ce847a9977165c2c783a29973047420346838c2e1a0a65bc1bd187d1d263a483948f631b7439b87548c53185431446cb8f361b2a3c9c7930f6132d63708cb38f4e1df2658c3390d4a0d3a17cc29305f132be047808d05760adc0c947b38f661ec2656c08b011a02fa655c417031204f2654c2c7069d329e064813c994b04f4651cc470da5328608f8c9f87a6102264ec73d0f361b8a399c7b30e65326e0fc8279056e08ba64cc4c50bc1325e0cc82a4992b0cdc1a74c918c1a0b646484727868216a2361c6c30e4d0a9614882a48173022c05c4a7582a2057c53a47938f661e72384c7930e11324e29885be9923188c15181998e421e7a0cac195058e06625c2c1b50daa1e9c37c4795970a054c55547738f261dca313c6150bfa0b9431346c58d8a1e542e24c8f89521412390c7ad0e411ca6362872905651dbe3d9876e991b181c158c299056109fe12985490acd09f613e82c504fd322e20f8146990f186c08c83d3080d321630a85f9190d237e2ea84e285db185417648cd8c2a32122ebc619040212c428141358b92175c1fb412f826a0aec09742ed85da17ec3154779919a1a4446f46bf8d7e1de2644c04506b1141e08c8132846b07f4283423184620ae411a4c8785da18aa642c2ef0c55320e10284a90a05320601a8255012a31fe1448c7d8daa1e9c38b4c7b86f6317a63cc7a50e1531de36c87618f1a1d8263ac55118ea006c0e3850509be16941ae85790c8218041ea85e098eb08040ff85a898e7086c0394c718062085c03947118d7e1c42637c55107451c163b4870498db10842f04c6b8aa215ea634c0a7188608fa386c7a70e19319e02d8c6584e2029a631c0a71887310c3864c61884a0e8a61fc035187e025262fc05500e51ade36986b70e1631762a5826f047d316e174834e98b31eb43cb473b8f4a1cea62bc7010f4e1b2262ac5490ac9314e36d86bf0f061592628c2b30e3e1ecc3944c4f824a06d2626c05b014d312e37080a698931b4c36fc7a50dbd311e3d286f0988b1bcc621c7a70dc131063c187690db530fe0e886d70e071e6c3814c3d897e159261dc3c3016907860ec81e1005130e61748132986f07f42814c358232101a0eec4a709d9075e0eb81dd0051) (ReplayFast.packedGroup 6 0x7b217bc38700c20bda176c53505da0d6a72fc035097e397a754c5eb0c4519de31686769d4f164c3424ea587560f2473c80a69d4715442be4ea18c721a0a74fc4191d3b0efc1d14e6b809639aa74dc03504b6025274cc3a9079130fe25f8c3e9d2f39e46264e95890e0f12749c4b70a35385602a8d4d197b399c3cd445788a2115c20686490e5a1dec2b34723873232f423c83430d0108fe0df81f5047d1c2638487229a9738546a54e918936360a747c04102e602826bcc02f1af13a361fa8d569d1710940b28d4a9d133a243d88e709d1300b40b080929d0f1b441e34e8585e63a0e20f814a9b070efc6c14d7d9afa1b1a711c70d0daa15241298395012a10340028e23029504de38686d50a92094c1ca8097012a04dc00282429d03134c6a44e7f89a63652671c04b09b20d72076cce301d939f62aa855307e20fac2f04e7b837a005273cc6e90ea939de20a8e758e5a1d2a739c0c9082a1b02737c2511cdd35ee0648d7a9ce312541e34e6f8a9212fc2b28e690e0f1c1c3c24e6d806231ec3d086d18da21d5265bc24f196d39ae26f8d409cd306f40e84e678e7a1d3a68bcd17088939961e0847a9cc732cc2b24e619a62341a72fc5651882025272ec7a11cb71ec404a4e59882a0e5272bc0330129395614480a91ca71b7c38a4ce5895a12a4014837106de0ee4647412b82563392728c49b08a5393e0058e289c9b0ee46434e4b87720dba724c4250335391e0f181049c8b0fac2034cf1831a33c2721c38319ed37ae1338dea9c830e2c6444e3f896e32226dac3af1b6938f610887e89c77108c2108e0a9c73152412685650e5f1e0c3974e37895a38d60ff81c69c67016c1d880a49c6315241ca4e2f895208040ed81c69b7b0e246de4e2d87763422715c271015138a62a4824d047d389e1368e258a9208fa711c2f304853886007823e98cb0edc6324e1f85b2187a70ec2cb04f5386670c80e89c37114c22886010c76178270cc00900e1385e0648de29c2b0cf40a54e138eda1942708c17b0369383e1e983f68dfb1bf40da4e0d8852109c705c4cb09b617826c5c055005e0dec6a68d8b1af138266af8c431899381e017804f1af21b2436386f30dbe329a6bdc35100b605fc00a8d7a9c0b080425881c69c070e146624e01823e102a6ffc5470ac934d61118d349bfb1b5466145ff8bfe138a6fdc3b30e5937e613a827705a137de369873b0db61c446a6800b18b937d60c7819105a137ce1ed84089b23122c6c84df182d237be066814a9bdb0f041d14dc78206371c08443ff87fe0f7a6f5c17b016937a60678de787fa0f7a39ac2f90e6a17126f2c1c105a1378e0c08417027937862a5823e80cb018c03282d09a9b0ebc6a64ddf9b6e0e8a6eec6f703691b9620a817f0dca04f26edc02103d537666838c609baf19f42524dd5988602a26e9c06b05a1373e1da8dce994f05fc65380a49ba303240744dcf830e02926e6c55118c3023c6304dcb89be352263dc21718f537261c2804907e6040c08481151b8f0b8c0994d79824a01c23d6c4b71af10bde1dd87ac85eb134c64441ef85ea0bdc0f74dc584c2010c0504dc38aa234da6e0c4f706e136fe12a80949b6317f46d84dbd89a632e26ddc3b5031202a26dcc3af09d20d826dbc5550aa617826afc54b037a357a6dac54b072936ce2ed84069a7715441dd85b11a7536c617286289a63033c1ef4c5989be34b2085c255042234c462c410582160064082456d8996136c1a9878f08aa15b41d14daf884e17826d6c5790ccf199c3c783a29a5734ac698cd3119dd36ae3698da98dbe1dca6d3c00b06c9197632e85e09b4b19842bc4da38016029a6d0c38509be32e235bc035037a1adc04c4d9f8ee61b8436a80969b3b012c26f835c9893312404c4c9989a232626cdc4a90a051dce1368c4c85671dcc1594d998c92110a6cbc3d3080d36562a885b10af5364e20a81409b23103c21f4d8f8e760d926c6c4db0afe18041ae4d8b8e761b1a6c4c0410211361e1eb80d69b0b001411f4d838cfa11e235ec7830d7936060648159027935fe133823e9afb1b7c05246e58dea1b940524d7b8dc202926bcc6490ad135de326856a9aeb06f411f4d7389ea0daa630c3bf18c135c61ab8d6f8c0a138a6b6c4b71ad70f841ae4d6980c200a26b3c64d0acd312e1368c4b0e931c342a4826d072a004c11f46c18a9206f436087489acb08fc38987489ac70e742d244c9838613226b0c7770ee1357e139823e9abb1cd417c4d5b877a019c13380b49ab307040144d5787de17826aac04906b9354e26784e10bc117e62fc85230952138a29ec4e50a7935461f0843e9a9f10546864d4d89d20d9239fc5870ed21cfa6a5c0cd028d352602483f306b9351e1c18cc49a7713d42d44cf9882e1e92670c04f0149333612c8cee998f0eec1b644c9899213c425a4cc1877a019c05a4ca58a9209b41204c9184e2313263ac00901492f862a382710b111eb627a836e8f57019c39c47a7872e31d23d2c03319491e861d28d3a8f370e9467047998bd632423cbc03b198d1e1e3088cc083bb18440ee44ef8c2213ba276c61109d90fee30983fa8c431834310461f8c1a187a311c60d0c4519e630786788ceb183c33a46778c1e19da1b0c35106c10d961a88364854f0a4415342a385220a8a1b1c35106c51dae1d28be08e730eec6664737877e)) (q (ReplayFast.packedGroup 6 0x24227e4c16d0293107c0a44fc784ae159270dce1b07453f1613785869edb05947b64fc386960a3a7e0cf251e6d37c620f8df09f7f023402e803d19a93ef65b98e1716853eee0ae815302c22c727dcc01f02993ede30c861b00ce0dca7dac3a9074e3092527c4870926293a7d9ce5b07913ec630c83729bc306f46f04a2d82c23642504c9f91412385c5164dfb881e152c6fd4faf882a103c5ba4fad853e0a6c0a544638b5619c42314fab819a059c02382ad021136be2148dae9e6f123c79b4fa987523d327d3c39d0afd3e963a68f3881273af40494fa3878202d2154c2a900353e861cc857e9bfb37f41e64f638d6a1b1a69ec3b31a793396156801a8f671a2c3d945d18ba233926bdc3b11af5329e0a88ca68dcb05543724dc99b9233123a4c24d0e913ab61398f629c2b0df470a4e5f84b6397a35bc24b0d6d0cfe19f8eac994b0934652479985221e627cac4b31f29041e01d81068cf30ca433c4ec387623b0a670c50d19c13b8e1dd8ee29d530b647544d4f82b2353a3c3c50d0f0d3e7e1e08191068202d27cec04506ad045e17181168993155c2644c8f8c36323a7cdc3990af93e6635a86c700e53e5e047841f1a6d118620784609f2b190c2ad4d93852e0a4c6c947278e4e16927c9c4a90a4e30da7c8c49307953e3e02280a081cf04940734cf582d233d27c6c38519713c8e1d283791e453d6e20f816f08a9319e02d83b11eb6319a314c2ef0c513e2e12c87b19e9a1ec47ab4f898e9a0f1237ac3c70dea385a7c3c3b90745393e3a586df0e9a1c341368e4f014d3a561d38e94878f0e9c1e34f858d8a1ea43294e1782a2385a7c1c2610afd33c60b28cf09ba305446e84f819e4a1e6a737c0311cdd3dfe01882111e8d3df60378f7b801607427bcc7030e31111e1f584471a113dde26c8d2c9eeb0d4420783ad0e5939be10b8e6e9a8301246a040ff81fe006a782c43f074e1d847824f73824a1f3a7b8c03f070a0d5a1e3c48f078d3dbe1d58e708b5b0104050440587a610122d3c5ad0732169a7b6c0cd028935660358d588b470464098459f8b3e168c1d1476d8eda19427b5c5f105491af62a481bd0d7a15927b4c08f011a2b2c0ab8ad69e1b17ac78646798d1a18b6316867886770cec17f4f67811602fa739c0371ce53d961288a808f6718b4194871f0d861ecc3d786790916194a3dfc721054506260c487be9ec70edc6ea8d5e849f093c1298bb099473ca46518f569bfb37f43a6462b8bfa18aa395c05700b21caa315c2e50c553d8618984549ebf054c0b08b7c9ebb1df42b34d9f8496367a466c5fb11993d6e64e8d4c9eb30b1c2034f5782c2025a74bce970f410b6e14482db05153d560bb8f4a9ea705b40504dbf837a3172335c0351b7d014e33585e080a301440294f5180ce00a27a7c26d1ca7029c72982889e97010c7a54f4d892a0f2a7a5c25d01413d260af8c4e9e8f01541bc8f3f0f353c560928f14825700f40954f45838e00a22c5c0670ea6162c3b483930b0939d673a83c48307015c0c180a49afb35f40384f438042175c1b74c7b806231ea39fc3af0e7e3c8a3c8c5870e271c4c3c84f4180c20dba280c4a90a013cfe36880729e7b059c6784107819604a408340a784da029a79dc4dd099a17822c5c3bd0ea61d2c3b4874308c6117c0bd83f9016a0dcc13384e50b153ce62438f37874e0f2a1adc03f06b53cd6149832b0e6133860f984ef894e13ba0c2c18519c13cce1e1806709f20dba798c3a907953cbe047842907453cb612580948f6f1edc33c4f2b89aa09846ca42af83d2006c0e182af0bc13ca620a815502793c9e126854907963c963be8564847f0e2465c41dd847e0772791c05506c93c8612c80949e3f0f4c78ec11f080d3c6e26a85809e3303541ef4f178c020fda78ac21100e93c4e65180929e23198c2c04f0f82c231de63b80969e1b0b643104dc180d637026e9c0691ba53c2e0c6814c9e1302140974f07808a0d72743ce8700e1014e02987289e0b1d441e34f038e3e0a92780c6d100e93bfe03383bd06d935ce1dd8d729dfb0b1c15b81329df70db41dc84a29bb7005c6ed4ef986ea0f2277bc02703d53bd601f835c9d7f0ec475f4ef382ea0412778c1770141392e2048e4b080d03ee07d80f300513bbe6a98edd80960d7208bc0fd1db9044e08b811300513bb62ca89069b130a6414f8d88917f084c45f46f58dea1d42775c6d50e9a0f22774c5b31d453b9e262878e9dcb04740144ee389f20dca770c39d072e3b7e30c86170b5d3b7630482b08edb1db43da4edb875602a2483c511120d3b6610d821314393b5e1ce85b30af1387e2f58e1e9dab1b0c3d747338e661ea2769c3a507913b461ce83971b77186430b85a49957013c039491f80d20dba484c0470201145e28b890906f628a2484cbc50a2f0ddc1be8a228a2b36ec6228caa8a2314444608515123d144628b8511117d241e45789070a262422767c3e11d953b362a383a90e593b2e1e6856506ea12dc1ad446582f60fe42324ec982b6105409e4ec782c63ae463bcc77087d3b1620783a707293b0e02d83649c0f05447034ec182a6096404b4ebf80b60d8a6c0c4151b013af63d883ca9d7715241214eb98066058c0494eb780aa0d8a75ac5951d6708142814eb1884a0522757c02919aa07fc168463d8c7618f41d14ead815e066a755c0170042) (q (ReplayFast.packedGroup 6 0xe9435e86bb096e1d3c77c8c8881bb0b0c15a80db025a42440a2803104221eec018804d0532049403787b90fda027c36487cf01ba39ea2efc96d12520304033898f0bbb0de483540ab81b602aa0a2c0670181036e02282b505860a6414f8171210902ae15a82c1045a01f41319091009a0b0c14d829f025a036c0608067015605142ee82110062177c3ddcf4712e1177e0af8f728bbb249c4928939125a173e1a883a51ce5036e04f807da14a4244026804505820ad47c78ef1133205ac0b8807d045a030403380ad01b60b0c15a812d092a173c2ee892512e2084401883a506f23cfc73845dd837a00dc0928927125a03241a883a50d6a17663a58f4c8b9f0ad4160822d05361fdc3f487bb0fea08f41089099124e0e9473b83ca81b70b0c15a812d12ee24d40928e3c80fb3e3c0b8816b029e01147789091009a022c16082bf0586423c02e807d00f2064c13c8f9d07c206f406d898912ee269c6bd896281b7125406d896b12a205fc136887081b706f414c80370b9e254c4c0826d06a21dcc3fa88c90dc2036c00a45cf8bba17642e785df082a032421f875b0dbe311c35a8ca706a2412a852c2491331428e01790a184363d1a84fc3791af1427625b8f2690af42740d3819f10ad427640581a30fa9257e84e80a712bd4276370909b9966315284cc92d0422263a84bc37519113a5e1368e96a12b0114130908aa1270fcc8434965896e12fc11f8964a11f022c84750918116011466a508f807235a2846c3ab1e993eb60de8d7b806e35ea724c2bf05860a6c14f81451c923eb2845c29d0532137c0f64d69853a0a7c6b4502b82da40aa844c29d053e00ec6b4508782e63622040c05d20c101f603e808119a942160998100a107098c050508181921b92815c41f1f593d1618a801a9d37019c1de808d20560dbc64784f71e89096e12d8e9b20ff31046ff507d86fa30227ecc067077a02347ec507b842e01d27ecd02b1e863f62766c00d1d991bf637e8074a0f30fcc6a48175083237a41d184550956014a0b3c0cd05fa059a669c64919a541de1c18f769fdf3fbc5f644af895e140a83ac9b10bc13fbe2458bea9f0312dc7c04ee79fde1d2a280c4d11dcd08d611a85010bae07a27c0c5471f0140a612d9028a0e70fe41ef507182ea19b466283f31a9215b41cb8454a0df33146a484d9071541b625b8e40a0d701543cd86d11af141a60c680b49ccb10940c68e649f7319242224cf9830233e2712c1bd1fc63aec13382f31f7202d26d3c425031a051a3c5c4ab0ab51cf62a383af0b0e1e243c5870d0e7a369c71250679b6e40fa832c7070ac93c961288f24a0c712dc7344f258a9212fc79283c4a0c300fc66a4e678daa1d3479b4db38bae071c6d983729bc312ac2ad85c909c5161624c83ca88b7116c2c247918a961e446f04d4d86ee0ea47d980011da6399c6a6505f86ee2e5282ec375096e32e2809c3772025416e3be8dfea0b30944734497992fa25e4168505787520e9c55b505582a6057459150538aaa1a02828c46b080d3abe0ae8d3e80a7196c029479983961e62081c3ed019e040a63ac17f18ea3ca2101ceaf04060b42827c49917a5293e5278a41091a2922826c18115a1412e4ac895b0bc141261ce8454a08f0ea4586504582fe3ca2821c3050211410624c8a48a07f19b42bf503d830e38ca81dc3390b5540e610b8e68970730540c68b82a06f10ac1d15035891a0f12819c06106e135f66e9840306e5013e0278d7ca063185c2d3502f881e10f2816c3930879368e04a86db0da61c4436f8da31c4940ae033836c9a4f05843268d268c1f183c308858492130ab4484502987523eca076c00f037603b2813c6651eb5409627283a91f89401606590049e27054c789901ea0470d2c0dc5021838600a280fc1531bc531fe63f8f209cb7396c769501d89322f6a295c52b0b71406e7758e56a0330e9c617501789320f3280aced119d11d8e2cc85a10a7d15ae3b1856a88c30fe40bd84609f1338c47c4501389d2146a781c33504f501462f880511e0530d61e98c35020140460928b40a01f151c1d7872c8d0b0ce4342500d890e0f14762874ca01738c43a65009881e38c2803c4ff06e54016066819688a305cc2285003883205dc228450782ee400a171cc8f0212040c1718506a00719947285001838612d27ffc549049a159a7fec1ab10813fee65f8c0a846f08dc1464ff982e23d2a728c4191ca10c4e18981089fef19fc3234ff582e611527f9c5a106e537be0b28dee9fe31d3c1e34fef882a3b3270ec2c71c393fb663c8e289fd70a6414e81ea9fd313a47e24ceb879233ac1444fe7807604a406581029fcb0b140cb4225844a087c168426984d209ac35c416782ce052a44dc4b718a90a0e14382831135363e3a580011b1d3f8e2a482511ae93f863a987691f8906660cc8f0c99a3123c6684fc58a963f126adc28b02f6356a7efc2ad1de53f7613b8cc09f6f0ef47db4fdb8f0631527eccc8f005131561268c549fab10547ea45698a9239a438385689f9b0d2c7e68d769efb09bc2c44f618d963df268fcd1f02ca107c7b08e8e9faf03840da4fd582aa10fa110c277032230ea0f3c4151e9a3b343a5414d8442079a068c0d102993f4e05b8a889fa305b420f84549f9f11ac66046f1824a385c0a880c90de13f361478fcb99661c5a484c0cd02ce) (ReplayFast.packedGroup 6 0x35d27ddcc550efa1e82727c0791361377e1d58e4f079129d601882110e0d037613680dd0ee51ca6136895c865f0cbc086872882771c340de8e31002a04ec75d48dd89b6377a237c46f18f922d6299834f058a08ba434c335069d210e7dd8a74907b190463645d38ba60fda10fc03d043d10e6326849711b910de1248ba4886b10dc4348439086a20f221bc8b5117610dc421486990d220fa1d0c3a100513d961cf8028849f093c7b28aa294df107c20d80d68f2b00e4778422d845a0d3a10fc21f216d056e3ca815516fd055e0ab815b02b229ba0abcab102ae2d6253aca7514c942e67d08fa708fd231e796824b118d219e34a868b10cd0e063a0838092e3070c2f04869916210ec45d4863866e065a244c48912e12186347886890bf217c430868910c5401e03583bb200d42de0e081e89c2740cc1b683bb0bad19de0428c3883f71a2445e41f783f607da196c631065a19dc3da824d1c2542d67598372a0b715641d15005a0b63a626e4d0051b9111461f98450a1671c9c75050b18756393c1e5508d875605fc05286df0e964232857c70d1c6209bc856c0131c5142ae0c38d9683ef07dc0144c6f811a0f0c6374d17892a345c738507fa0fe025a854ce130f3d0756018806e839f075400281ce9bbb429c6ee8a18a14f084c1088a42a14b2e340c38ad691bf0fd478345c98b92237a84cc4ad038d40e62ed85d5085540de01890388967071c2ed85d5096640da1b4cc8f00520da4090840a8b5b05c42d6422d858a0adc116473f8a961cfa383d0590e0e31526efce3b1bbd3dbe1d58c751edd15be71d856f07453a762a88e9ca11701247058358a0d70e5c2b6504ba0b63cc2739c0551ce5410e6838e9ea04709446af501589163b1a399c2771875052e1eb83d5029516b613185ac85f318c4328873305f1403e14c82e105a1191e07b8c8c87330e5c1cc86469fe70f1c73c8dce9be300fc6f84f9986a201541bc8f989f5b373c73c8f3698bf00c41088c5e9f4700fc1c2806101113dce1088ddd84362eba6dfc1811bb91e8e34887a2905b012c41646f1805e1bc26dac3511b692f861db8be092db09246df44cd899a25b26a5c0cd1a953d46025908a9bd310846f44df3877e405219fc115067d327608f8c9c823b04746f949c180f227020f7c29303dd162e1d9858a9c3300bc70c42af9fd60aba625c24d18953d1e31f83a28a2b03240ac85149e7f18141fb45d9874a17646484ddd9c2e123c0a881251bb93be61a8900e9d9731dc36d86d507c21e0c3a68eca9dd313647c641e583ca2542743c38919ed31d63a68c750e9539de018821100e51fb602287ec92db070c27c896c9ce70e941bc8e868e5f151c3978dfe9c93176c2714e3d84ae074239fc4e904de1cfa715c5a50e4e31f2707c5db0b960fda6cbc3b71c55247e48f8d96993b11ac6cb48fb993a3afa1a0c59906821a023d1c6890d1e23ea3a0c7410f45347e1f98d1e8b3b167410284ae82cf10a40b34df19f1a0e1403085d1134d2e160ae8b851985368e01f897f87e625fc7ad4d8787860e8a3a8c487081e10fc3b087511e7135ee25b8f068aef3c1c7c7857708a9349e7058c889a2700fc65c83570c0a12ac27145a9877e16bc2d4867d0b7d310e12c826d1b450916621824499f7098c77845d98dbe176263ac6f30dbe31d265ece7d0745329e0c6847e9943022c7ce8c5d9a263a7a60bc2630cc63ba24d6c2591eae1b6c36c87830ec2359c1c98d26934f3e346b78f70931f11bc7f9498b9c760e8a4c4c16b1e9512c602e8fa2840308042588504930305fc719497f82ea03348218df08e1317ec707421d85461c2410e4979891a25c24bbc047055a07b2244c489181e121c5fa4489891212345f54971982e2fb42498c0692db154c25a41438236050c07a8d8692d7124c1e649679c163e324b2c4191b06328439b496392c62aac0ae8b5292c7057c0b08a6888db11b423383a292bf137c02581e88cc319847744959892e408a1edc3db023a035a4aac24b1ead254e65e8f22826f1b547908007026d254603383bd06dd07962728fc481370b0415a81e50136135411949399d321d347d9870d126b001462e429d877e341204dc29d053209846e2809b03d9079614e8299008609840f2492d9cf23242494c08d053a0a7c7a849278aa23a7a416c2c1056a08cc4164925849600d47d948c9842639a2438c66301b520b614e829909be07aa3fbc3f71e0d1fb6269838306b11eee1be8c708e1706f4124821101073174137870b051101e603c80c30106020604680808f671ecc15147b9811a1af61e084190745177e05180be810701e405f407f810601fc014419399f630ea0a2c55101b7134c2bc40ab8096097c845407d80b609b4752407b892a3c9a03cc2c1056a0a7414c9091008a01e412e81ed03ca136403d823280f3011484882c1057e0b0c03e80ab00ba09e40a2819300f2036c4b6895512fe09b40a8817f013e20b203cc299053e05c403c810081b74244055805d028a423c03e826301b60b0415f82b5058625e44d689671f5a262a0a2c16b1c91036e848805d211e013406d8959075609b405380dd98863f8a06dd09100ba013406d84b712ca322413683751d49036e1d2895e8157424403e826301b6177c05582b5058208b4852804d01ba24d44928939205606f401b892701920304033892d06a2)))) (q (q (ReplayFast.packedGroup 6 0x8447cc458f878202342b5c42320b515a612885688a1f33447f74497857632a223bc03f084232e479f835688e7023c20f8dc288df1354550446d992239e474c4467874e40d221dc5ab191616921f3c4211e750d9674e835886830ed42078c4a865f3e7464483e1096e15ac221430f84b2183c138800118fd0b5e1c18d7285a732cc3ae84930c9a40b46b34291884a0f04653421d84a6361479041f1823e41420d1c549216d044615c8d9a821b10ec1f340df8832114a058ceeb012d02766e9837280cb019405a40718d4a044404582630b7601c465d84670d8501c6352811104c60ce4184830f062202c406f825d013a16fc28585bb0b2e163c2cc85930b06022c1a782eb05ce0b4c62d86171c9e07c41ba8531043a32ec20686c3084a3a7c1c480c1016a330400f8021009a040425a883d0c160f8423780710346125414883cd06821d34236875d021a10fc0cf881c8347064c1488341173e0844236407197d62d24017812500e211cc36386cb0e761d3c1e6901d03460e941b2832f05ad11ce3cc87dc88df27ec51a8a23145228ec50585cf142d11b641f819f0fe10d06442862310d90cbe31187de85af20d443b889110f21f9a151cb7d02a22d22148c2a3103d08762378cba83e31a942df8339069e0bac17385bb0b26150c04586171c9e32ec36186410842350a0c9c49717e9044619c86a5069e0ae406f80c3017e0444342827b096104462cc819281bf0ce4352834f0576037c088868308e632bc65d41cb8be6072c10e41118b2e163c33f8f2f032d037e19c86a502221a02058c0df06721a941a78caf057607c431f82910336065c0588f2e8523037c33f811083e31a0c34084731975044631f864106721a941a78caf0d0a11dc1d140df86220c3c18083390d4a0c240f8846d065e23c443f885311ee1f1c14882d701be3dac38f83410baa190431f865311d2143c47a8111057232c2329c6a50b321a146f6827c86830d0434088e90b2623d4287c6110edd11b618083390d4a316c0f88809065f0bac65841f186721a9462d86530d02164c1a0868306220c3c1808309069e0b4c17387bd03e232b423641f183e221343ec88ee83e3183414881f110aa2144417884f1072212c3b8850f0d2a0cbc3ce8e1e83e317ac148860d01be0a9438f81f1114e21ac44c876f83ea0cba0f8c5eb01be0a9438f82910c1a1dbc43e88e703e20cba3dec7d30f7a11b43ec880688db163c236465386721a943e88cad094a128c329867f0b751dbe2f580df0a1e1dba3e8c30f06021f443ec87d3034e20ba3ecc1ad03461f823e8c301061e213c43d819f100d1e663e787d90f321f423b8c1f303ea20da151c887033e216a088c5931d4e3e1c284410d83e618443c387751e6a043408888030f0e1dc439082a290f317ac06f876f992e3aa2311c50d0f0e1dc43b787210f3a0a8c3118878854717cc0e582a28b57169410285aaa18b137c2bd4c75875631d41e54c698aa216c42d24c4384b209b46218549000a0004634451584da145246ac03f06ad234646888d4a1871404637506784be419a860cd49008e354a4bbc41d0c7a11524b8c6590cd2367426f83ef12e225da17dc5e105f60c7275ecebd0cd50e7e7b883eb07e23e340308385007e0e5c1cf841d06d635a42e885e09d47164c3584e1b9d7a3c82687c03f071208fc1ab84c709ae0fac3c7805308a532062d88ea2923b09b4640491b87d61e3c70d436b8c3618641b548fd9236247434b88fc91cb13e480048e38f1e343a470c6630b6e1602469c2bb056e066a468c8e111a61a2446848e18d221a3447048d591ca235434b88e292ff01244bf4e9d9c763a72227c419093625942274fc78a923f1a4bbc25f12ed42de85b828898a30924628507b86fa41ea85fc3a506f239c2829c2c5056e08ca78ec4711e393ff617f831c814b00dc06480a49e0b121c2078f049c1309cc1288e089eeb022c6f8409584b20252785c74d0daa25521c3c061070e0222772c4852095392e386896c82170de40854d7b8e961b7c0534d2f826a3c1a68ccd190795235e1f083c484731ad411c8d4e915f032c1124047819e011a1f6c3fd06e5011e0238175055a0fb408444ff91ae34bc457406b80d613fc1b743c59a320f12682c4e918a309bc3c8473d89d209bc39e44498786112249ac60107aa0fda22ec2710ef61e143c1845d0e8a1c743a98be105161a4c7984113822604c2226c3891eed11262258449089a3442223c3f1088d1ede12589351e591ebe024835d1bd22372387c3bf0b663412193c291064e31442fe43e781c60f9a34ec69d1d411b0e19c8c7c8ca7249c829846c8c533ff43f945fd8be20a8a2fdc5fb0c5107de01f81f70cbd0b962fe82e50561188e2f386228243048477245c187a6392a1f3c5ef054a1c9436187570f5e0f9c2e086528d830df474c46bb87523e4214dcdc509be367473e844d1f0504ee1f08d7a82730a6c14f84251e15029612881bd0d8204ec35d86e10e1e029409c8eba8e573dd436940958a8e15943bd87850dbe1b74632800101291b9e4b687110dce3242307c271076e394a22ec3a90a8e1dec3a2860f0f0a1c7436f827117c23194054828b05b60ca4766845d0e5618cc3db4767894e130e3b88767098542f63bd8c7912d932d662a8cb5014d42ee1098e529f9709b462a8fcb051142de38b8d758e1a) (q (ReplayFast.packedGroup 6 0x325e045892713a623dc82183eb008a10640b98e8f019e0c4c7fa4c8b8116249c5d84a018aa236924cbcbaf17621aac56f49478d963fc243ac3a506a22b8c56683c7082e402a435ca011c2e283a373c0c10d5715442d8886b078636ea325c07b0dce21d43558e09128e265c02d864b18ff091c3ca4947928e285a63ec0b7158d1aae43a86ab04ae25b463cc71118f21d4c3bd8e991bfe0dd471f46ab90ea1aac4a3c5dd165a3a3c6a482471f0121d643a80dd176521d65d98f7f10ea28f23c5c5c90f161af2373c07b128e31f460e86e7176131f63ac807a98db00e467d49478eb2251c5808c4d95fe30c605b8a3a96031c2c60e49478eb22ec243ac0b716011dd66de8afc8eb3011467d46bd81161af235ac0b715bd1aae56f85c3816e285a25dc499091e30c21fdc64d1eba3d320c1c1830f35061624a83fa80f712ec0c286ab00f612545408947128a0fea231c17b08c512ee355807b153906163558aa300f71ad42e1818509760e945d7823f096e01ea398c49521611ad62e187310d691cd6124826d1aea1b82398c3a511e23d3235ac1850c2702dc57f45c38c26170a325c27108ba41747524613981603745d545c389820612276c0b71609130605b8af887f70e941a883cb07f61d320c2c18503eb028c060418598da06140fa8a1709770e9424a83cb0e9a1d2c39d82938e1a32cc12b8351037a315475d84b7052632241fd837506c31844309836087f71c346598257037a152462a8fff1fc638c475d8e5909761304325826b08221cd20facc6d147606163288185217e1d2c39d8f230e9a07d41fd42438526090a1fdc6110e1a32cc1d28351132e21d210ac3e11fa907d602a8379217e1d3c3658d790e960d4448d835115be2cb45b28cf11bf62eb20c2c6511761060e1bc805b1fe600c41d283510e961d3c36f873b0d6a1b2c6268183030a3c8c75b8cab0c2207d410a87310eea1d641fd85c307a23be42764c759a862952636cbab1efe28d252acf0711be355a510c26f1c51153e2a783948f27053c1f083750f25264e0928b48910b0efc31e88848d571aac52a899313f62882625cc6f081a02346de8e9d1b9a3bd40ad8d5093f736f45504993932636f401c8495210602dc0b58afd18ea2dfa4c9c9fb071632247ce899309b60f542d683f694ab1aac54e8c0913f7098c73f46ab93f612543558a551b7a2ebc3538abc94ab27ec510ca810ca22782355c6ab1b7a2ebc24a86a718351aae3558a2106ea0bd2510c3a51ce228843a6870d0ca225b451e4a21874a39c43a786cb142e01546bc85ad165927ee4fd8dbd181127ee5d58c0d0e1628d24c9cc6f018122161df8dbb0f5331b41d147938c92345a368c1251ce51aae24a8baf0ca2294c353c7931e61194685f86d1105d18be3ae8155082a3964220862f0d8a1ea432885bb84923f0a2a1ccb906ae135c2638884845719b42bc4223878201e4104822b04460a246fa8267106915062a48c3c8a13097c4b8857e85f725e43a641c1a1361d32094c389007e08a404484d906b603e43cb80fb07ea0fbc09480fd0382070c28485410a8616ec30a86ab0d4e0bec168497999660f0c0468e3118aa3ffc20684b70c920d742238d1092cb19f424f41a384ae068a48dcee71d3123de1f884d71e0d0e4602d83a51e9d004e009839120ca074247ac26109be21b2478cda90e9523be74e8f0691d331bc435841b083a239e7058e40914f09341bb873c912316dc6d248879a8a0f0c046835906ae133c442c449088e246a435c55118de16c41e1808b124e21ac28084f10af236948598c68889f199422748838c3240c243fcdd7090521f66b7838b1f3921ee25b8d4090f3106474848779d1e0fcc0b98e471a91077625384c303b915de66283f302e63524835857690eb09342a48e311ffe31540ee84130822193c2538d6090db3c1c1f08f8f0afe053c7dc486b8aa20f0c04690c31b59216e1258fb290af098462c8e7f071521560f4801b038618242f04853819a012401446b5852a0a5c35a42e197622a0483f8bb28563182417082b083fb07f42938c8a90a335c465c42858aa60e8a0d4c88310de0a1443a41a190ae06a40d281a10fad213e3028d22909b105466f484b870620f64a884f31d3520e677181c681e303340208def028e352c0cd811506060402075c0f1000603aa41bce79215520d667e80be8d0731f47a38682905f0de462f481f86fa0f3240eca530426287a404cea30d65201e1c28efe90070df465f47e79da6363c72d47939c961d3222ec54708ba159216ec5e505b919e60bc809f0635187e609818715fd0b7616e861f0f2619e23f0ca3b0fbf04945a747dd810e08ca3ecc40f074e121c7c445fd80f2264a2f8c5f10bfa3b5432847d382d6420a1a7c2b5069d182e15e860a8fa3179416e90a90c3d1f1e2478bee864b10bc39642f9864a0be23dec2bb059608ca391c39d0e451a9616186a48537425414d47a780c2384a39fc37b0e7d1e6634389788ee30f6478e406b877601aa3b7ced10f4d1c7e1dc90788d87094471246a5857635f2342c49b12c9039e01780e68d030ea42c2467f806a40a20e5c50d03e6072a329c50d175d188e19a903a869f0afc1a746179f06030a305c2c9069d17f616a85fc8be717cc52a422d85ce08b22f9c21b042628822e7c61905920b3430b8cd88b57125463a4597837a) (ReplayFast.packedGroup 6 0xf1458785d98aa2371426f8c591b3a1e4c7c143c59e562bfa0f3c129092a0e940f38c1918de371462c8d9d081a053c114c37511ad079e7958e871476136478383e1092a0e9467b83751ce21d343ae8fd50e9e1b2c7958055213e3d2c0b8816b164504a60948b071e562c12094c0b701de215c61340ef9e56302a076c6ed1ba101ee027807b01da03bc52c8a9d0bb22a92077c0ef03ce016c6048495211a04a44c48b9083cf0e941a88b11160a079c0e5c98915a904a64968f3081db01ec02783a501da04a455d8aab157a297462c8375125a39c2094caa31b7a02ea076c12901de03b424a8dc518b236740a7837507c2332437481cb19222bf20e5c773162104a660480ef9d0e0302076cc330bb22c3a03dc04f074a0d4403c807b01de072c24a83c519fe17c4798874d0e9637ec025855d1566278c26c838900ba04a4114835b0cbe299c1f0812301d917c62ae8495157a2adc4f484d9081e0e24094835b14da0f840af8d18878b072c24a804f00f603bc1e285f1128e2acc55a8dbd13c517c6560864b13d10f16027807b01de33fa0e5c04f00f62a74077c3a506a203bc1e2878d0396079c3738e870a85072e07783c50f1a17c40e5478d874a0d4402a90bf0e961d3c365909f0f1a079c6fd8f4b02e2262458f478da17e1d341d2835120123fe45ae43c581de12541e2878d11d2060c61689479e62103c6da874c91d33a1c51d84d91dba0f8467b83751d0e37140a78f05146d1e361e285f1030630ca2f8ce8714790f16077835100da42fc3a583c50be239ac6fd8c2c8be3015485f874f0d96427c3a5874d0eba0de41a885f11bf63fe45ad45f1892a136476e83e11faa37147fc814f1e0a05ac58f43c580aa42fc3a786cb213e01b41e28e6b18650f161bc8c1d09b23b741f08dc51ff2053c7828b5c839702dc52940ef81de072c05b8a4283973a1c51a40ef9ff2334402a8379079a1d3c365909f169101ee02783a506a201ec1e285f1092a1e3455e81e714f2063479e8a6912c617744f284b104ce3cc43a987690a8e161c38d874d0e1a01dc659824d1e4e42bc5108fff05120b6c002800f0862072c077478d809e01ec26c823f018504a6046805d025117c6027807b153903b603b870d1442001407643c5809e01ec1e0808d074a0d4403c8a9d00960f142f88abb129a2af44f284df18b236741ba8e710a9609bc3a687531cb20e543b48a79081a16240c683a30ce2021c2aa825f09061aae1e988548be3012c24a808d039201e426c86ab1582279c1c4805d04520d6c04481291e620f840918a6b0e9a1d540af875d00ee1bfc4ac81b9087e111407584130be11aae6de80c2878b013c67f807b80f60f143558c09078a1b9e05b83a506a2294c0f386e39312283a355c3a506a217743558ff916be079c4c48b208d573fe45a943c589b23a1c76e83e1074a0d441e28a35147a079c2a1c98914150f1602a83c5092a42fc3a6874f0eba1b2c7ea909f13123fe458d43c58bba029203dc07b1832060e6538c5880f701ec24c849509b2302c607826111c101ee0c183c1074a0d4426c80b719ee3b7451a8a3d14760dd41f082611b8a39c40a7874d0ea6345c1e2854b04de01ec3b48649081a282c2c48f1b031a19c42db878c83070de41d284d91dba0f840c18c0b1ce21d343ae8fd513122e020c1c379074a09846e2814f030639c468b874b0c921cec7c18f1b1d6e15542db83f9094a1c8a0c1c05506f20f343a786cb213e02967fc8b4880f71d746e2814f1cb210542a284410c923e0a027c399154201ec1cc85c3009e01e4540854314b2016c0528fad153d029602d8949074a0d440c189e1007e0e2468e823f06ae299426b83eb014a3764539454380f202341e189491efe278401f83890a85140613288d8809f01e4540850115422a8c1d28a590dc62a7c3558e81030e0de4018804f024a2992371ca591b9a1aac5398e8106f2381c532450195422a8c115c3c30aa216c46378dbb0a0208aa2e1c3990b862a945408aa10a8e095c7bf89e1047e12dc85e85648d5727ec4f045c38732170c540464b9b7a2af22e1caa3154a27ec38589e0873301ec325896107320bec06e805b1f5a2eb217dc9610732170c1d282fb016e2bec57e848f213a08fa17dc045074a0d4403c8f7f146e27bc499848f05f60f2a2e1c39915be170c03c8045192d0e664b086e707321aaa2bbc08b0aed0e6604580790eb2304c60c89d3207a23dc37086e30de61b2c4178a3b0712347411f8f9d169e131c1f58e170f1e17846838b81074605b4687805305fa128c33d83988d572ebc5d880790d5636f406046e792c201e44cb86e715fa30644e880b711d11b9e03c86e7189a1aac6de89ee8dcf0de43738c13128e20ba373c06d00f21b9a4b0c96113b6037402d83a5175e028c060823f191712dc65a49db92c2022c74f854519161cd639a877292c3276c65480791efe32c44f7896115fa0e246504cb1808a0e941a880b712663284657c37519570bec1e44ca9975e01e46548a17016e0e244ab8ca0995301e40368045192e03023d6c54502e63a3c1f98d492092091c3d64c97874a0d444cd82fb0f35276e045892700f2322c64b8b0f13b63284653c0b70715325e03c8c970116249c20c83a506a2274c5a78037037a328447b83750712410c51d83eb00aa427c36486c7002a1cec06290731d6d))) (q (ReplayFast.packedGroup 6 0x2cbc6df80ed1b162edc1f088ef17750566048835f00f6142c0878ddd074a056401b80c9049234142cb8a45148e305c52490170e9a1c043744159808227f45aa873f18f62d5c3658c170e9e405c5ac410f821e17c40c2815921461e843a586df02fa1dcc05b8ad282fb1e843a68cb30a160d7c3768a1082b306142f887a10ea61c6c3a686f30eba043c85183a506a210540ac8e591b02353c6c9832b092a3dbc7ea817d07c60f941068e310c25083631a8e310a9a08ec11e893b05120b6c3bb820d0d7106162f887a10ea61da42858185074a0d7c1498c590bb23a5c1c580b71fd22b62149c1850be21e843a683a506a210543ae8e590a8a15820f7c02f092a1b420c2c5f1021e13ac0c281ef05262da46ef80b715990a4e3d0874d0e961cec1d28e97052602dc56b45ef897e3eea0f7c1ef082a0e941a883c5176107be3d0874d0de6353c1a883a51cb21d4c38d8213049207ba0c2d0a30f421d34659818514222814273c4bf18a9061685183a506a210540c283c5143906163d0874d0de60d441d281591b261d4c35f871b0eba084c24a8fd507c20f8c1f28f07096e147c28d860d09ce061431744eb8be2043c2f784eb16ca00dc13180b7092a084c3d0874d0e021d741d28e97049234147348ad9096e154443644eb89d63dbc35a45efa1461e843a687010a160d7c2f78a05006e084c374c2490ca341b473445ef80f2428c3d0874d0de61d7404583a506a239642a284eb125612547b78fd51c2e27ac1f08a1b0dd23c1a275c7a10e9a1bcc0ac8d9306a20e942ae87530d7e1c6c3ae8213092a3f541f083e307ca3c1c25b851f0a361834273862e83df08f41444199806e39ea087c5f1021e06640208e970f5a1e843a6875d00820e941a884151cb215142b08e31028302dc565410f8be2142c0cc8041074a0d7c08789f31c2a2c942ec8b23024f41b47dd410f8be21e843a6875d033201041d28351082a39642a28561092a3f540aa84410bde1e843a786cb0e961cec3a686f3074a0d44718854d140625ec850821b12a63adc001807509d60f3c0a0810f024e07ba2b0cdc51b3a137c0a783e11b323e0a1e2d00b07910666048835f078a01e403d8199008231f20ccc04103322c5432889f283330e94738874f0d961d4c38d874d0de61d7424a804106a210540aa8e591faa11041f08f07096e1e6c0cc89f51666428410d8561000601d414781a51e5106661d28e710ea61afc38d874d0e0219440cc825714051e6e02083a51ce21d4c35f874d0eba12547ea83e11e0e12dc3cd8e152026084c4fa479b874a39c43a6875d092a3f541f08f07096e05543a786cb0de60104045882f12de27d459a90a11d3a000c6f1879a905f0e9473887530d7e1c6c3a68701049206623d6c0b715851e6e4ff8c5f166101f605b8ac4808302441af804106ee3fe41cc404180fa347c03e817301223a3c12380410f361d4c38d874f0d963fe41af806d009e142c10d823100ea0a3c0d5838b10751e4e41786c910ee1b3a020cff9074a01041e487530d7e1c6c3a6870119660d7c03e87931d1e091c06c808b0122013c46f80b71a921eb425b8dff03322b9c74f887491bf0d7c048804f0a160e941e4874d19661bb68368c54808301f4020879311be1bb461880c091bf0d7c020807d0122013c66286130a160d7c1c548778e021c6c35f81988f27377c020807d1d1e091c048826d1ff2016c1d2835f009e42ec5d846ed998a021443b404180fa010467d407d81220d7c03e856b86ee01ea03ec07d016e15ac1af8d41096e1bb42f8879301fe3eec605479380fa02dc37685f10b5a15ac1af8d41096e05c47c782471f762ee452280550f261eea03ec6ed00fa2be23c9c6c90e0240da376cff90ad617c42d686ed016e17c41d2807d0b5a39c43a6807911be05c43c948e9897e066246fccb300820e941a88ae512ae229c2a48c5515ce403472c84b715c62b341ae88df07de37623c9c07d0be216b47c78247074a39c43a986bf0e361d3438080d9033212fc57f46ed86be350425b86ed0f1b091c37346ed8f421d4c35f871b0e9a1c0465980d9033231545d841998426073c28f828f0bd60b64152834b03311ba61e0898a81ff371413084df18b236746a0808701fd1b9e0b88f8e89ff0e2c27f46e38122192e1af8e9700f517c6048835f00f515ae048835f0a1601ea169ccb31aee35b416944ed89b2132452a4281877e15aa0eec423074504a61e0906881db0154017812501da427a077c28111d501ee027807b01de04a42268aa08397097c6724129809e01ec06180ef825203bc3988129092a03bc1d281cb06ea427464441cb874a0d44738874d03ba3a1c2a48e59016e072a0eec3a51ce2160c2768351074a1d342a48e590392077437144ed874a39c42c181c903ba136478383e113120e94738874d0eba12547ea8a0a83bb1d342a48cb318aa3ffc126864f0e961cec3a6870d03ba3c8a094c0ef074a04a402d84ed06ea322c64444ed81de377c094c0ef02520dd41bc8cf709da290a094cc091d0e17c40948af88be328d42ee8b488253136426480790a92271478383ef11be0f0c04583a506a22954683858f074633442068e7481df0e9409480ef0be2176460c45f182523a1c0fa43c5874a23c473840ef814603bc613855104c2371426f8c590afe079e06080871e8904a61d2812903ce) (q (ReplayFast.packedGroup 6 0x1bd4539420d8056013c02083a5041a2a922a6c3bf09060e742d745418e6e21e40bd83f911f638ca29ec02b00822a8c2f7804e805700ac0278f0b0f4100ae29e804f17561e843a586df0ee6013c3d0874d0e1a1b5429e899913360e941a88adf011a1edc1258f2d1766395c04b802b07862cb40a78cc51a9225e42b68bb08a7b013c1d28377124913fe0b08d1689d716cc78844d7878e2eb2260ca171b7a2ec2255c4b70a7905f60208aa282173b147d240bd8cd61b6c388896c809f013c0be866b0db61c444b6804f02fa02f460d810b147a36f460e810b0cd61b6c51e8389073332e425b8fda85c31b5438687b682fb2ebc02780bd02fa0b82049c49502c2024a170c3a5176236f450b8379005a216a0becbaf0082157412c817d0732285c68e838919722cb425b815d05c10e662ae83a509550c964488aa6844718241fb417980822a92076c03f0712061205ec04f017a0e941cc81790446020433586db04aa00d419289d101da31bc20e841b1c1632e41ba8fb281db023460c80ed1c360dd46898e9f0f8e3042192c081007e36f41c4823f030a12dc7ed89d2844709540858035078602341d28a39126624c41928a3b1c3612141118a3708323a7c688854519a5088e733866a830b0f0c046835706b20fc426388e282f30e6433586d50e9a1b6c3c186d3021600d402083a5030a05e460482550f6105e612a8dbd02f21ec46054179871236f402e803f0cd61b6c38d8255006a386c3d884850a1e12644e28223181e02242da867d052209947af88491fb605e425b80f906b506161d28351147228d47c88a3f0b6a061451d855110e10e661e1808d175e0e6419284c1007e02041c4823f06ae135c263899b11c5130650b817d17610e661d283991b7a12ae5d58f8b17610e661d28a1717560de474440bd809e02f41cc8adf0cd61b6c3c1877515fa2bfc11f84b71f8d0e6656f810b13dd06160c28e1a864b01e411541ef808229620c2c549064a09fa0bec3a506f200b407640bd817a061405e8041154102f605e817d03dd0bee1798eba83df02f40208dbd154607bc11f42938aa21c3a0c2c185175d05f66de817d176206166d5866a82fb0e9462141278842350c11f40bd8082028c05e410f80822a02076c2591f6501060208377030a03b203ec3c30982221a020c0ed1eaa03b40228cfb02fa0d7c04880ed0082170c285807d016e39040b68f8f048e16e40878ed909fd043e1af80ed00fa010405b817d0122170c2858e41096e05b47c782470f421d346598dff024e13fa020c0ed008a33ec076817d021e3d541af80ed00fa05b47c7824701220e942e1804115ca3414589404189d60102027c35f009d05f60768f5501da011467d835f021e03b41cc82fb0a1601f405b80452056022c275804112d212ac585404181da01f40b68f8f048e40ac02087a10e9a32cc380817d052513ae57f848f074a3c9456f429385262b2a1ccc0ed0eb203b47aa839889830cac1c5439981da01f420f808b01820f0c1d18557021e0d7c17d850b1c8235bc1cc41278a16086c40e410f9d2e03b403e816d021e3714093410f81da3d5407681f51bbe0d7c048804f00fa05b401c80a1048e016c6338ff30982043c5e144c18a1605b405082472056022c08789a1177e12ae74f8c5d0aae0d741ccc5ff1eb5049e1af8091009d03b61cc80ed1312049a1f2c3771831049e093839981220d7c2b541ef80b612dc1d28cb4824f011403e812703de17c42f787d3181507be5d58127824e1b8c0f7861307c601f20f7c1ef024e17c403e8041074a0d7c738874d0e9e1c043658c7b07320f8e02287d28733142c50180371db205ac7c782470ca107be37185f1024e1ad41d280411ce21d4c3b4839903de3fa450f41ef9c2a07bc59a4399874a010403e8e710e9a1d7403c8045073228744f589f512563734637815f1436109c2148d911c1635aa1ccc3a5008201f4738874d0eba125403c81ef158a2ccc4b78c6f0aa2109c2148e0b04c621b2093c5f1074a125479285f10dc61ad4093432b9a8a132426c88e306b90a4e2a08ac484a3094461e414188320efc6738c5c80fb050403e85dd05260e64195812687330d7c048804f14163a1c5bf4293828201f40768f55074a0f243a68cb30de6385c3a586df130206143808079024e02dc0bec293008a022c77882470a92315439e8c3d096e2b9c4ab817c85270a4c571407d80822c6c1d2814107921d2c36f80ed130206141cc8f55008201f40934399874a0f243a986bf0e361d34380825711d106161af809103090cae05b81411bbe2b4a149c257006e12fc464414181da3d540a0417d98ba0d720a0c045028201b41af80ed008202441cc850b1c8212dc1498ef1048e428c3c98b32828305041498b80828303b47aa835f01da02441cc850b02fa0a4c0a086f515fe02dc5268e410d7a12ac43e41418082050450142938eb203b2106c4e918a106167aa804e821f084c1c840ed821e2df4048835f00f603b408784c102fb260436f874b0f4103b6048835f00f603b4093c50b06be049a0acc3c31a1103b6048835f00f6043c02080ed163a2e1c50680551b16427c5c486cb0e9e405c60b8b8a81db043c076809106be01ec2858041018205640be90a3148905f61af818282b3142c1af818316a903b6048835f00f601e408780410116056450c8bb9133a) (ReplayFast.packedGroup 6 0x3eec72e820d078a1d343a9874b094e12f4286800500021844659870d0e361cec1478ebb1ffe090c1b1834b0c6e0f447c240b1846a01ec0118115074a02c41ba8377198a302211ac3a500f63e2c01141158056113408a420d80f60e943f3411580f6008c1d28c43022a01ec0ae8079041a01ec0118259005600f41d28351169a2b1c4ba83771a9a32ac5a8420d80f6066e0b0815d169105e615080ea822b008c1d2807b01620dd412c809707321b6a058c2590161008e015844d022a0f940114153810e072a08ac02b18b20dd4011c02300f60e9406ac24b1271011e12587b08047066c0118079022a3072011c079022a08d40158d4500f200f403d835f02f2053c0ae80d51a920fcc023897f055a133c7f381090812008c0a98ad7131a0f0c0b740d59ed2351403c8acb12fa0f0c82a820d01a905e6015844d07ca05e211ac02b089a01e408a807b07ca05e40b08c0a82d3059c7468faa822b045402d802b18b20dd41d28d7b1da504561d2802b00f604546e584df18b20dd40b4824b20362d420b4c169005507be6ce83f507de36dc26f8508822b04540158dbd09be00f41af825f046a118c0158d9d00f607bc0b0815d02a627645ab8b8902ce3a320f7c02b18b20dd40bc4115805631641ba807b074a3b4c3a686d5022905e603d83a5049602c208ac55109be097c2bf86491b3a316401e8d8d07c20dd427f8cc3022a2b240a3c3f707aa31ba08ac9c512e102ee0b18d9e80f7010403d80a301760104015844d0ac2051c236807b808200ac03d835f022a113483789e10bba299208ac041154204544538146822b010452c80411546051c03d802b00820d7c62c8115071605e454f823713c104566de8179005631641ba807b022a01e402083a503de123c1e687530ed20d8455041ef8a9e137c6a2894b20cd05e60158d9d00f601e4020845906f1051e0bc8115805601040a3811500b607bc5508f7706ea10c20f7c11500f600ac6a2804b00f210640f784c909b23ddc1ae837507d60efc02d83a507923a943a582670dbe1cec7198ebf1d8605ec1fc84e519d2346c2a641ef808215840a38041129a045403d802b1a8a01e41d28541157e16143a586df0e76260475f8a7907f20fea08ac07b0056012c03c8041022a07bc04683c312920caa08ac041005601e403d8115028e10f41d2835114ba01e44a6804b195e221a21ec04b129e297c55d808d07860caa218cff3153d0fee20c808f1bb2317478c41478336051a0b7c3f30f1e39841d1407d811a012c03e4147808229641e1808d028e09341d283770f421d34659807b00563514025804106a205bc0bec40d078905be03c83a30a8a155c1fd8564828f04540be40d5883e05bc1d185571a0e238c06a83df1c02051a209c687094510461f9897721810fee25b835d1292238a11dc3bf083221e424d86650c363442106c08d077e10640c6816f19d2321406a9042822b04540cdc0a3008202fa08ac02b00f6010408a846f02d3154411e4115805601ec10680410476045452c802b00f631bc20e866d02ea097c156832106460ccc17f4115883e05a467a8c6f1a96066c08a8908847710646378a58841b0ddc1d283c9008200ac03d83fb0aa201e41a8820d03de31bc20e841b083e08ec37a893d1e7608f612f903e84770104539420d8ea61c6c3a686f30e9610b403c8a5b14ce252c0468c6f081a107420d841f0e5a3cec53b859702a20834686823b047a33ca1fdc419072331bc05f407b8c96010452c8041153a01ec03683478082030a03dc34706be01ec1bb83a51ce21d4c3b4804106c33fa4552434786be01ec21e834706ee0e94738874d00820d441fd4347868e10f41d2835f00f60ddc738874b0e760d8402083511ce21d343a9871b0eba12541c883e11faa3cf45394347887a0d7c03d8377074a39c43a6804106a227841a383fb9546402454f434786be01ec1d283771ce21d2c39d836100820fec1f08e710e9a1d7424a8fd50ea61c6c3868aa3128a2994539815f031a346468b84b107261044209864f1e4e093413384b9051609042e283471ab90fee1d283771ce21d2c39d83610ea61c6c3a6804106a20e4622c8583196612545518945072238c42a48f27049a3ffc2088415052a0fec25c821908621b143bb8a73154e1e743da867d0c4219d4148890d0d52243a21ec3c306be01ec1bb83a51ce21d343ae8495011a00ac2a883a31b3a137c20683e1087a192412f8fa6852b193c25e856284870a54121421984320d2414744eb84be13aa2cbc5b3140115ae243902e8ac30ddc550454f87d636721bcc08d153e25241e08325883232f211bc02b09aa0de40208d9d046e00ac6ce84d500f201041e68949091a39f4192423780f20e943a98769129239f444882368a7b006477b41dd8aaa0772231c553200108de55386730a963df2087c5b71e35013e11b828e8057013c015810e841b2ae44938ab0809f0834736804e8723104c2a7420d805601044f0804f1d2e0e4429e802b009e0ddc02083a5041a118c03c894914b22a7c0468c6f1b9a3a742068a731dea12540aa88d688c73a543a587430ea61c6c20784870aa2296402e821308c616cc2dd8aa688c70f0c124828904ce118c61d43918ac2013c10982490721158629e820d0aa201e4015804f06ee010452c808d0786252454e8e9f074641c454f841f14ca))))) (q (q (q (ReplayFast.packedGroup 6 0x15440c9823716de26ac5ee8bd70746385c1e3841d08362cf41ba908a846f19ac36a874d0db61c1438d8255006a084c7e18f3717c62f548318596832719ac36a874d032502ae2a88c6100720f0c2a8834701560f0c00a855106c636f403c89ab151e2f5c5ee8255092a0584207803f046e35ac63b436381560d8c33586d50e9a3cdc0c98bd486c7084c0558079078602342a8893f151a2a2c01f83a3046e3ce41ae82490e9a1d4c1f0875d0e3615ac7e186491dae2a4a14cc14f210500e614c80bf211e00e21a3c08f00c241841a383a2845f125457c4039811600e4117836187760e141b58364845f15440458d3705ee01847b8838507aa08bc66343479f1a0e141b58e0c862f009425942a985ee01847b88385198e01ac1e9822a8533085c05f8039011601e415485b1002a15442d6826303ce3bc46ca8c8109a213144428298856b09b476d42a9802a2f1400a8b95002a2ba400a8bcd0492005410982a90072098c60b8cfb209e129444a8c9b04da232a154c213123a2a2214fc36108560f64803429997922ba45b58b390a2a2f2a121c26d1ca908be035822b990e3e8c11782bb080d085e00a8bc483273ce45e541158e9a1d742b540db84be0aa2055c41f18dd00de01a80331655005600a80db1e5609840218ef1006d005600a80ab0b5a036e06d811482c70a0464c8d94802b064c00a841f18de090a00ac16301b6064c3ac801483df0a7c14c82c3056a421200ac00506a2295c53f89df128229c402a803104562a6469086c9037a092400a82170192298a0c9c0a30182058e06d8c6d0229056e0628e8481b7024405f8379062e00142a8808d1d3e036c0028379062e36f45cf825502b631bc20f840d011a393c4da8b7120e206043d28b4082b731bc20e841b0aa2023474f8005180226e44dd8e0b0b2e0dec60140db9f7e31bc20e841b01221544336825f047a19842be8f3b02b60dda05dc9b520e902ae0028beb01b602ac01b80bb000a39fc6de824713f236ac67740db868e001418b8af301563ae436c87610dae1b2c0b180370b621544002808d0786036c1e1808d0b6215440c940db89a6036c1d18649081a110c1f0835514520dd462f419381b60e8c0c98b9e815702ac0f781f503de04541a381e700b60ec4002908116e107be002811515e600dc2d8855118de134c78383d503dd0c5e6de803683df134c06d8f171e0d079e01c87d2832724d46ce40ab800a2faa053c03302ba31246e74037800a2fac01b805b0762001405580a7022a01140c940a7800a26f44df805b0762029c6cf86e102c61b545a2866b03de2eba055c0ab006e0c5c0f34347800a2d0218bc21300b60ec41b141e7800a2e7a055c0370146154462c84df0156371413081e71f0502ae01b8115000a02ac4da81ef1b3e058c5a041938b5a1f4c5a2908116ed00de0028bef000a2bcc0c9855d006e0014020824b062e0d7c002855d006e064c020824b0aa20d1c2bc8663074a2ffc1bd8ba0868f020402e803f18de023426583990ede0d1a1d2cf570db61c6c5cf82131f862fd218bc3171a5628aa18bc55106be00141258d2b142a19ac36d8705142a00d407f82311cd212dc6a0857b0af227e418b816310810e662a883c318de02046dd843b0c8238ec706842a836f05847ab86db0db21c6c681834b051637ac0db4193800a2fbc0c9855d006e00142d98bf5173e0dee01a834b0426231a0c9c55d006e001457985b30aa2001404683c3074610341258beb032636741f08f0e86f302440614377857a18544e18ee110d2092c468436384da09247294361885612cc1a3c3dd00510abe81c83a2849f1a7c7504037806e090e0028af284730b9c45a4237811e38341d14037806e00145f84037846e00da10bc00506be277c54c8a7f042e31ec01886c90e0221ec73442378b5a045207fcf73046e28ba01bc0ff006e045211bcf730426285201bc04506be1f4c05b8857046e00141a88baf145e2d145bb8211006e01540de812501923d8c0ea423784c602dc1af88570462305c11b8f7306f60e2c4494237800a0d7c4fc8a151466084c01b834b051e3de43744183896600a41ee80d6822b001454a40ff822a091c07f81830dce093a0c1cff9154603fe123800506be03fc2d6818281ff3d4407f894303dd060e002818282b70f0c04685990d060d0c41a414798de163c1f34115822a051c0ad8005086d056e123800503063e3c0a7815b049200bc0028ba1175e348409286cd182e340c4ac8ba8828f04540028147000a092456e42359c1e3c1a0a3c1470307092453f415b84922caa0a3c0b70492285208ac11500da030402a806d000a0d441af814710ae2d1c6028bfb005e0dec6bc86c90d8e26243798b79019208e20a3c2470786023402589431536250426f8d9d0aa236341d1857f07aa18f415785e10f7a414c0e184b509f6403c0f64115800a0d7c08a824714ae27b457a8f8f18b2137c2a880871e8a3e0a08ac247022a277c0c18a30822b02c405b8a9a8163012c6ce85511b1a051a03dc9771ddd01062a8825f218900ae0198f208047097c6ca4005868e0014226802a800b02c411a807b004604541d28c4300f601e40a7802304b200ac02083a506a200140ad85491a920fcc25b8457090a3c9a0adc03d160a275c0ad808d00ba0836066902102d100162a4807b04b20e941a883770f42) (ReplayFast.packedGroup 6 0xe462c80871cd503be191803d007205142ba801b0cda051c01c803d028a15d44af80251b3a0c8c00d86270c0615440e58315060a127424483f707aa052c65d83a30b3603bc42388db0ef2055a0a3c3151b8903be14180ef11510516191803904be31aa04ec0791345026e29e80f70445013e00e838b18b200e201ec03904be0c8c2a8857e803b00e400e803d1c9e0eec27a8c690c7216c42a887271b761354266804f0d4a19f40a6853f1b6217dc6ed83ed0bc1013e2d883bb0aa213d43938c691b76135469d84cd1d42093c34e86a10ec6013c113814d0802027201ec01d0b62051200ec01d007a32b4493403d8072026c01e801d08e6051c16182bf058201e47df8d691372260c4ae8729033a09e40c441478776026c0308183007200742668551047a3d5426e878f0721026e01c81470136030a0a3c01d007213341dd855103a6051c6568666828f00e400e85510c2e00e40e984cd09ba1e3c0a341d385920eec2a882cd1f6e09e476f41479b8631bc7b340b9830e4132055c88f111a1a24445401d8072368401c814709d6129405c803904be13342a881470af615fc72786690cb2007405585e0803b0eec1fe842108f634dc23c801d046d051e05c80c3007242540608fb7028d036e17380da8173074c01c825f0aa20c8c2bf8659063e02e2191c4df007102e62a88d3718de02e20e9c03904be13342a8808f1b8602ac2138429105a36bc79d81d2863f10ac1ea8d9c85bf1ef4203415782ae29ec0ae8b2683b30eec0308183007a022466381d90242089215bc6b312ca1aba154c3db005107ee46281fb11710a7e1a186828527217c433886110c9098e2118ff6846f0eec2c982368317062c399421791fa1e8c48c868d11f1060e30d8fb081570eec7db85ce809f1acc33d865c8073013c10b80ab0072022c6e1841d0aa23e5c2d6826302ee19b481f818305fe060c15b8333191a0c8a0c1c321063e0b7c6464163a12615da01cc0ab0116370c027803904c6305c1bb89b102c500e601c804f145200e406080ab182e16b4027803901fe08c4033909103061284097848920221fc2070cd2f1a723c1a027c0ab0eb202ac01c801501c2098c0278b9714260a4c73f8bae8527305c5ce84930b5a2ca44c8826300f2022c2a8837d12d61d343ae86f3008a21b43e98e9d16c2385c5cc404f8156305c13180790116370c027816306ed013e14f80e10072285c05580e1175e305c2d6803906fa013c6ee8b2f177a12641a383cc809f01e40c1804e83a719a42bf404f8156305c25080e1092a2ebc1be80390462019c7b981d3009e12541318895116e0f343a986bf0e9a1d745d7808b1b8615442c1804510da0a4c25b857106a61904322851f117622c445e88a50bd21a24196404f879a1d3c36580750f821d4c38d874d0b5a05ac41f812516623b140d5804e81c301e4055808b007200542a8826301c20efc14083a30842058c1548363125e239a1b1c2a9015601e413180e102c60efc60b85ad011600e400a8551008a0d941bd8bdb214e12641b1436580f20dd41be89ab06c90dee24a808b0746108403c837b197e1d343a7875d0d9621b483d88dd024a25ca1bdcbe704220d8e1a5824919d90aa603c818301c1058e2a8808b077e0e8c21085b11b76058a0c1c0ab0aa2022c1df83a308420a0413185ad007201146c680c11f6e382c3fb40e1815600e400a80e10306289451385ad13ee3ce4022874d0fa61bcc70b8a06830700e405580e10b5a0aa452089fd008a1f4c0608a0d03060dd437a42a9807202ac60b808b1b860ddc11880e1149e098c2d680450fa60304250818306ea28dc74a874d0de621ac10982a881c302ac60b8263002a03841b18bd517b60dec73f8bd686f716b459d837d08ce1d3c365812520f50d8e05582631cfe02ac60b836283a7128424a88ac81c302ac60b85ad011600e46e1837704620304250818309123c2407090a713261fc2070c18306ea01143e98c170116370c1bb840d04c616b42a880e08307019c02287d30116370c2d6818281c3084424a8f8f029e00c44568f090fe20dec40f874d0e9e1d7437987010d9621b421f87bb096e002c00481d301c22d2c6f18b1a86f730445bf8dbf16990d8e01c84a106c50dde1dd85510b6213d47154363892a098c1188f7305510d1e0928f008553092444a4115822a3a52121c2490485060e1dd806b198e12cc0908182853f00e4060429387760a7a11bc47506e506de1fc845e8157030c01cc039016e02ac1548237007102ae15480ab007202341b1834706ee17f45d08b63082a06dc7b8829317460f8480a8b2a86ef0aa401c808d06ee0a4e844829286ef0d8c12a8035068e0aa405580391086026436986d9188e1d841bb837b011a02040db437786ee3ef21bdc039055202ac04689b905250dde51683e11ee10d1e154834700710d8e01c82a9015602344a082928553085c055c039055202aa1b0d00710710d1e1e18551068d02ae00a8b95007202dc05542a980f20234149c1b7055102ae0558079007202340db82a9015508de046839f1b8506de01f8360832712540db40ab8072023400a80ab124e2f2400a8a890cd61b643b08079092a064c6de808d124e26ac62541938cd61b6c38d8255002a335c1098fc304ce0a4c5e940ab802a00e40558a891b7a19ac36a874d0da6311c03c83c3011a)) (q (ReplayFast.packedGroup 6 0x2fca01aca95006e004c034803f06ba12dc1ab8bef1d5e2d0401a80851fbd00d66d18b9f16e200d413c800f1e2500de0348037152a0f841584037893e004c034803702a60c140e480d912160ab408388f3081617d415389110e4a0f3c3ab83e8806f127c5f58153152a096401b840f007e045c5f780e506b6244c04388b70a26143448b89150c5608040f540e5896e152412c88d90f96159471c81e30f0a0eb447986dd166e03947904037978a00dc79085490e55045e2078161091631da009c11703a202ec009415b818241dc1c18e9a817707cc060401383a2045c03480131eaa28a424f81531ff204bc80888208027074408b8069173e004c47b8a29008a056c6a483f302e6131c171908717ea26d43c78ff51a62195405d415b8422095c097901103aa0dd403a86c9063e3c1c1f08bc516820d4402a86f116e205b438681bd0332056c75d431f8a6e1fca0eacc89096e40440188211178a01540ea82e78d921c0482c4013973e28a45f581530062084412b849f05ce0c7c1f783f500260dd42078bc506a20eb402a8e771c621b22009c40f04ae022c64484b7098e004c1938af317ea26d44d88bf301760f0c683867b0c7a169429186ac863f3c1c7ce84b70a6e225404f84350c9215a2173cbeb025e054c5cf901104ae1fec04f87d702be2d02009c3b3042200c4009872e8563096417341d1822e030a0d4d0111451045e285806900da0e241588e871f3a0c7c1af8061061e06a42168153093e0cb43cb81d1007b3e74644808b007e045c323803c865b10b40a9806106be00fc1c4806d0a1602240e8c917120a23cc1bf87411c3d06a617b8e8706660ed40d48d47093e2e845fe8153030e095c2a382711112074419f88ec83530ccc1c4803f1d0e0bdc05b8c89065a370481985271f46022c0c3827d2132044c46982e903510cb61c48f9d00c23224743832c8667018417b80b707123a1c56e8af707660ccc81984e518a10cce7ce8c89065b022c01f8c8f190e00f6014803d21310c9e1da840f0dce091c1918b93068215240de826d001a3592191c05b06810c7e15880691d0e02dc57983b5062a2e4c0c3826d1baa3f8a18ac0dd173d0746138803f07120e1c10482890c1e1c5c38a800b00021c043a281d10956161a187c389061e3e8c7b88c872066148c11f430f8a6a08fa158c44d05610b9e5f58a950a1e103c78742b1860a0b9c1874089822e0ac4044430f871232e425b8d1d152a2d04186c15d0a92314a182c06902a60b9c24f850085cf095c12c8a7e85bb221c15f428387d6238c111cd0711c901a66098bed0506088c03442c999123e744a884a91add088e11182c905ba3d5466842dd85923d5416dc49f05ab097412688d8859328dc7378bac858704bc77e8dc88583018464383db03c307847d14223811601e41118f711f1a02dc30284b70582334463f839f15f60fac4e389cb08ba38b460a42c1816e42c457d406980d23042141cc1301862fb4034800505062f2c15fc0bf043b0e1401f808d100e0ef410e89508507177c01f800500f2304454f8afb13962f2c12c808d00ba0f0c40383851e82323c1b481bb04f22eb4443849f19a223640eb81db1f460d6c4668511120909e612c8213187d098e643835a84bf0e0c27a83bb123e0b5a127c045070624a46448f9d1dfe131c11bc1350299089e70e806480d3304c5f6824f046e089c03480c118fe0bdc743823f096e2bec12f825715f6271c22e8c14849f088c5f6423797da01a411382371826093c060425f9782267c22e424f85ee0e0c6449077049e091c12b8f8f176e2b8c0b585ab16cd093e25b824f092a2754581845d1849093e25b904b21622c3211bc00517aa2f7c3988aea844f2fb4034822303e70ef41c1806706de13cc83b80451d35025625b8257209501a66098bed03e6089c0028069179641dc57d8a9f175a19ac36d86d30e361da436f8c15138e272404a406984460e0c39c8d73002e01a47228356844f030c10f8223800a2f2a10fc389007e087a0f9c0c3017e2fb401f81f30712087e774883c83e700145ea8a8d092a09640b08f570f621b6c36a838d071e1e0c3a68ecf18ed025612c854704e20edc04a830f18ca2f846488d9705b6161c0f98ce100ae0cc4159421d9e860da20fbc4bf042600d438341ed84de092c1708d0080730ef40338673074e12343a580390b161d0c13384e5198211941b941b785c21e2201cc3bd00ce12341d986730ea61d2c2c587690e86139469e8373072606da011c26f0a9625b43898588802b0054011803883a701b428b41cb872e38aa093c423024d06767b9881c83131a5c3e84157883211da0a9c4590a1d008e26a8022829b186c427414b8d220b720a2c3b90d4903be2108de681b7156413140d3811e214a012c421004902c61268fca813b0b54193405f811a1122027c0150b5101062a4821c807b017c0fb402581a60ffa00ac03d0cc6005200ec2e70fb9005600a801d0072137c012809d007a01042ba804f043e15d462c84df01b60c343ee801a809f137c025830d003607b417381450f7a414c6f2402581de0c8c01e803918b200940468927008215d402781530161009601c80ef002a007462c804b0646027401e80410aea0094043804e828f097c0f44025877e154400d81e90c06173c01281c303ba1ea20a2c2bd059a08ca077c01d01de) (q (ReplayFast.packedGroup 6 0x8a61b68f43055108760028bc8841b00145e84201800a2f320f1c03f1b7a0e147b88f8d00c2136c1fb83d301b20e6c1b641e1859608aa0e8c3ab208d067637b8f48833318641b84159873612a466d4153813e2362082c74b0dbe061c15a4089891e0222081c3751bbd02ee65a877b00163fb2044c8371e6101ee0008c64807b127c45b40358dc202a2009c03d006a004c034c005179d00f601a80690026054c022807b00da01841c280b71ee202ec743803d1c06123c18780890a160d7c081844b1f1e091c0e8861f15fe3ab42604103920a067448b403d9ee20e14030835f0162127c1878e870a1601b4022803c817702ec7aa8f748177022c0228f71070a036465c860500c23dd41fb80bb1f1e076c0ef80fb1f4502ee03080f501f2078203dc153008a05640a980bb006a004c034848f1382030451d8067077a3edc02281d7079a1d3c365807b033201d409181e302e635241f98103020a172417186070bc212a41b9407b83ae078c1f9807a83c730643ef8d328177054c05d8153006a01a4009849f0162078c1188199116d078e058849f1ff204bc3f0882083af30641be8a3a82a7030c0a9821f017d054e0a980c3006a270415f8f7107d60e1465c8605073e0eec1b580bf011a38b20a9c0c302a60bdc7748013006a01a40eb8aad150a2b0424386a683af3ba417b8c0b074e121c79c8ebd0e9a0b845e14153806a2a8c01a8c0b0026030c0348487070a0e9c79c87530e961c6c3a180bf011a041c6f882670496054a0e8c25f183906667b98ed914a102c62438c0a806b004c03481d1016200d405b8005091e06620eac5c70ba507460588069002604561d3848f022900f648b890503a21e5c01e819c83a324140368089033b23cc1c08e1e822b42747c640b1806a004c03480b1022a0014511848f074e427479b874f0d9600146448d4906ea3d5459c8f15172904560588035002601a40028bc9091e0e9c84e8c891e0e0dd41f0849f022906668588ae8822b1f2c48981150abe042a0becc8904523c1a0adc487179102c601a8045016205661c18c89098e056a058c24d00d2004c01a81590162123c1d383cb0ea61da43a6870d01820b241ba83bd1f6e074403c808b02ee06642f98f270cca12dc783817d088e06744b686531f8905f63e5817d08a506660348013006a0564058848f074e0f2c3a9871b018208c414482670332330416187f283a301a4009803502b2123c11883a71ee60f2c3a9874f01821c6c36582c906ea01d40ccc24d0246225c147809f0c5102c60cc8159006a004c03483a703a20e0c6448f9d096e097c793848701ca2eac1088c550f0a1c741268289016209bc58441d182b206640098069046207448588549074e3c9c0ea89f1097e27aa0eacf730f86042c57c41d1890e03945d58e6f1811066601a8159002601a40f9823105920dd4668849f0f9622dc3ec8ddc82b300d47aa8013006a334416d4035802600d408680bf018602340ac80c3006a004c0348199017e3ba41c28079007e3edc16e8a9c833302fc243842d070a0e9c79c87530e961c6c3a1810704ce09340a9c38512a2201c046803f051208247d1849f190e236424081db06d100d6061801300d20e9c12c800502a600d42478f370f623af470d874d172e000c01986f3203e2ca46d18b60806b02fc12c8153006a030c0acc21f1be1054e00980c300d2054c05f8f370e9a096437983a7091e386c001901f0066001c3d8800500f200fc046805d02b2066479b874d0daa0e9c2478e1b0e1a00cc00282590a923f043db84b71a922cfa0ccc70d0daa00fc020897904ce220a0acc9a9167608345b64153817e030c00980691f6e201c774838504b201e401f83a7091e386c1e580070e9a1b5404b814f057e323c4438e231ebd044610984bf1c7904360028a88821312fc7bd8c70820f3bfc2308cc081cb121c51a40d980c20f5c1e987a70051004e0098bf08173323c61a8108810f09b40d140858b9a392201ac2650f89004e0098035010a02e404383f31eaa08c407f80d8810f00d478380b900d2004c0428087008a03047aa80e480f7351478384cf0f1e0114045817305c634c403d40e580ce0ef411880ff116603640b982e310820dcc25485f909c617fc46086071186228c16c810c81b304bc0d487f2817301a40098035010a127c0a982d5046203fc45b4087871600dc0438cc5025e06a440c4087893e054c4824085806a004c03480871eea02e47c680b7070a0184022808b1c0631fc04281db03be00a47d18c8f022640cc66381108173127c0a982d4810f00d4009808700d1029e25f88be810f02dc0438f55016e2bcc18a8bc4810f127c5f581530f96103c57983b50646061c5e38889032a26245cf84bf1c7102167a980b9032a21ca01ac0c3152a004c01a8085017e3dc41f58385197218141cf808d01023edc716821c810b096401a801300d2021424f8153070a018446c87c9017e201c10e8c8707a6323c0358fa303ae08aa042cf71006b00d406140378a2e2fba01ac01300d200dc01a8a9504b20fcc202808515e62f145a0805b014d02160408259011a0fac1f983f117de26d45e28b411cae057436d86d30f061da4623873b1c2e2dc420f8085096e32e41ba808701b205645f940d9875a151c274845b1df1021e4da88591b72017c5f94085811a314c6ff85451b0e) (ReplayFast.packedGroup 6 0xf439c82c91ee608c41ba8ffb0162127c3a9874f0e361b2c03a87df0f1a051c147403d80ca030c03983931ee608c42dc80b1007901ce03280c300e641dc0eb8c1904363fec3a786cb023701d47fc87de80e7030c0328067077a0234039873903ae3dcc118811b1ff61d4c3a7871b0d9601d43ef878d05120a3c1338cc10362051c235846906e616341d14147912a027c0d5883e82370194061807300ce1ce40eb82311ee60b2408d81438fbe04bc3f9411b80ce1ce460c858f077a3edc03c811b1982050c45b83cd08d61d4c1b98ee30d7e13947498a548287121415f8c1f0cfa0a742d3839d06ce360a08dc067077a023413380af10de050c08d8485079a1d4c3a7871b0d960a340d280748287263c2cf411b88fa11fc1b38d6280e72c045d8406580ce0ef47db8079002a01cc06180450fda019414d84df1b3a0984069c1831a5e383c0a3837307a60b7c42a4065802a01143f68fd900ce0ef47db808d00ca046c1b98c8f01a639f41f583a3080e1dc470e80b481a70114033808d00520ef47db8f07028615b4069909882373edc0b1804500ce0ef40468e05005206247838e7d02360e8a0c4c0450fda3f641de8fb7011a15b46418d9b01a705b41a8406580ca1fb41188f73002a060c24f827b19a2034a032c7ed04623dcc00a842d093e33440c1806501a704bc69287f080cb00543f680451fb20dd403383bd1f6e023474c87530ed240941b98c8f0052034c1a182cb058a07fc03283e3032d060e3f6804500ce0ef47db808d07c6080a0a3c5d7186e051a0a1c35d1c6e00a2039c01500ce0ef47db808d00f2077406180450fda01cc14d8d9d18b23714130801d83061ef48298377198204a40a182ff204235647468c37003a403c1b9867907fa3c5a0c1cd9d09be0ef404681dd00ce3edc18140738186011400a8073030633ec6064183808a33ec13d407381861fb41188f73008a116400a807903120abc65f874d0ea61d3c379871b0d7e1b2c03a812303060a3c144834504ce33040bd8c1b031e0d8403980091e522e0a0c7c18f03220ef404681dd00ce3edc14287af1d1a11c41b984e51c0a13f428e802905a2187407b82f083071fb47b98015055e32fc3a786cb00ea1d343ae82471f1e053c0c1824906c9060e03383bd1f6e023414287af067e0fd42068e3b07c236640c1418984de0ef404681dd01860814660819100ce04a417f817b085a1fb41188f73008a00547db807906aa0e9444e8899025e08a47c785bd0fd60dd43438e990cc61d343a9874f11421bcc38d86cb0c620a341a2867905ca227c2f2818905f20ccc1b2420587521fb47b983bd011a077400a80671f6e01e41338355074a02bc102874d0ea61d7438d8769051a0ca47058c8307d90ca67c7814f015e099c21687ed008a0ef404681dd08b200540338fb71e0e0f847078eb306e60ff42f08f170bc636342c085450b7a16243438671065242e4242843f088a18cc3b6862c874b0ea4123856f212e33aa1aac3a9077a02340ee8fb7050a1ebc19f840d1c760f8469383751d3233ac3a682470eba3e3c7d3814f1b3109ee3858baa840b10b41d48267077a02340ee801500ce3edc35d8e991e620dd424289511dfe139410283fd04f623748458f9f066a0d5423f87091e2e3e9c35882470f222ed20f2c3a903ca03521ccc37d01a902c60588c1281af035c1c9c04510950aee1df82ba8723049459f43878e1a32920f2c37503c90e0624a8a3486c7125482041b39ab606ca163c005002a2f42072c36301c90aee33e85b50b49089e1d583a91611014e0bb804507e6352468f82e312ee02148038ee300a642640b78ff51eca181c0658ef31dfa19dc7fe40d78d7a0114033808d0706351c6448f9d12a23bfc26383eb1c0a053420180290c76190c06f80d6807300e4009411b94de0aec163811b044d0dfe2478a3681cb0394520437b967a39bc5944371972e39bc5eb4365824a2cb208fc281067e047a1b0c031005e2cd206fcf9d02da3f2406f8e511d06327400f8efa86a333041658fe4868f0ea480c4317970a2d3a181c95f10aa175c1f640ef87fa0d9407742af86fa306a0ccc61b0331060e2bf8fa1030636da11ac48f1825088e2478aa882cb327c777403980721a0208fceef1aa60fd41118e8c81a7071c84c82348173019c0698ff906c201140b280a1068e02e408f83031ed9080e1578371040638741d182c5062e40e485a42af877a019c0468cc106a2065c16282af062f323c203802907de367418b42039c3a0ef40338fb7011a09ec15c820504050dde8298d0a86e301242aa85530b3a3a341b98d9d191e38d4014420386e6323c101436b800a288a15bc625056d0d9600f837286c7121c51b43158c860c521a8c2cb023e0abe1b98503095e0aba142c1dd0f5e0a14746434780920b8c1f7840686870aec15c8db286831d4c79c433f87de37a2199cf2900121eea196c12516710c8e0028322864f121c3e5810a864700545e7431f95e2005457742d7802a2bfa12fc3831912131c7ce808b05ae097c140814c862b19141d1430f8d0e0c162da801285bb099c272804e82fb121c207817c85b70e1403090330b823dc216cc5331f1907461d381d085ab00a42ed81c6858716fc00a85bc857f124c60542b58cb6014c0a6861920650ac60028b948553001457442a7a0be2eba115c3a901a9)))) (q (q (ReplayFast.packedGroup 6 0x1d543fe80830eba1c6c37f85bf0d461aa422081b31002052c3ff405180ce42446448f9d1e6608dc77f4043805a00f400e8f73175e00c4021806721223edc1dd808b03461c1c13384b719823c1c1f883eb11c638b43b88ee28087007401e8baf0aba0b241ba8f730062007412b803d181227344e78495197e15240de81a304d633b43a6874f069232cc38086cb0ace073403a8e77024a0142016c0431eaa00f401680431c8212dc022801d014e02c40e99005048e3bc2058c03d0401029e01e801d000a00b45f28e6f1735010e0168043014e02c410d837d0d821d3c3658075024a1b043a786cb0e961d340028ff913122cec0ad8b16816300140e483a9007a00740a18bd6814f010c016803d1ee6029c1be86c10e9e1b2c03a8125007a001400e837b10f60352053c03d0e162eba021c02d007a00145f28bd90436010c1be800510061d3c3658f4b02e20e4403a4043805a001401e8be5003a2e6c25f80d4805b03040168f550085029602283bd00ce022c644807d92a208a46418128808700b400e855d007a01141648375008600f47b983a91de2091c1378cea808700742ae803d0b7208c40339091005a306c5d980a70f16004c0588687097500b60608043007a00b483e807d181a3a643a786cb00ea0494052407d807a010c016907d0392001400e821b18520ea408d8e98805b00b4087807c82b70ea400e8547082a3964766800718e5043e1d4801d008a0ef4033808b007a3d343a6874f0d963fe44c4822906ea01d40928b1b01a71054857407d807a0abc65f874f0d9601d47fc8d24805b072401e8005003a086c03e874d0ea632cc386876901a60ea401640d3807a306a03ecfa91835010e00e855d007a16e41188f730086127c66888b68087010c13d8c0c808700742ae803d05920dd42dc8f730462010c12b8897013e210403e838f0752306c65f877d187901f600e825707921d4c3a7871b0d960a3c0d5807480872ecc74c803d003a3dcc2ae85b904621f0c5d9891b16ca33c43a786cb06ca01d201ec0c3018200f41e1808b000a01143d5804300fa01e44d2832a80fb00f43d5807d0086136476e83e1000a2f2c5e48751029e3d2a041c25d1ff204bc3fd4043807a1eac00e804300f20014022807d134a2f2c5ca8185074e123c79b82111e4e0dd43a784b70d96352419680748087011403e849f00fa010c041874d000a00745e58bc9172a095c2a482d3064e16d45e9403d80fa07cc3b5803d19ee0dd41e487530ed21d343868cb3000a00740e4807d0ed6142c087403d80fa07cc01e407d818601f406980c101af41dc022892901ad034e06980c0828f04d41fb855b07aa0e8a0a1cfa902371d343a98cb30e1a1da401640d380fa01e47db806701160ee400e8045049e097c1c1835720ee0d6419f836f096e131c6a184f7084618f40e383a30052151432180f701ea3e3c1238565063a1e141a2871d051e0a2c108826f176501f60608379021a034c03e8f55007b001401e410f841a00b662a8fff0bda28847e281bf0059035600280d5092a046c5ec40d5803a29d4002801d1736093482540d3800a01f4069803d807a2f42069ccf706ea00145e483c1092a32fc3a68cb301a901f60608379000a2a240698079000a023403e8079000a0074158803104221c1c25b89a518ba3c1a03ec9a500f9034e06080d3021e00c4017800500f2163c4d28b9509da2ce2087c00501a62f2424a83bf000a007406a877f0f061c0c3a98cbf06ea322467b84b7172a084482c40d5800a007462a84b719123c1c1ba83e1197e1d343ae870d1faa2dac2128989031a1b0c5ca40d386f20432041c005199e0f2a021c01d0aba1e641828488805b1d9c277401d800a00b400e8a22805b00740348005003a00545e88043005a001400e8f550079010e00e82c7003a010c7358082808700b4002801d00f2134c069854f1a8a31641ba90670752035449f402d803a0b1c016801d0286010c7358261000a13540878bd505ea0dd40ad83cd04de152c3a987691a7a23845ed410f89aa37140a783a9000a05f45e540438286010c00e8e6a8087001400e8bc9028600b403c80c109aa37140a7826100860ea40458015078212540ee8f4d0e9a1d7417a8d9d11ea0f841ce84450c92043c78d84a50a761c8c67386aa82870074069411b8e162e5a069c005007b1c2c5ca402d803a0b1c016801d000a00f4544402d803a00b4163408387520014041870b07322eba016c01d000a020c01683a9012609ea041c70b14f901ce1098072803b0074060403d98b20dd4115401d803a00f451d401d818600f403c8759002a01143f68067077a3edc04184df1b3a371413080d318b2367403383bd1f6e02340ee801c8107005451e87ed01061254798874d0e1a25b450b408394323774039c1bd0492020a032c1b703c900f606080c3007a3d5403280c3007a019c039873903ae0ef47db808d00f20b247b9811b046a0f343a786cb00ea014c3ef411b84623dcc04680790d7a106462e85571e0e17fc6888ff509361f7c09782c30fe501ce061803d00ca01e403982351eaa02c606b8f73046216e40098413116d01ce061803d0d7a3d54061803d00ca01e406b8de11ee608c42dc8d49028500f603280c300e600f483b80b103ae0f343a786cb028e086c08d414780ca00f483b8c18807b019403980c300ce) (q (ReplayFast.packedGroup 6 0x84c1214039800e00746de8da100a2017c01c8089160a01cc5704039803a36f46108073176d001e02f8051000e30ac611806500a600e2032c05100be001c6158c23160e02fc85580830dbe004c3a5868080bf014400e8385007e017c0328051000e0d1c023406580a200741c2803f00ca017e6de8fd9003a3dc41f08051017e017c0e8801d092a00fc1e5874d0eba3f5414c87510fa62e3a02fc495003a3dc41f0805103a20f2c3a6875d1faa0e1465c803f017e017c0588da1017215cc7c7814f0ea21d3438687d312da2d9a05cc299088a2174324809f1f3502c6028849e80cb0144003801d00ca2b0461780b71e6e0414589406580a2001c00e8065016e014c01c8ab480cb09f40288007068e125400e8385079602fc3a68f9d01061d741f080131faa1a1c25088ed00be0e5c032814f02be3e3c05880f1032a429444440b184e22b2a032c75110ba05ac5c6405f870a3e74644806119b60db47c9806480a3001c0288c0b000e014460e805f014f0ea4023405f80be014600e838500c20ee41b683fd00f201440cc81e3211602fc04681dc80bf00740288cdd0772336c272800715820ea402f40418572044a01ecf570daa1d3424a83cb071a0e3c0204007807a001c05f40a58d0e004a003c007007a07442ae801d070a322425b808300261e647934083803a0e147ce8c8900c216e416c85210cbe321c8194053803a0e144a8880700c216e4295805280cb321c32f40538a42098c32f403d803a02dc003803d071a0e3c82b8fb504b21254020403d803a0e1405b8007007a096400e8385000e02dc01e8065000e00741c2803f016e00f43d88c25091e3af40298ee91fb100f64a884e5007a2abc111805f9fc23cc201ec95109ca12541e587530ed23f141e5874b0e861d343868ab70a92042c01e8106800f001c1d583a9071e0e3400e8051049a017c5308227045e010202fc01d070a01841dc836d07fa336c03c855d011a32e47b884a90c0a3e4c0a683f70cbe108c31e80fb01f203f41d18e051f2a076c1904041803a00fc7ab81611d95001e00e8051017e093400e80510772336c2728007008201943d88c0c8083152412680411f8a1e2465990af0ace10bc54e4041892a2aba003c549049a007402883b919b6139403083cb0e9a1d4c36a8cb30e1a1da42b38fc5154a386c09b80970082001c1338395025210cc5c44053950e1ec45dd4051870a01841dc836d07fa336c0458c891f3a18147c983f70cbe03e407d8e2f1f1d00f613390ac803b0de400e402d88fe11f4210803c803b0074016836a808709b405d8c54803b0304016804300a227847db8067003a011484880530106029402f888706ea0f343a68cb31136351403390911f6e0ef404682831e0d0296016837e80bf00742ae850b05920dd4041805300ce42447db83bd079a1d34659808d005a007462a84e71ffe12dc50d86491e0e352402f844713ea114c37a841f1409020e24f8083005a03941e6874d1966014c00e824d18aa139c25b80a51e0e0ef4033808d1e9626247fc815301c234dc2c8858d19823c7c1b940a5805a285a041c375191212dc016801d146e03941d38f2680a7014c1ba80a680a3010c01689e11f6e019c046801d2122020c0288ca118ba0dd478384b7014a12140e083cc814b02347db8067212231748014051805a28d400e855d0a16020c028837501620f343a68cb318aa12dc78383e10eba1d4c38d86bf014a00b450b8fd5005a150a052c50b003a095c25f8213014a146c144854505b902c6016838080a3019c8488fb7011a0b2408f80508107020c053c02d147a007474c87530ed21d3465983a9049a31541378fc50a1a33aa052c2510039020e285801d0aba0dd41648ff90149010e0168043070628e2021cfb7005a00742ae8eff00861eac799893713ca0b240228c891f3a221c25b814d148631542c787830682292a021c95109ca00b4021805313ca27a482b907718a22772029c04503e63f62021c02d13c200b451c8eff00ce42446448045011a17447ce814d077a108c1d186430c7e151431e84b707fa2544016801d1c86035c27b85210a46093c70283a101ee03d47c782470aca0c743c18f030ea633040f886ad06c63cc451e403d88460592016c0c3007a3d54021802d000a00747378b94807b010c05c8043005a0df410d803d000a00747378371197e020c3a6812519662ca443d8c54808702c4016c0c1014e3d5402180a700ce4244016803d003a1574029812f1cde00f4118837d043600b4045836500ea1fcc36582c30e9e08ec26b40538592019c8488fb70776022c38f805281ab00bc68a8074814f010c05380b9839209747fc8f4b1312053c1be821b005a00f400e812f01722d245be824d024a1bd406480750ffa301c36486cf0d960b0c33e8cb300ee1c6c3a7880118aa3ffc0738219051e207c25e87b281730df410d801d10061254041874d024a1d746598b1b18aa04ec7ea40a7808600740538e6f1755029e00e804306fa086c01688030106049406a8b2d014e33c405c40d58e9e1b2c3a687010436095c0188108814f0074401874d19661d741be821b0106049424a8e6f18aa2cb45b284b7042a3552041cf01197d010e0218f55003a093401680431ff201441ba812f1e96053c4c4825d007a00742ae8c0916fe2d3424a8cbf082a36fc092874d0ea6) (ReplayFast.packedGroup 6 0x1c00a80690122017c05f8095181501a6009801d00f2001c00a800500a2019402f80b7012a2ab202fc01300bd0196009807b003a01e400380150b06297c041831e80a3004c0038015003a00f402880b7152100f6009807b000e160c034831e8027004c01e801d00ca04540038015003a0224042806500f202546034085802600f400e8065000e0bdc03c8061070a331c201819900d6022411082d100a6004c00a80950776336c0428c0901722eac112812b1f462d24091815d170a05ec69f8cc1096e3bb205cce5f071e3af2042c01d00ca001c17b807900c20e146638403033201ac044822105a2014c1fe8013002a02541dd8cdb09f200fc24282590932303c33e82911ebe025c36d86d90e36340c66581b3068a195c4044053870a00fc1768052802700740328089016e01841c28007198e0eec66d803f0172125400980850e9a1d2c3868743011a2a7c1b483a7037615241268d7f020d021600e8089016e004c79b8a9e802700740328089016e02e424a8013000e0eec66d84f900c20e140cc8cc700d60bdc03c822108062a8411282d11f4604ac09182ef14ca057c042874d0eaa32cc37f8c55036a12dc0bd890701773ad46604085803a019404480b7000e004c0308385198e100c03c819900d60884168812b017229940af82251f460bbc1748123092a0eec66d8f4d071a02143c08c55096e3e32042cd030ec206d44ac844102f62a9c3248cc10cfa16543574013803a019404480b7000e0bdc55080130e9a32cc273801d011202dc5404013803a019404480b70172021424a80070776336c27c84e505ee005479b8f4d15060e341c78257042612fc1288fcd0efe1e043c280130e061d1c68187610e3a3ad40e785190432330478685eb02f61e7c39082a502be3f5c21f4085803a001c00a806505ee022403c8095016e33745508a81097e3c9c032801d011202dc00382f715422a0410980b904ae12fc7e68aa700f201841c28cc708060664035822105a2005404680850776336c27c84e5071e09443bf87850cae0d343a3871d0a320a2430e82671f9e202205cc01d000e005403c806501120254053c0b7153902161c2803f010a03641ad409580c20e140cc82f7007e221c01c4089803a0224032c01d00f2001c053800504b200f404a806501722f22032c0a7007a00145e480bb000e02541e1808d014e001400e8079007e2694443837500ca37f40588b3880cb00140038065089e413a05dc0a7000a2f340fb8b9481730e240768d1d197225cc25b830c816305d420840a7803a043405b8095800a01ec57440938786063443f8e6480f7028c00e807b011301a40038079017e020e1dd8cdb09f201841c28cc705ee00fc0458c891f3a053406c8281190e3d640ec407b80be028c03e80a3010601ec2ef4083821a1cc4041800500ca42c2041c0051792001403c8007134a040c650407b80d200740308385000e331c0458ff9131232247ce807b058101f604880be80f700740308385000e331c1fe8069033201e40ab80bf011632242708e2c80d3001c00e83bb19b613e417b8385002a00fc428405f8646001a029c2ef1f45014617b8038800f0144029800500be001c5e8405f8106017a003c007003a113403c803f070a0184701839f1ee23e34020807d03320fac0ef8f93017e354c7a990330116024c160405180a2017a020ce031ee23e347d184cf0081017e1068053800a014c028800700d231647aa805e80d300740298dbd00a22f340398b9480cb123c5e5405180f200746de8007007e0e140308e03073e3dc47c68da100fa06641f584cb12ce02fc04980411f463e4c81981e105b501061c2803f00a201042d181190572140c16d404180c240cc1b68d9b07360102029c095179e001c0298f55012a01945448253209641fc0d781ec80cb025400e84b71972017e1ba8e990e9a1b5438687b71511014e04a8069000e0254029805f003a1e5412380b718f2019403d900480cb31e425b8c8906ea01946ef8ada80bf2f3c00e823f096e02dc03c87950112091c491845d12b5014e04a8bcf014e017c25b805280bf017c0298a7d097e2a3a053c01d047e12dc5e7805380a62a2204ac01d000e00fc1c280611c063e34041844d00fa3d5405f409381160ee431e82290746190c06f407d811a0ef403e8fd8810700740038f711f1a01e401c8093017e0fac1c280610332350c2638177056a343c04a8083014b0294251409581160e7c7018061070a00fc1dc8cdb06da0e8c70286430742037c1ed40939f1a0e7c7018061070a00fc04683bd100e254410f83a3080638147c984f707423e8c1ed81311a5204a2044c01d0f2a05dc1238ee51a1d01ee5748d5f054d019625f8d5f15d9017e00e8cb906ea19fc5ca405384b62e52028cf431c9a1e9a01ccf8d1be205644d34007800a001c5e480050072014a01ec259007900e600280a70072001c7e9801c8073001c10e80510071014e0038bd080a3014400382a907523d343a586df00a6043403d809280a700142d5801d03ce2daa028c495000e00140288af121622fa2028c005000e2f3c1d48005092a001c79885470e9a32cc05f873100a22bb41288adb1312034c5674051800a0074743823f012a2b6a01cc20d000f007401f838500a2001c6de8fd9000e00746de8da100a2017c7da8039184a2c246148bbb030e))) (q (ReplayFast.packedGroup 6 0x408401485e103760bec06d40358916385c0c0819c8033002c05b803f003212dc1ae4019806a367400c800b0102010c0818111001a03ec62a87850dba025c760819b00fe01f2021c0351b3a041400e8c5518822552020c67d061d00d646a8389001602dc000c00100d6055c032801d03ee01ea015cd3503fa013a011c11d05aa102200fc0410015006600580b7003a002c01f835707123bd4020800b096e00541e18105001602040468019021631540a5878500ca1b74058802b01c1006662a87850dba00ac760810d12fe0362005c0010015005e00f80170201000e00080b90006000405c80131b221d6c3af8c470dde008c01780188023000400a806a8007004c6c8875b188e385c0088003002a37ec0444003802636443ad8c471c2e04543b286ff0ebe1bbc365848b023e02540018023816e0462001c0c70012000c0928e1903723d2403780eb06ea0a1c108820b013a0cba009c08b0545003607d8259014d0006011800d007a016c06f80a30392004c000402380ca177c006815880330494074400d8bbe02cc00c83b7001a008c05480ed019a008e08285ad0031003600c800d0b5a0412006c0b30a8e09c41db800d021d006600c80b3014604140708023021e03240bf9045188a365a011c1e70181006605983b7006a095c05f80d318a2006470480230086021c7568ce100b2015c198820f056500d6070803502be016c051827d016609c403280bd02d6043a05ec25d049a211201ac0b30a8e09c41db800d806a003400886e4815309b42128e8b1bde05ec1798137015100d60bf8e59006902ce06f805b80b6055a045c15f02a9020e03b870d1c4203a2039c6cb0dde3862035c0410015012e2428d031c210106020801d0106010400e80b700e6041412680df04de012c020801d008a02340858ff904ba04bc09587f50ffa02cc2dc8cf709b2338c29d81351c1e01ac2e6814680e7010400e807301073d5402540738082007401e804b1b8a098405b814f00c2137c62c8d9d06ea0f842d6898901c204ac087802f0192374406a86ef04361bec03d895911c2035a025c0df0082007405b80650e160182020c0df00e60964041804b0116113403d826f05c21c5c3c4828901ba08240208068809701cc041804b04b2037c046803d02c23d5c36d86d70f061c6c3b487110dde37fc25b80bd00ba09bc510828903760824014803906b60e241c2807b01ba01a205ec04b00c209bc5108289001e06ec10481eb05420ab407380e08117012c12c8061199a1b6c36b87830d961bbc6ff84b71a920d7469680e102560f841ba815d1c3101ce0468e4f0216037c082808b078201cc0328c591b3a0dd41258325007a3d5c1bc8da11b7a01a46fb807a80e7041403980de81170414727810b01da022c26f8d9d07c2092c08b803d1cfa08f2045c10501be0194039c6b700e605840ae807b007a3a04070408381be02f4032405b8026016c2ae801d00ca152404581f502761cd4034405b803a028c060804b0106016c03441599eaa00f20aac1550175055e00a810480b7097402d415381e2385c03e405b80b60ec4126877302a6010c3708209096e1c340f481bb1c4d054e1268f4e8297084c65b4149811e107c1d1412383421f340918830828b1bbc6e84123824606c40a140cd84da061c1da840f01521d24370407f819a023c0248169055a242426781c300fe07aa0a1c7e5110206ac419413b81060bdc6f84137870e1b82098c015061d020e847808282130e740e540dd875e3fa204dc3f111c501ae7f5885480730f5c04d40378c7a19ba00cc3b7006d000600e80c1000200e40b6810b1c9e01941c4823f1f3a0fac6a182fd029205ec00c40398002043c0bf80651b7a041412b8eac803305b47568039048e0bcc7a980191d0500e61db854b04e606f412280a880033d5400580c1008a33ec032803900d60004082406b82120374035403784e6318c8114007828a0b42000c21304ae001c000860e800f084c1388257000d00160028036825700140d440ff800a03fa08fc0051f5d046e0029010823300145044115800a2612089c005130d044600289b6821f00145b8410d800a2d12085c005136904260028c04820f00145d24105800a2fc2081c005152d03ee0028bfa81f300145fc40f1800a2fda076c00517d903960028b4281c300145a040df800a2fca06cc00516ed035e0028bf481a700144d740bf800a26ca05dc005163102e60028ad0812b00145bc4089800a2dea042c00516e901f60028b7280f700145f74079800a3002035c005178d01a60028bc480cb00145cf4061800a28a202fc0051741014e0028b2a80a300145d34047800a2652005c00515e5001e30782890016001c38b403d800a2faa00ec0051529004e051807c800f1c04088400580a201a400283a7008d00160038015000a004c60940058026007403c8007002a0efc034805100be0e1403082f700d6331c0cc8cdb080613e40028495007a0884168822500a604ac7d18123062e05ec1258cc1032616840328c1e807b001c009807b05ad0016003805f077e007466d84f900c20e146638403033201ac17b8051000a01a40098079002a00f411082d100a62ec412a8193183e19f4032c3fd0cae0d3435886af08d602ea028c013003a001c00a800500a202140324051800a0142042c0b7154501a6009801d00f2) (q (ReplayFast.packedGroup 6 0x1fe4185801a806f00dc00040618002001412e88cf0ffa125c174805480b70d2c06b401d849a00a2005c31b1d560074005405983be149c028405780da0e2a02ac06d0259014e036823280a301b4118404f842201fa01cc2c5007100ee04c803a801f0234007402782a6009a024c08d013501060468094802700140094037800a046a019c03308f100c60198482804f00140724025800a0382010c00500a5005e033808106e500160028069002e029c00f4017809e030c014807b00ae05c47a580611cde0192002c35f002e0004036800500b2350425b801100aa3fe437380ff048e0084032803105ce39da010c0bd020d005e0288059003e02340088049000201b41af805b02e202840f78041094a042c00b85cb0baa155c27884c7006e3c1c25a802700420714012808901fa17ec77e831d0016025c056806b01ad0226046803f0202021c15585af014602e2012c497061230e4080401780a20164008835f003e016c000806d009205c40f7804102161294050808d004a122404480930ab2059c00e808b0c82035c0588497045a218c00b8c3905d60a4c0fd80ab0422067c02f81070c9a2092058c31d1b6201aa00bc497192a0c244348133002e0242044c025009207bc52a8e8d18ea3e7417180cf0a62149408483de804b01240f780a91d1a31d401280cf1b8d0106008830f0b6a010401680891be6021c441402d8aae00b2044c0a900923a3463a8f9d008610840128d31011e0224011405b9ff20162028c00119fe0004036835f20de01442c180bb02e60fcc6c48011198a352400080470e7e2ebc47b84c70f1e114422a805b0cb6156c05b4051817605cc1f98d891d1e33146a48049000201b41af906f0716011c02888f7098e0234058878f023a0c4c22a40bb9d1e091c66283751a9212dc00080550062084405d40bd806202ee7348c571ced01fe12b807f051d02e6656829e803b32b418a400b803a002a05bc7b90015008e6568022806f32b401b40b5995a0502059cfdd001502c6656816e815f32b462e409b995a026a056ccad0d0502a62c7800a814f1eac00540a5995a0482051cdf50015027677f800a81333edc005409799e2002a04accad088d024e656863c812302d4005408f815a002a046c3c30015022e65683a2811309d40054087815e002a040c3bd0015019e033800a80ff00c438b87190e023d8200cc01900fe20ac34c881680ff1a2c3498814802b32b400a4039866a0ce401c862280d7085c03586950d1e1a6c481406b80d61a4c34c892080d723fc345890080c7047c078841700f900e62ab803880bb1244076402982ae007a00cc827104a1a344054007995a002c1e08425031a33a409c80070052006406180451fa23f241838f52800f002c212809300b2001c3d5811d02d6369a003c00b00b202dc2128093031a0f0400380b51982018c1c58c9f1f39001e656800b084a0f0402c83a3016e167402e8007048e05ac7c7405d80160dd44a88004800f002c02c80b7031a3a2c095800b195a109402c859f052212941e083a30b22167413a8277016e0634745812f012633a409c87fd1032027c1c58eb107fa001c716830706020ada02cc0c3009f01b400040438b4e14941ae403f824606840a181ad035e1f8a01dce4f077216340778d06807314142d340338782002a015c06d025d007619d82ff067a02d200ac601006d003e0478028801b0844032400180c2002c04680190002003c00f83c3010200ac006810b00510036070803d002a066c00686d90ec21b6c388801900560f840828a2d04b200640ea81351c1e002c02e818b007e02041e180ed084a0634049812907a6053413386c307ee0194304801c805700641f0810b005600f4070810f1d7210544268033009d003600580591d720032015c00b0102023400c8c5d01c2055c076810f04b233e2014c09b0aae0522007c061001e002a00ec549048238a417981bb01a208940f5400180c2002c000800f816e0072000c24b00521214048806100160174046803b19aa00641f083f307de0fd400f803d0a1e055c08581611eae26b479e8d070db61b4c36c80d7021e1c4462387610cfa1054221864900560194000817b1d9204fc00782f304f2036c03d8e8d005b13c415d40018216002c00f83c308fe049c000402b80163cf4087805d00320fcc00f82210216055c01e83c307ea0fbc046803b19aa010c06280f30196328c112817b1f4600b2014c01f00c2002c02e808d0076335400c83e1002a0fcc1f783f500d6088479e802b005201fc07d807d1d821b6c3c187110b1e3a3481088af007101fe00c800b07ea0174046803b19aa0fbc1f083f30056341c1e18f0f081a0e8a015c11102261054787402980d6018400c800b00ba023401d8cd50052163c746402980c20064005801507ea0174046803b19aa0fbc683806b1e7a08841f983c30122175403f802901ee03d40658089010e37d46fc84fb19b612d40158206810f0184005805d011a00ec048801500320fcc1fa806b1e7a175403f802901ee03d4110826505fe021a044c4b1067637e4132808786320c841a6866e80ff0184256823f01220002035c06100320f841f9803d022e03b202dc531014900e666a85490aca09fc25b86490072010a02cc0991eae00cc0724057816e002a001c085017610b4001404f9d8e1b5c0d381448087) (ReplayFast.packedGroup 5 0x233fc0088029003a005400f8037004a002c0018009000e000401b80050056003c0098017001a006a00bc02d0b6a029c33e8045002e0aec2d3839d03f2071c04780870062029401140178a5a149c1ac400f8b6a029c33e80450e6e1a1404380431f39002600f8015003a00dc012800b0006001c283800100a23dcc00280130056006a001c001011a04c47278f7300a2000c0048001000a00ac24f850f0fe10026813810b001d000e0008f7300a20014001817700561f3c0a8810e800700040178549000a00241ba80750d9232cc03b86f3004e315425b8f0707c23744001400b8002007400a801f004a00dc04680170262002c10d80791eaa262407c803501b1002e2a4800104ba3d544c4801300120dd403a86c90d9e32cc03b871b051e0d1462a8fff096e1924783800b07c205e2004c06300260004017804506b23e7425b83e11cc61b2437c871700de0a24026800904ce03a404886eb02f6311c627813d004e122c04240178002001400380190a16086c00b82cf057a0b34089805500a6054400dc7e9013e1f3a00bc0050002142c10d8e4f015219f4003808d008a006c2ed8421011600ac01080171f3a32840a68013013a00cc018848502f6074c37e40178b9a015c1a983fd0076005c3fe80590fe50086210804500020d647838375015e0f4c03a8013006600c402586cc8037000410d8e4f0152072401785491dde354c1f080af06b2004c1ba807500e60354364877f0e320a5c06480c700ee020c10c811500fa09a407582950f7d006603d8001000a16d4015825d0ff9005601b801f011a006c02d8001002a0b0c7b980510fe622ac62d8039066e02ca00ac01b01ae007402d8005000200ac022801506ba3e7425b8c93009e20443fe881b0042027c18487db01c6201200ac005000200ac2858583008a00f43fc8811013e1f5400a842d008e0d6440685390a5214ec409880f0fde179c3c384a70422130a00ac005000200ac04684a5002a004c00c803f000e02e201ec005000200ac03087fd062220a43268049069e010401e4049857a21a44414041800a00040158041015e01744104047896e131c02785fd008e012402f4061811a01140008e4f00ca0d6425b84c7047214bc0278061008e027c18880710092019a032ce4f011a14e429d8061013e0c44038806700ca182c0204065800a000401580b500c9019e0028001005612941498013000e019602e882510461a244134061800a000401580451de21fa42528015042210e402f401b803a016c0008005006e01841618cf709b200ac29d825d1e96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23065 : (runProg 6 (evenMask 217) (s23065,get4 s23065 0) p23065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h56 h72 h80 h85 h94 h98 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4965,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),Z6760,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2211,(R Z7808 u104 104),Z2211,Z2211⟩,(R u121 Z2978 121)⟩,⟨⟨(R u72 Z180 72),Z5261,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 Z1202 24),(R (R Z6952 u44 44) u108 108),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2433,Z3259⟩,⟨⟨Z506,Z5751,Z506,Z506⟩,⟨(R u94 Z1528 94),(R (R Z7156 u44 44) u108 108),(R u94 Z1528 94),(R u94 Z1528 94)⟩,Z2641,Z3489⟩,⟨⟨(R u16 Z728 16),Z6258,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1842 u34 34) u44 44),(R (R Z7380 u44 44) u108 108),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,(R Z2805 u102 102),Z3814⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5038 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z6805,Z1019,Z1019⟩,⟨(R u101 Z2313 101),Z7833,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z298 u102 102),Z5338,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1307,(R (R Z7018 u44 44) u108 108),Z1307,Z1307⟩,(R (R Z2485 u80 80) u104 104),Z3294⟩,⟨⟨(R u91 Z558 91),Z5872,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1551 94),Z7184,(R u94 Z1551 94),(R u94 Z1551 94)⟩,Z2674,Z3564⟩,⟨⟨(R u16 Z780 16),Z6392,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1903 101),(R Z7540 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2850,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5084 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6869,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R Z2353 u38 38),(R u121 Z3143 121)⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z5412 u56 56),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1384 91),Z7034,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2559,Z3327⟩,⟨⟨(R Z643 u5 5),(R Z6070 u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1597 91),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2696,Z3658⟩,⟨⟨(R u65 Z859 65),(R Z6618 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1999 101),Z7559,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2924 57),Z4287⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5176,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z6899,Z1140,Z1140⟩,Z2404,Z3198⟩,⟨⟨Z475,Z5506,Z475,Z475⟩,⟨(R u91 Z1422 91),Z7089,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u98 Z2587 98),Z3384⟩,⟨⟨(R u16 Z686 16),(R (R Z6144 u44 44) u108 108),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1786,Z7311,Z1786,Z1786⟩,Z2762,Z3746⟩,⟨⟨Z925,(R (R Z6724 u44 44) u108 108),Z925,Z925⟩,⟨Z2117,Z7789,Z2117,Z2117⟩,(R u121 Z2945 121),Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4999,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,(R Z6771 u104 104),Z989,Z989⟩,⟨(R Z2220 u108 108),(R (R Z7819 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z191,(R Z5294 u56 56),Z191,Z191⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z7002 u44 44) u108 108),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,Z2438,Z3265⟩,⟨⟨Z510,(R Z5783 u56 56),Z510,Z510⟩,⟨(R u94 Z1537 94),Z7161,(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2646,Z3512⟩,⟨⟨Z739,Z6270,Z739,Z739⟩,⟨(R u98 Z1860 98),Z7386,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z2830 u56 56),Z3820⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5052 u56 56),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1031,(R (R (R Z6856 u44 44) u104 104) u108 108),Z1031,Z1031⟩,⟨(R u101 Z2322 101),Z7838,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5366,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u94 Z1344 94),Z7022,(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u121 Z2516 121),Z3307⟩,⟨⟨Z593,Z5974,Z593,Z593⟩,⟨(R u27 Z1560 27),Z7206,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2679,Z3572⟩,⟨⟨(R u16 Z787 16),Z6580,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 Z1961 37),(R Z7545 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2855,Z3873⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5098 u56 56),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z6873,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,Z2362,Z3158⟩,⟨⟨(R u1 Z411 1),Z5418,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1389 91),Z7047,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2571,Z3352⟩,⟨⟨Z668,(R (R Z6076 u44 44) u108 108),Z668,Z668⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z7272 u44 44) u108 108),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,(R u37 (R u21 Z2710 21) 37),Z3670⟩,⟨⟨Z883,(R (R Z6635 u44 44) u108 108),Z883,Z883⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7776 u44 44) u108 108),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2931 121),(R Z4658 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5192,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z6913,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,Z2412,(R u94 Z3202 94)⟩,⟨⟨Z481,Z5529,Z481,Z481⟩,⟨(R u91 Z1426 91),(R (R Z7138 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2600,Z3390⟩,⟨⟨Z704,Z6160,Z704,Z704⟩,⟨Z1811,Z7317,Z1811,Z1811⟩,(R Z2778 u38 38),Z3756⟩,⟨⟨Z932,Z6729,Z932,Z932⟩,⟨(R (R Z2141 u34 34) u44 44),Z7794,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,(R u57 Z2949 57),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5008 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1001 24),Z6776,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z2281 37),(R (R Z7823 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z247,Z5300,Z247,Z247⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7006,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u16 Z2445 16),Z3271⟩,⟨⟨(R u27 Z531 27),(R Z5819 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1541 94),Z7168,(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2661,Z3524⟩,⟨⟨Z770,Z6368,Z770,Z770⟩,⟨(R u37 Z1883 37),Z7393,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2836,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5062,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),(R Z6860 u104 104),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2335,Z7848,Z2335,Z2335⟩,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z335 72),Z5383,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1357,Z7026,Z1357,Z1357⟩,(R u121 Z2529 121),Z3313⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z6002 u44 44) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1572 27),Z7210,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2685,Z3579⟩,⟨⟨(R u16 Z796 16),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 Z1971 37),(R (R Z7549 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2886,Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5133,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1102 21),Z6878,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2377 u102 102),(R Z3180 u30 30)⟩,⟨⟨(R u65 Z443 65),Z5461,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),(R Z7060 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2578,Z3359⟩,⟨⟨(R u16 Z672 16),Z6102,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7276 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 Z2729 101),Z3692⟩,⟨⟨Z906,(R (R Z6640 u44 44) u108 108),Z906,Z906⟩,⟨(R u57 Z2076 57),(R (R Z7780 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2936 121),Z4908⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5208,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 Z1158 24),(R Z6924 u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2421,Z3211⟩,⟨⟨Z485,Z5595,Z485,Z485⟩,⟨Z1446,Z7143,Z1446,Z1446⟩,Z2621,Z3441⟩,⟨⟨(R u94 Z714 94),Z6198,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1815 u97 97),(R (R (R Z7370 u44 44) u104 104) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2790,Z3786⟩,⟨⟨(R u27 Z941 27),Z6744,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z2160 98),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z2953 57),Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5017 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1007 24),Z6800,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u101 Z2304 101),(R (R Z7827 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5328,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7012 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u16 Z2455 16),Z3280⟩,⟨⟨(R u91 Z548 91),Z5850,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1547 94),(R Z7180 u104 104),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R Z2669 u56 56),Z3547⟩,⟨⟨(R Z774 u80 80),(R (R Z6374 u44 44) u108 108),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 Z1896 101),Z7534,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2841,Z3841⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5076,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1047 21),(R (R Z6865 u44 44) u108 108),(R u21 Z1047 21),(R u21 Z1047 21)⟩,Z2345,(R u121 Z3132 121)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5400,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1380 91),Z7030,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2542,Z3319⟩,⟨⟨Z634,Z6018,Z634,Z634⟩,⟨(R u91 Z1586 91),(R (R Z7258 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2690,Z3620⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z6610 u104 104),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 Z1995 101),Z7554,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R Z2908 u88 88) u104 104),Z4059⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5168 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1111 24),(R (R Z6894 u44 44) u108 108),(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2382,(R u94 Z3193 94)⟩,⟨⟨Z459,(R Z5490 u56 56),Z459,Z459⟩,⟨(R u27 Z1398 27),Z7066,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u98 Z2583 98),Z3376⟩,⟨⟨Z678,Z6134,Z678,Z678⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7282,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u101 Z2740 101),Z3724⟩,⟨⟨Z913,Z6668,Z913,Z913⟩,⟨(R u121 Z2102 121),Z7785,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2941 121),Z4915⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5244,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z6928,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2429,Z3234⟩,⟨⟨Z498,Z5735,Z498,Z498⟩,⟨(R Z1470 u30 30),(R (R Z7152 u44 44) u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2632,Z3470⟩,⟨⟨(R Z719 u80 80),Z6222,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1825,(R Z7374 u104 104),Z1825,Z1825⟩,(R Z2800 u102 102),Z3799⟩,⟨⟨(R u91 Z967 91),(R Z6756 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2170,(R Z7804 u104 104),Z2170,Z2170⟩,(R u121 Z2974 121),Z4955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4983,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z979 91),Z6761,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2214,(R Z7811 u104 104),Z2214,Z2214⟩,(R u121 Z2979 121)⟩,⟨⟨Z181,(R Z5264 u56 56),Z181,Z181⟩,⟨(R u24 Z1203 24),Z6954,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2434,Z3260⟩,⟨⟨Z507,Z5752,Z507,Z507⟩,⟨(R u94 Z1531 94),Z7158,(R u94 Z1531 94),(R u94 Z1531 94)⟩,Z2642,Z3491⟩,⟨⟨(R u16 Z729 16),(R Z6262 u104 104),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u98 Z1847 98),(R (R Z7381 u44 44) u108 108),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2806,Z3816⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5039,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z6849 u44 44) u108 108),Z1025,Z1025⟩,⟨(R u101 Z2316 101),Z7834,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3076 u44 44)⟩,⟨⟨Z300,(R Z5348 u56 56),Z300,Z300⟩,⟨(R Z1329 u30 30),(R (R Z7019 u44 44) u108 108),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3298⟩,⟨⟨Z565,Z5918,Z565,Z565⟩,⟨(R u94 Z1552 94),Z7185,(R u94 Z1552 94),(R u94 Z1552 94)⟩,Z2675,Z3568⟩,⟨⟨(R u16 Z781 16),(R Z6570 u104 104),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z7541 u104 104),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,Z2852,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5086,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6870,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R Z2354 u38 38),(R u121 Z3149 121)⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R Z5413 u56 56),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1385 91),Z7037,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2565 u34 34),Z3339⟩,⟨⟨Z645,(R Z6072 u104 104),Z645,Z645⟩,⟨(R u91 Z1598 91),(R Z7266 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2697,Z3661⟩,⟨⟨(R u65 Z866 65),(R Z6628 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z2000 101),Z7564,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2926 57),(R Z4299 u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5177,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u94 Z1141 94),(R Z6909 u104 104),(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2406,(R u94 Z3199 94)⟩,⟨⟨Z478,Z5507,Z478,Z478⟩,⟨(R u91 Z1423 91),Z7090,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2589,Z3385⟩,⟨⟨Z689,Z6146,Z689,Z689⟩,⟨Z1787,(R Z7312 u104 104),Z1787,Z1787⟩,(R (R Z2774 u38 38) u56 56),Z3747⟩,⟨⟨Z927,Z6726,Z927,Z927⟩,⟨Z2124,Z7790,Z2124,Z2124⟩,Z2946,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5005,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z995 24),(R (R Z6772 u44 44) u108 108),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z2221 u108 108),(R (R Z7820 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z2998⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z5295,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z7003,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,(R u16 Z2439 16),Z3267⟩,⟨⟨Z511,(R Z5798 u56 56),Z511,Z511⟩,⟨(R u94 Z1538 94),Z7164,(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2647,Z3517⟩,⟨⟨Z764,Z6282,Z764,Z764⟩,⟨(R (R Z1869 u104 104) u108 108),Z7387,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2831 u56 56),Z3821⟩⟩,⟨⟨⟨Z35,Z5056,Z35,Z35⟩,⟨Z1035,(R Z6857 u104 104),Z1035,Z1035⟩,⟨Z2325,Z7840,Z2325,Z2325⟩,(R Z3102 u108 108)⟩,⟨⟨(R u72 Z331 72),(R Z5369 u56 56),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u94 Z1345 94),Z7023,(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u121 Z2519 121),Z3308⟩,⟨⟨Z605,Z5976,Z605,Z605⟩,⟨(R u27 Z1565 27),(R Z7207 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2680,Z3574⟩,⟨⟨(R u16 Z789 16),Z6588,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 Z1962 37),(R (R Z7546 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2856,Z3874⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5103,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z6874,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,Z2368,Z3166⟩,⟨⟨(R u65 Z434 65),Z5424,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1390 91),Z7050,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u98 Z2573 98),Z3353⟩,⟨⟨Z669,Z6084,Z669,Z669⟩,⟨(R u24 (R u16 Z1626 16) 24),(R (R Z7273 u44 44) u108 108),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,(R u37 (R u21 Z2716 21) 37),Z3689⟩,⟨⟨Z898,(R (R Z6636 u44 44) u108 108),Z898,Z898⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7777 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2932 121),(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5196,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z6914,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,Z2415,(R u94 Z3203 94)⟩,⟨⟨Z482,Z5535,Z482,Z482⟩,⟨(R u91 Z1427 91),Z7140,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2604,Z3412⟩,⟨⟨(R u94 Z705 94),Z6170,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1812 u97 97),(R (R Z7363 u44 44) u108 108),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R (R Z2779 u38 38) u56 56),Z3763⟩,⟨⟨Z933,Z6734,Z933,Z933⟩,⟨(R u98 Z2148 98),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z2950 57),Z4938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5009,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 Z1002 24),Z6797,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z2284 37),(R (R Z7824 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5317,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7008,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2449,Z3274⟩,⟨⟨(R u91 Z541 91),(R Z5839 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1544 94),Z7170,(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2662,Z3525⟩,⟨⟨(R Z771 u80 80),(R Z6370 u104 104),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1885 37),(R Z7531 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2837,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5066,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u88 88),(R Z6862 u104 104),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2339,Z7849,Z2339,Z2339⟩,(R u57 Z3117 57)⟩,⟨⟨(R u72 Z336 72),(R Z5386 u56 56),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u27 Z1377 27),Z7027,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2532 121),Z3316⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6004 u44 44) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1580 91),Z7212,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2686,Z3589⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 Z1972 37),(R (R Z7550 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2887,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5135,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1105 21),Z6879,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R Z2379 u102 102),(R Z3181 u30 30)⟩,⟨⟨(R u65 Z447 65),Z5462,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z7061 u44 44) u108 108),Z1394,Z1394⟩,(R u98 Z2579 98),Z3372⟩,⟨⟨(R u16 Z673 16),Z6106,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u98 Z1752 98),Z7279,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u101 Z2732 101),Z3694⟩,⟨⟨Z907,(R (R Z6644 u44 44) u108 108),Z907,Z907⟩,⟨(R u121 Z2093 121),(R (R Z7781 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2937 121),Z4909⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5218 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1164 21),(R (R Z6925 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2424,Z3219⟩,⟨⟨Z489,(R Z5634 u56 56),Z489,Z489⟩,⟨Z1447,(R (R (R Z7145 u44 44) u104 104) u108 108),Z1447,Z1447⟩,Z2623,Z3443⟩,⟨⟨Z715,Z6200,Z715,Z715⟩,⟨(R Z1817 u97 97),(R Z7371 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2792,Z3789⟩,⟨⟨(R u27 Z945 27),Z6748,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u98 Z2161 98),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u57 Z2955 57),(R Z4948 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5025 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1008 24),Z6801,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z2307 101),(R (R Z7828 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u72 Z284 72),Z5333,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7013 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2464,Z3283⟩,⟨⟨(R u91 Z550 91),Z5851,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1548 94),(R (R Z7181 u44 44) u108 108),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R Z2670 u56 56),Z3550⟩,⟨⟨(R Z775 u80 80),(R (R Z6376 u44 44) u108 108),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 Z1897 101),Z7537,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2842,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5078,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1051 21),(R (R Z6866 u44 44) u108 108),(R u21 Z1051 21),(R u21 Z1051 21)⟩,Z2348,(R u121 Z3136 121)⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5401,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u91 Z1381 91),Z7031,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2548,Z3321⟩,⟨⟨Z637,Z6019,Z637,Z637⟩,⟨(R u91 Z1590 91),Z7259,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2692,Z3642⟩,⟨⟨Z830,(R Z6612 u104 104),Z830,Z830⟩,⟨(R u101 Z1996 101),Z7555,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2909 u88 88) u104 104),Z4063⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5173,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,Z6896,Z1114,Z1114⟩,Z2394,(R u94 Z3194 94)⟩,⟨⟨Z462,Z5491,Z462,Z462⟩,⟨(R u27 Z1399 27),Z7086,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u98 Z2584 98),Z3378⟩,⟨⟨Z680,Z6136,Z680,Z680⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7284,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R Z2748 u85 85),Z3742⟩,⟨⟨Z916,Z6692,Z916,Z916⟩,⟨(R u121 Z2106 121),Z7786,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2942 121),(R Z4917 u56 56)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5251,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z6931,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2430,Z3239⟩,⟨⟨Z500,Z5736,Z500,Z500⟩,⟨(R u94 Z1477 94),(R (R Z7153 u44 44) u108 108),(R u94 Z1477 94),(R u94 Z1477 94)⟩,Z2633,Z3471⟩,⟨⟨Z724,Z6223,Z724,Z724⟩,⟨Z1828,(R Z7375 u104 104),Z1828,Z1828⟩,(R Z2802 u102 102),Z3810⟩,⟨⟨(R u91 Z970 91),(R (R Z6757 u44 44) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2193 u44 44),(R Z7805 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2975 121),Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4987 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z6765,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2217 u108 108),(R Z7812 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u72 Z185 72),Z5292,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 Z1206 24),Z6956,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2435,Z3262⟩,⟨⟨Z508,(R Z5770 u56 56),Z508,Z508⟩,⟨(R u94 Z1533 94),Z7159,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2644,Z3495⟩,⟨⟨(R u16 Z732 16),(R Z6263 u104 104),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u98 Z1848 98),Z7384,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2827 u56 56),Z3817⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5040,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1029,Z6850,Z1029,Z1029⟩,⟨(R u101 Z2317 101),Z7835,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3091⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5356,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1330 u30 30),(R (R Z7020 u44 44) u108 108),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3299⟩,⟨⟨(R u16 Z576 16),Z5962,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1554 27),Z7186,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2676,Z3569⟩,⟨⟨(R u16 Z783 16),(R (R Z6576 u44 44) u108 108),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 Z1959 37),(R Z7543 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2853,Z3866⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5088,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6871,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R Z2355 u38 38),(R u121 Z3150 121)⟩,⟨⟨Z406,Z5415,Z406,Z406⟩,⟨(R u91 Z1387 91),Z7039,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2568,Z3341⟩,⟨⟨Z665,(R (R Z6073 u44 44) u108 108),Z665,Z665⟩,⟨Z1606,(R Z7268 u104 104),Z1606,Z1606⟩,Z2700,Z3663⟩,⟨⟨(R u65 Z872 65),(R (R Z6632 u44 44) u108 108),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R (R Z7769 u44 44) u104 104) u108 108),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 Z2929 57),(R Z4354 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5190,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z6910 u44 44) u108 108),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,Z2407,(R u94 Z3200 94)⟩,⟨⟨Z479,Z5508,Z479,Z479⟩,⟨(R u91 Z1424 91),Z7092,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2594,Z3386⟩,⟨⟨Z702,Z6154,Z702,Z702⟩,⟨Z1788,(R (R Z7313 u44 44) u108 108),Z1788,Z1788⟩,(R (R Z2776 u38 38) u56 56),Z3749⟩,⟨⟨Z930,Z6727,Z930,Z930⟩,⟨Z2136,Z7792,Z2136,Z2136⟩,(R u57 Z2947 57),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5006,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z996 24),Z6773,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2276,(R (R Z7821 u44 44) u108 108),Z2276,Z2276⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z5296,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z7004,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,Z2443,Z3268⟩,⟨⟨(R u27 Z518 27),(R Z5813 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1539 94),Z7165,(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2651,Z3519⟩,⟨⟨Z765,Z6284,Z765,Z765⟩,⟨(R u37 Z1879 37),Z7389,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2833,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5059,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),(R Z6858 u104 104),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2329,Z7843,Z2329,Z2329⟩,(R u57 Z3106 57)⟩,⟨⟨(R u72 Z332 72),Z5375,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u94 Z1350 94),Z7024,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u121 Z2523 121),Z3311⟩,⟨⟨(R Z612 u80 80),Z5994,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1566 27),(R (R Z7208 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2683,Z3575⟩,⟨⟨(R u16 Z790 16),Z6590,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 Z1969 37),(R (R Z7547 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2857,Z3875⟩⟩,⟨⟨⟨Z88,Z5115,Z88,Z88⟩,⟨(R u24 (R u21 Z1099 21) 24),Z6875,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,Z2374,Z3172⟩,⟨⟨(R u65 Z437 65),Z5457,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1391 91),Z7054,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2574,Z3355⟩,⟨⟨Z670,Z6088,Z670,Z670⟩,⟨(R u94 Z1645 94),(R (R Z7274 u44 44) u108 108),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u37 (R u21 Z2719 21) 37),Z3690⟩,⟨⟨Z904,(R (R Z6637 u44 44) u108 108),Z904,Z904⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z7778 u44 44) u108 108),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2933 121),Z4904⟩⟩,⟨⟨⟨Z141,Z5201,Z141,Z141⟩,⟨(R u24 (R u21 Z1151 21) 24),Z6915,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,Z2416,(R u94 Z3204 94)⟩,⟨⟨Z483,(R Z5568 u56 56),Z483,Z483⟩,⟨(R u91 Z1429 91),Z7141,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2616,Z3413⟩,⟨⟨Z706,Z6178,Z706,Z706⟩,⟨(R Z1813 u97 97),Z7364,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2784,Z3776⟩,⟨⟨Z934,(R Z6740 u104 104),Z934,Z934⟩,⟨Z2150,(R (R (R Z7798 u44 44) u104 104) u108 108),Z2150,Z2150⟩,(R u57 Z2951 57),Z4939⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1003,(R Z6798 u104 104),Z1003,Z1003⟩,⟨(R u37 Z2285 37),(R (R Z7825 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5320,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u16 Z2450 16),Z3276⟩,⟨⟨(R u91 Z544 91),(R Z5843 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1545 94),Z7174,(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2663,Z3545⟩,⟨⟨(R Z772 u80 80),(R Z6372 u104 104),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7532 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2839,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5067,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),(R (R Z6863 u44 44) u108 108),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2341,(R u57 Z3123 57)⟩,⟨⟨Z352,Z5388,Z352,Z352⟩,⟨(R u91 Z1378 91),Z7028,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2537 u97 97),Z3317⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6006,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1584 91),Z7213,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2688,Z3596⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 Z1973 37),(R (R Z7551 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2890,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1107 24),Z6880,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R Z2380 u102 102),Z3187⟩,⟨⟨(R u65 Z450 65),Z5463,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z7064,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2580,Z3373⟩,⟨⟨(R u16 Z675 16),Z6114,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7280,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u101 Z2734 101),Z3696⟩,⟨⟨Z909,Z6653,Z909,Z909⟩,⟨(R u121 Z2096 121),Z7782,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2939 121),Z4910⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5231 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1193,Z6926,Z1193,Z1193⟩,Z2427,Z3232⟩,⟨⟨Z492,Z5699,Z492,Z492⟩,⟨(R u21 Z1461 21),(R Z7149 u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2626,Z3446⟩,⟨⟨(R u94 Z716 94),(R (R Z6208 u44 44) u108 108),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1818,(R Z7372 u104 104),Z1818,Z1818⟩,Z2794,Z3792⟩,⟨⟨(R u27 Z954 27),Z6750,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z2163 98),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u57 Z2956 57),Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1013,Z6803,Z1013,Z1013⟩,⟨(R u101 Z2310 101),(R (R Z7830 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3052⟩,⟨⟨(R u72 Z285 72),(R Z5336 u56 56),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7016 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2482 u104 104) u108 108),Z3291⟩,⟨⟨(R u91 Z554 91),Z5852,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1549 94),Z7182,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R Z2672 u56 56),Z3551⟩,⟨⟨Z776,Z6380,Z776,Z776⟩,⟨(R u101 Z1901 101),Z7538,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2845,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5079,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1057 21),(R (R Z6867 u44 44) u108 108),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R Z2350 u38 38),(R u121 Z3137 121)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5402,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u91 Z1382 91),Z7032,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2552,Z3325⟩,⟨⟨(R Z640 u5 5),Z6036,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1591 91),Z7261,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2694,Z3645⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6614 u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1997 101),Z7556,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z2910 u88 88) u104 104),Z4074⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5174 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1138 94),Z6897,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2398,Z3195⟩,⟨⟨Z465,Z5492,Z465,Z465⟩,⟨(R u27 Z1401 27),(R Z7087 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2585,Z3380⟩,⟨⟨(R u16 Z682 16),(R Z6138 u104 104),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7285,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2753,Z3743⟩,⟨⟨Z921,Z6717,Z921,Z921⟩,⟨(R u121 Z2109 121),Z7787,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2943 121),Z4918⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5253,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z6950,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2431,Z3245⟩,⟨⟨Z501,Z5737,Z501,Z501⟩,⟨(R u94 Z1483 94),(R (R Z7154 u44 44) u108 108),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2636,Z3472⟩,⟨⟨(R u16 Z725 16),Z6224,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1837,(R (R Z7377 u44 44) u108 108),Z1837,Z1837⟩,(R Z2803 u102 102),Z3811⟩,⟨⟨(R u91 Z971 91),Z6758,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2207,(R Z7806 u104 104),Z2207,Z2207⟩,(R u121 Z2976 121),(R Z4962 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4995,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,Z6770,Z985,Z985⟩,⟨(R Z2219 u108 108),(R (R Z7818 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u72 Z186 72),Z5293,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 Z1212 24),Z6957,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2437,Z3264⟩,⟨⟨Z509,(R Z5775 u56 56),Z509,Z509⟩,⟨(R u94 Z1535 94),Z7160,(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2645,Z3496⟩,⟨⟨(R u16 Z733 16),(R Z6264 u104 104),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1854,Z7385,Z1854,Z1854⟩,(R Z2829 u56 56),Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5041,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,Z6851,Z1030,Z1030⟩,⟨(R u101 Z2320 101),Z7837,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3100⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5358,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1332 u30 30),(R (R Z7021 u44 44) u108 108),(R Z1332 u30 30),(R Z1332 u30 30)⟩,(R u57 Z2490 57),Z3301⟩,⟨⟨(R u16 Z582 16),Z5966,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1559 27),Z7187,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2677,Z3570⟩,⟨⟨(R u16 Z784 16),Z6578,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 Z1960 37),(R Z7544 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2854,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5095,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z6872,Z1095,Z1095⟩,Z2356,Z3155⟩,⟨⟨(R u1 Z408 1),Z5417,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1388 91),(R (R Z7046 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u98 Z2570 98),Z3351⟩,⟨⟨Z666,(R (R Z6075 u44 44) u108 108),Z666,Z666⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z7269 u104 104),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,(R u37 Z2703 37),Z3668⟩,⟨⟨(R Z878 u85 85),(R (R Z6633 u44 44) u108 108),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7772 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2930 121),Z4502⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5191,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z6912,Z1148,Z1148⟩,Z2411,Z3201⟩,⟨⟨Z480,Z5527,Z480,Z480⟩,⟨(R u91 Z1425 91),Z7093,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2597,Z3388⟩,⟨⟨(R u94 Z703 94),Z6158,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1799,Z7315,Z1799,Z1799⟩,(R (R Z2777 u38 38) u56 56),Z3750⟩,⟨⟨Z931,Z6728,Z931,Z931⟩,⟨(R Z2140 u44 44),Z7793,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2948 57),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5007,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1000 24),Z6775,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z2278 37),(R (R Z7822 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z5297,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z7005,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,(R u16 Z2444 16),Z3270⟩,⟨⟨(R u27 Z522 27),Z5815,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1540 94),Z7167,(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2656,Z3521⟩,⟨⟨Z768,Z6366,Z768,Z768⟩,⟨(R u37 Z1880 37),Z7390,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2834,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5061,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),(R Z6859 u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2332,Z7846,Z2332,Z2332⟩,(R u57 Z3110 57)⟩,⟨⟨(R u72 Z334 72),(R Z5378 u56 56),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u94 Z1351 94),Z7025,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u121 Z2525 121),Z3312⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5996,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1570 27),Z7209,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2684,Z3577⟩,⟨⟨(R u16 Z793 16),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 Z1970 37),(R (R Z7548 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2858,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5131,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1101 21),Z6877,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2376 u102 102),Z3175⟩,⟨⟨(R u65 Z441 65),(R Z5460 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1392 91),Z7059,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u98 Z2577 98),Z3357⟩,⟨⟨Z671,Z6092,Z671,Z671⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7275 u44 44) u108 108),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u37 (R u21 Z2720 21) 37),Z3691⟩,⟨⟨Z905,(R (R Z6639 u44 44) u108 108),Z905,Z905⟩,⟨(R u57 Z2067 57),(R (R Z7779 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2934 121),Z4905⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5204 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z6916,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,Z2420,Z3205⟩,⟨⟨Z484,Z5591,Z484,Z484⟩,⟨(R u91 Z1430 91),Z7142,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2618,Z3415⟩,⟨⟨(R u94 Z707 94),Z6180,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1814 u97 97),Z7366,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2786,Z3784⟩,⟨⟨Z935,(R (R Z6741 u44 44) u108 108),Z935,Z935⟩,⟨(R u98 Z2152 98),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u57 Z2952 57),Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5011,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z6799 u44 44) u108 108),Z1005,Z1005⟩,⟨(R u37 Z2291 37),(R (R Z7826 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5323 u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7010 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u16 Z2451 16),Z3277⟩,⟨⟨(R u91 Z546 91),(R Z5847 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1546 94),Z7179,(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2667,Z3546⟩,⟨⟨(R Z773 u80 80),(R (R Z6373 u44 44) u108 108),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1895 101),Z7533,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2840,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5074,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1046 21),(R (R Z6864 u44 44) u108 108),(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z2342,(R u57 Z3124 57)⟩,⟨⟨(R u72 Z380 72),(R Z5399 u56 56),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1379 91),Z7029,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2541,Z3318⟩,⟨⟨Z628,Z6014,Z628,Z628⟩,⟨(R u91 Z1585 91),(R Z7257 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2689,Z3613⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z6608 u104 104),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 Z1974 37),Z7552,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2896,Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5141,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1108 24),(R Z6893 u104 104),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R Z2381 u102 102),(R u94 Z3188 94)⟩,⟨⟨Z455,(R Z5469 u56 56),Z455,Z455⟩,⟨(R u27 Z1397 27),Z7065,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u98 Z2581 98),Z3375⟩,⟨⟨Z676,Z6116,Z676,Z676⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7281,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u101 Z2738 101),Z3713⟩,⟨⟨Z910,Z6660,Z910,Z910⟩,⟨(R u121 Z2100 121),Z7783,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2940 121),Z4914⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5241,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1194,Z6927,Z1194,Z1194⟩,Z2428,Z3233⟩,⟨⟨Z495,Z5705,Z495,Z495⟩,⟨(R u21 Z1467 21),(R Z7150 u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2630,Z3469⟩,⟨⟨(R u94 Z717 94),Z6210,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1824,(R Z7373 u104 104),Z1824,Z1824⟩,Z2797,Z3795⟩,⟨⟨(R u91 Z964 91),Z6755,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2166 u108 108),(R Z7803 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2973 121),Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5037,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z6804,Z1018,Z1018⟩,⟨(R u101 Z2311 101),(R (R Z7831 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3074⟩,⟨⟨(R u72 Z287 72),Z5337,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7017 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3293⟩,⟨⟨(R u91 Z557 91),(R Z5857 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1550 94),Z7183,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R Z2673 u56 56),Z3563⟩,⟨⟨(R u16 Z778 16),Z6381,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 Z1902 101),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2847,Z3859⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5081,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6868 u44 44) u108 108),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R Z2351 u38 38),(R u121 Z3142 121)⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z5404 u56 56),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1383 91),Z7033,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2554,Z3326⟩,⟨⟨(R Z642 u5 5),Z6068,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1596 91),Z7263,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2695,Z3649⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z6616 u104 104),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1998 101),Z7558,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R Z2911 u88 88) u104 104),Z4198⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5175,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1139 94),Z6898,(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2403,(R u94 Z3197 94)⟩,⟨⟨Z471,Z5493,Z471,Z471⟩,⟨(R u91 Z1421 91),(R (R Z7088 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u98 Z2586 98),Z3382⟩,⟨⟨(R u16 Z684 16),(R (R Z6142 u44 44) u108 108),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1765,Z7288,Z1765,Z1765⟩,Z2758,Z3745⟩,⟨⟨Z922,(R Z6723 u104 104),Z922,Z922⟩,⟨(R Z2112 u97 97),Z7788,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2944 121),Z4921⟩⟩,⟨⟨⟨Z175,Z5255,Z175,Z175⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z6951 u104 104),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2432,Z3251⟩,⟨⟨Z504,Z5750,Z504,Z504⟩,⟨(R Z1499 u85 85),(R (R Z7155 u44 44) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2639,Z3475⟩,⟨⟨(R u16 Z726 16),Z6238,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1841 u34 34),(R (R Z7379 u44 44) u108 108),(R Z1841 u34 34),(R Z1841 u34 34)⟩,(R Z2804 u102 102),Z3813⟩,⟨⟨(R u91 Z973 91),Z6759,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2209,(R Z7807 u104 104),Z2209,Z2209⟩,(R u121 Z2977 121),Z4963⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23065 ok23065)
