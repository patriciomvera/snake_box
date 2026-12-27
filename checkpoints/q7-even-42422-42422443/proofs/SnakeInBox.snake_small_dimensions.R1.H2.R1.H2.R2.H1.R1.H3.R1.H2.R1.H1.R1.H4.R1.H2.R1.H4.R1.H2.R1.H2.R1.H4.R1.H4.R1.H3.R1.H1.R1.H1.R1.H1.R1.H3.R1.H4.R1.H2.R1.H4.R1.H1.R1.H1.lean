import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s28621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297915703657241051164) (lf 57349) (lf 57349)) (node (lf 3288703013) (lf 1112519963132674118) (lf 3288703013) (lf 3288703013)) (node (lf 16443482325) (lf 1062952876890751036) (lf 16443482325) (lf 16443482325)) (lf 17114816731)) (node (node (lf 113261375897744) (lf 9150620980841263448104) (lf 113261375897744) (lf 113261375897744)) (node (lf 864788446912512144) (lf 1062937482117349384) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 105784551419033653416149022) (lf 7305757426680649449520) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002337)) (node (node (lf 120407194837147) (lf 9371954913417183887446) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548349) (lf 87970326118412) (lf 1548349) (lf 1548349)) (node (lf 1108016365720846502) (lf 108858631127110) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260743)) (node (node (lf 8265006124671624773784) (lf 12013797456) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933595545776) (lf 999887088542007322) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8657952849) (lf 837761899331797032))) (node (node (node (lf 2483101701) (lf 9150422815860589019164) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 140749501890640) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167513) (lf 120957017325660) (lf 5839167513) (lf 5839167513)) (lf 141304224719085)) (node (node (lf 1237139) (lf 1117002670294368300) (lf 1237139) (lf 1237139)) (node (lf 12685058213) (lf 8191147077034557440008) (lf 12685058213) (lf 12685058213)) (node (lf 9371950412022486253726) (lf 999895880608383024) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211529)) (node (node (lf 12684861595) (lf 135798813491208) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810925) (lf 6936768482219049484300) (lf 68723570810925) (lf 68723570810925)) (node (lf 876643) (lf 9445795924111591833670) (lf 876643) (lf 876643)) (lf 3195229)) (node (node (lf 125906229436579) (lf 130852622098542) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 7305757414586021543962) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007267) (lf 864793392700719162))) (node (node (node (lf 9740061028098481635332) (lf 9372080982320913285148) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877965025420) (lf 1112519965682810988) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16846135515) (lf 8117360116132747804708) (lf 16846135515) (lf 16846135515)) (lf 115457138711701987074490430)) (node (node (lf 116560313417880) (lf 9298023803242437673012) (lf 116560313417880) (lf 116560313417880)) (node (lf 1368215) (lf 8781541966586139164680) (lf 1368215) (lf 1368215)) (node (lf 140752589668572) (lf 1153018270220877872) (lf 140752589668572) (lf 140752589668572)) (lf 3326235)) (node (node (lf 1302559) (lf 891811141905858572) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 891789697402585100) (lf 4362592303) (lf 4362592303)) (node (lf 139104127590573) (lf 999920070535397468) (lf 139104127590573) (lf 139104127590573)) (lf 3342701)) (node (node (lf 15503515811) (lf 891811144321777712) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 990876587396923418) (lf 1794255) (lf 1794255)) (lf 7852564533) (lf 1144037460319125600))) (node (node (node (lf 95118293082253) (lf 9150449844055423057960) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477615) (lf 6936669400828223897608) (lf 4362477615) (lf 4362477615)) (node (lf 12839492374438441861148) (lf 8707755005684329529380) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841345)) (node (node (lf 10268893321) (lf 9150593972437638709312) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 1062924286098735112) (lf 16711688377) (lf 16711688377)) (node (lf 64328745918501) (lf 990895279094595644) (lf 64328745918501) (lf 64328745918501)) (lf 3309873)) (node (node (lf 14966841503) (lf 1153019920293822476) (lf 14966841503) (lf 14966841503)) (node (lf 11806492703664705601592) (lf 999876090070286348) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 140203773485231) (lf 864776894858919964)) (node (node (lf 101716705222821) (lf 135802303152188) (lf 101716705222821) (lf 101716705222821)) (node (lf 1958095) (lf 1071946882005975076) (lf 1958095) (lf 1958095)) (lf 2023655) (lf 7896161310237346398232)))) (node (node (node (node (lf 155655) (lf 7822194192156302082076) (lf 155655) (lf 155655)) (node (lf 4094009381) (lf 122057803939920) (lf 4094009381) (lf 4094009381)) (node (lf 1761367) (lf 990900780410830918) (lf 1761367) (lf 1761367)) (lf 9372081034554964132026)) (node (node (lf 11879456909) (lf 6862999537914772619308) (lf 11879456909) (lf 11879456909)) (node (lf 417827) (lf 6936714436824497684488) (lf 417827) (lf 417827)) (node (lf 123710025195679) (lf 846773493948710960) (lf 123710025195679) (lf 123710025195679)) (lf 141304224555201)) (node (node (lf 981886983818403986) (lf 9150621013826612281444) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311931) (lf 1062937482385784844) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274597) (lf 8191345269503022563398) (lf 7047274597) (lf 7047274597)) (lf 3244363)) (node (node (lf 1335331) (lf 135804451291228) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 6493992588950267789338) (lf 581699) (lf 581699)) (lf 7315726417) (lf 1134999474738790440))) (node (node (node (lf 2617319431) (lf 1008916278163537948) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 135804450832476) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967253) (lf 122056528953438) (lf 8120967253) (lf 8120967253)) (lf 141304224522429)) (node (node (lf 14161240211) (lf 8265105209906579554348) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 9445525674049088651272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329693) (lf 1153018270220681264) (lf 70925010329693) (lf 70925010329693)) (lf 3326217)) (node (node (lf 121508719730843) (lf 1062947927477813256) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 8191147079233580695564) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040943843) (lf 1071977664975962192) (lf 16040943843) (lf 16040943843)) (lf 3342685)) (node (node (lf 8412526040113757855906) (lf 1112497970618089508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963883583378350214) (lf 8781496940485470027802) (lf 963883583378350214) (lf 963883583378350214)) (lf 2023651) (lf 1135009370343440442))) (node (node (node (lf 1188972293469052932) (lf 900814494748737576) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7449485359) (lf 6493884492663606050824) (lf 7449485359) (lf 7449485359)) (node (lf 14967070875) (lf 8781442902787499622436) (lf 14967070875) (lf 14967070875)) (lf 141304358887647)) (node (node (lf 10268893319) (lf 7896071256936496496698) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 1062924286098538504) (lf 4362543157) (lf 4362543157)) (node (lf 6913040483) (lf 891816085681651772) (lf 6913040483) (lf 6913040483)) (lf 3227941)) (node (node (lf 88521357615255) (lf 76973800554508) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575599) (lf 8707754992490189996044) (lf 12953575599) (lf 12953575599)) (node (lf 1135037413930598572) (lf 1071977664976060508) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 990888683031461936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 8781650062872800903194) (lf 1695823) (lf 1695823)) (lf 16712114357) (lf 6862963498122637312024))) (node (node (node (lf 94568470151309) (lf 1117002670025932840) (lf 94568470151309) (lf 94568470151309)) (node (lf 97318524526761) (lf 693629116385280008) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103322218715) (lf 90166933454884) (lf 139103322218715) (lf 139103322218715)) (lf 8658083937)) (node (node (lf 12416393353) (lf 9372062987713613070400) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 9445795890026731372552) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789605) (lf 999902478349353020) (lf 15369789605) (lf 15369789605)) (lf 3408183)) (node (node (lf 123705863954589) (lf 135800424710170) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 1062926485121990668) (lf 141300197744817) (lf 141300197744817)) (lf 1144045712696983726) (lf 837753103238774808)) (node (node (lf 828759099802173604) (lf 1153024870713393212) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 102157552558725185994768402) (lf 96767761317936) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 113643749955258445950943288) (lf 9150548914451132366872)))) (node (node (node (node (lf 548883) (lf 9371720694350722990108) (lf 548883) (lf 548883)) (node (lf 7315365933) (lf 129749620490291) (lf 7315365933) (lf 7315365933)) (node (lf 118211661586583) (lf 1071965573703647302) (lf 118211661586583) (lf 118211661586583)) (lf 70926889361469)) (node (node (lf 88520417976457) (lf 9297969755648862617644) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466515) (lf 8191093033839028895752) (lf 1466515) (lf 1466515)) (node (lf 140202699612375) (lf 891809488611885104) (lf 140202699612375) (lf 140202699612375)) (lf 1157564759124213952)) (node (node (lf 51129237069837) (lf 806229004821676040) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 7305649320498383061004) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274537) (lf 9445723866517553774662) (lf 7047274537) (lf 7047274537)) (lf 3178833)) (node (node (lf 15235080355) (lf 10738270259) (lf 15235080355) (lf 15235080355)) (node (lf 1736904) (lf 6936768489915630878746) (lf 1736904) (lf 1736904)) (lf 7315529777) (lf 963864887921655852))) (node (node (node (lf 11208302727) (lf 8486511165991677591580) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 1112519964743286878) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 129753110380648) (lf 1794139) (lf 1794139)) (lf 139104127525053)) (node (node (lf 14295670931) (lf 9372062976718496792620) (lf 14295670931) (lf 14295670931)) (node (lf 1515671) (lf 846751503716155400) (lf 1515671) (lf 1515671)) (node (lf 6510321745) (lf 8781641067768174051376) (lf 6510321745) (lf 6510321745)) (lf 3260685)) (node (node (lf 103914654638221) (lf 806229005090111500) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971885) (lf 9445525676248111906828) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389501035) (lf 1071978764487606352) (lf 8389501035) (lf 8389501035)) (lf 3318163)) (node (node (lf 1026919682631073957) (lf 135800692539428) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13490512009) (lf 8707755000186771390490) (lf 13490512009) (lf 13490512009)) (lf 2056371) (lf 1135012668878323776))) (node (node (node (lf 900803498022609030) (lf 8486276985408123666472) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131404458762415) (lf 8190984947447971807240) (lf 131404458762415) (lf 131404458762415)) (node (lf 1810525) (lf 846766896878944292) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334)) (node (node (lf 10671546503) (lf 9298167921729048674362) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 990866691792273416) (lf 4362543129) (lf 4362543129)) (node (lf 15772475619) (lf 8781541995173441486908) (lf 15772475619) (lf 15772475619)) (lf 3195179)) (node (node (lf 10805829783) (lf 76972793683980) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 76972793921548) (lf 12819325087) (lf 12819325087)) (node (lf 8523735147) (lf 1071978764487688286) (lf 8523735147) (lf 8523735147)) (lf 3219847)) (node (node (lf 26940786647049) (lf 1112518862144634928) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 792723705108496420) (lf 6375989319) (lf 6375989319)) (lf 16443547829) (lf 7895981166252251250712))) (node (node (node (lf 13892722823) (lf 9298113868637915480104) (lf 13892722823) (lf 13892722823)) (node (lf 106114751783057) (lf 738678308946083848) (lf 106114751783057) (lf 106114751783057)) (node (lf 139103053717661) (lf 990882084955062308) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590849)) (node (node (lf 50031738724379) (lf 1117010368754810966) (lf 50031738724379) (lf 50031738724379)) (node (lf 8254873627) (lf 693631313797922828) (lf 8254873627) (lf 8254873627)) (node (lf 16443547813) (lf 1062952873401057340) (lf 16443547813) (lf 16443547813)) (lf 3309885)) (node (node (lf 123708011454623) (lf 98417297850404) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 9445795892225754628108) (lf 106115557105825) (lf 106115557105825)) (lf 9372022478413690945710) (lf 864776900026302492)) (node (node (lf 828759099802157192) (lf 108859637760070) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430134419) (lf 1062946279820984368) (lf 14430134419) (lf 14430134419)) (lf 1153058410315284664) (lf 6420223628153316507676)))) (node (node (node (node (lf 1335431) (lf 7084360458003596869660) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 130849266335795) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108003719927611542) (lf 129753110380624) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224768221)) (node (node (lf 792721505079361672) (lf 9297996777246626889772) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12685090997) (lf 6936768480020026228744) (lf 12685090997) (lf 12685090997)) (node (lf 8265145767599913156766) (lf 8707755012281399296048) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3318163)) (node (node (lf 88521223397517) (lf 806234502379896840) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311925) (lf 738667311682322444) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925227) (lf 1062958370959196230) (lf 1925227) (lf 1925227)) (lf 3293521)) (node (node (lf 88255274378863047984037892) (lf 129754385875052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8191147086930162090010) (lf 1630279) (lf 1630279)) (lf 8657707057) (lf 1135001673762045996))) (node (node (node (lf 1630343) (lf 9150611967044938924060) (lf 1630343) (lf 1630343)) (node (lf 130304812884109) (lf 135805658841192) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241869851) (lf 1153051257717391468) (lf 6241869851) (lf 6241869851)) (lf 9335178535360133824700)) (node (node (lf 98966516727954) (lf 8264979113515059462196) (lf 98966516727954) (lf 98966516727954)) (node (lf 1466519) (lf 891787498379329544) (lf 1466519) (lf 1466519)) (node (lf 141302345490653) (lf 8781650074967428808752) (lf 141302345490653) (lf 141302345490653)) (lf 3162395)) (node (node (lf 14832345229) (lf 1112479277309526028) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401632412) (lf 846753702739410956) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429788191944845590572) (lf 140746079141968) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424615)) (node (node (lf 11745435815) (lf 1071955128611618852) (lf 11745435815) (lf 11745435815)) (node (lf 745539) (lf 84669375315994) (lf 745539) (lf 745539)) (lf 9224480056518695862450) (lf 1117010364996714582))) (node (node (node (lf 147336437276676) (lf 7084387486198430908456) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176731410598) (lf 9445363544462503018504) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725987057693) (lf 891802891542118436) (lf 68725987057693) (lf 68725987057693)) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 8486466149786613104704) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 999873891047030792) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 103361072988220) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 10671579287) (lf 1062947927746248716) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 990868890815528972) (lf 17114325151) (lf 17114325151)) (node (lf 7449731119) (lf 1153051255569743976) (lf 7449731119) (lf 7449731119)) (lf 85771571191836)) (node (node (lf 57727649128457) (lf 1112497972228702268) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714439) (lf 990882088713158692) (lf 16040714439) (lf 16040714439)) (lf 974951) (lf 7896071238244798824472))) (node (node (node (lf 13892968607) (lf 9298167911833444024360) (lf 13892968607) (lf 13892968607)) (node (lf 7084346957107568115856) (lf 87970057682952) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1135028616763703452) (lf 8781650068370359042084) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658034753)) (node (node (lf 10404369013426501156891) (lf 9150548947436481200212) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004373065261234) (lf 738678309214519308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 108203214782563847118798886) (lf 9445795918614033694780) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440961)) (node (node (lf 123705863905425) (lf 103366106808380) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695665) (lf 846764701211131930) (lf 141300197695665) (lf 141300197695665)) (lf 7449976881) (lf 1026906486611935260)) (node (node (lf 1342130966160048162) (lf 108863664488518) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7852499029) (lf 103364831084604) (lf 7852499029) (lf 7852499029)) (lf 16980599019) (lf 8264898035527627112476))))) (node (node (node (node (node (lf 155653) (lf 6641602571436743295004) (lf 155653) (lf 155653)) (node (lf 4094042157) (lf 1153057307581481030) (lf 4094042157) (lf 4094042157)) (node (lf 1810645) (lf 1071960076145508412) (lf 1810645) (lf 1810645)) (lf 17114816699)) (node (node (lf 113261375897734) (lf 9298275998224501112872) (lf 113261375897734) (lf 113261375897734)) (node (lf 864788446778294416) (lf 1071944681372106760) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 105785658228184424664121374) (lf 846773492338098224) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358969569)) (node (node (lf 837756402579759250) (lf 9298276029010826690656) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026805) (lf 990879888347725836) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108012517094375590) (lf 1062958370958999622) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342663)) (node (node (lf 8265006124671624773776) (lf 10738393168) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595545760) (lf 87971265839130) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8657952817) (lf 864783497096069160))) (node (node (node (lf 2483134469) (lf 9297996768450533867548) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 140746079264848) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967255) (lf 1062970469076795484) (lf 8120967255) (lf 8120967255)) (lf 141304224719069)) (node (node (lf 1269907) (lf 7896161321232462676012) (lf 1269907) (lf 1269907)) (node (lf 16443220149) (lf 792708308187611144) (lf 16443220149) (lf 16443220149)) (node (lf 1843297) (lf 96764003221552) (lf 1843297) (lf 1843297)) (lf 3227913)) (node (node (lf 14832345243) (lf 1112510063367127048) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899919622172) (lf 7305703363693911605260) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040960235) (lf 999920069864292432) (lf 16040960235) (lf 16040960235)) (lf 3244381)) (node (node (lf 125905692598437) (lf 135805659250798) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 846761397710192666) (lf 127008023060679) (lf 127008023060679)) (lf 2007251) (lf 963872584503050298))) (node (node (node (lf 1188963496369373188) (lf 6346436652957855711262) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877763625100) (lf 1153051258992459884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832853147) (lf 8191147092427720228900) (lf 14832853147) (lf 14832853147)) (lf 141304358985967)) (node (node (lf 2080579607) (lf 1008916279774150708) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 990866690986868744) (lf 2023591) (lf 2023591)) (node (lf 123709958095008) (lf 8781713125362212110384) (lf 123709958095008) (lf 123709958095008)) (lf 3490079)) (node (node (lf 52228882915351) (lf 1112497969007476748) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592287) (lf 8117459182130410602508) (lf 4362592287) (lf 4362592287)) (node (lf 138554371817700) (lf 8781650099156684619868) (lf 138554371817700) (lf 138554371817700)) (lf 3285391)) (node (node (lf 11745419399) (lf 1112497971423395888) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 8707854079378573721626) (lf 1925327) (lf 1925327)) (lf 16980582645) (lf 1144050654458658936))) (node (node (node (lf 94568470151309) (lf 9298023796645367906344) (lf 94568470151309) (lf 94568470151309)) (node (lf 3288703017) (lf 693629114774667272) (lf 3288703017) (lf 3288703017)) (node (lf 12839492372788973043740) (lf 8781541981979301953572) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658083961)) (node (node (lf 88520954929289) (lf 9298167925027583557696) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416524441) (lf 1071931485487693832) (lf 12416524441) (lf 12416524441)) (node (lf 13134604257418583777378) (lf 8707854098070271393852) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3375413)) (node (node (lf 8191210140627843104918) (lf 87971265404954) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11806492703664705568816) (lf 8707863078881247084556) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 140203773452463) (lf 1008892084880957468)) (node (node (lf 97318121808009) (lf 1062952878165819452) (lf 97318121808009) (lf 97318121808009)) (node (lf 6510223439) (lf 1153011675298791460) (lf 6510223439) (lf 6510223439)) (lf 2023639) (lf 8265096191712208519192)))) (node (node (node (node (lf 286727) (lf 8264916049926136627228) (lf 286727) (lf 286727)) (node (lf 3020201997) (lf 135804584968272) (lf 3020201997) (lf 3020201997)) (node (lf 6376054855) (lf 999907979665588294) (lf 6376054855) (lf 6376054855)) (lf 2072701)) (node (node (lf 10805715081) (lf 7084360466799689891884) (lf 10805715081) (lf 10805715081)) (node (lf 1482931) (lf 7305649318299359805448) (lf 1482931) (lf 1482931)) (node (lf 123710025162911) (lf 8707709976285125509168) (lf 123710025162911) (lf 123710025162911)) (lf 1157564759124410592)) (node (node (lf 981886983952621714) (lf 9372081032898448162936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504365) (lf 1071944681640542220) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500755045) (lf 990900776652734534) (lf 66527500755045) (lf 66527500755045)) (lf 3260747)) (node (node (lf 303139) (lf 122056528871475) (lf 303139) (lf 303139)) (node (lf 680003) (lf 738675006653104154) (lf 680003) (lf 680003)) (lf 7315726385) (lf 810742500590780460))) (node (node (node (lf 4764803079) (lf 9298113862040845713436) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 1112518865097424988) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510256153) (lf 1062971568588423262) (lf 6510256153) (lf 6510256153)) (lf 139104664527069)) (node (node (lf 12147957907) (lf 9150548925446248644652) (lf 12147957907) (lf 12147957907)) (node (lf 1515699) (lf 846751502105542664) (lf 1515699) (lf 1515699)) (node (lf 6510338129) (lf 8191345257408394657840) (lf 6510338129) (lf 6510338129)) (lf 3178765)) (node (node (lf 10805813389) (lf 1112518859460280328) (lf 10805813389) (lf 10805813389)) (node (lf 106115557138605) (lf 792710507210866700) (lf 106115557138605) (lf 106115557138605)) (node (lf 16846282987) (lf 1153042459476590672) (lf 16846282987) (lf 16846282987)) (lf 3162463)) (node (node (lf 1026915284316102818) (lf 90165322604580) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1035941177416278150) (lf 9445579727140221845530) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2023603) (lf 963875883037933632))) (node (node (node (lf 110511187435657) (lf 7822194198753371848744) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567662002214) (lf 7305541231908302716936) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698569883) (lf 9445525689442251440164) (lf 14698569883) (lf 14698569883)) (lf 141304358887615)) (node (node (lf 14429659287) (lf 8265006138411358617658) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 1071931485487497224) (lf 3825639465) (lf 3825639465)) (node (lf 15504023779) (lf 8117459208518689669180) (lf 15504023779) (lf 15504023779)) (lf 3309861)) (node (node (lf 10805829787) (lf 135799081926668) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 8781541968785162420236) (lf 12953575583) (lf 12953575583)) (node (lf 138554371768492) (lf 1153042459476688988) (lf 138554371768492) (lf 138554371768492)) (lf 3424633)) (node (node (lf 1384489) (lf 98418102698032) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 1062934181703385114) (lf 5436465223) (lf 5436465223)) (lf 16980549861) (lf 7084324427007554584600))) (node (node (node (lf 11544002701) (lf 7896161319033439420456) (lf 11544002701) (lf 11544002701)) (node (lf 97318524526737) (lf 8707556831907562078216) (lf 97318524526737) (lf 97318524526737)) (node (lf 139103053766869) (lf 1062939679261327396) (lf 139103053766869) (lf 139103053766869)) (lf 8658083905)) (node (node (lf 101715631349897) (lf 9372081002112122585152) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 9445804897225986129928) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 8707863105269526151228) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 88521357598865) (lf 98416626106394) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197744801) (lf 1071933684510949388) (lf 141300197744801) (lf 141300197744801)) (lf 1076488969238724782) (lf 756690508969213980)) (node (node (lf 792726454291169416) (lf 1153057306910392380) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 990888685782925360) (lf 14430150867) (lf 14430150867)) (lf 141303956283577) (lf 9150593950447406153752)))) (node (node (node (node (lf 548899) (lf 7084333436405832597532) (lf 548899) (lf 548899)) (node (lf 7315234829) (lf 129754385449040) (lf 7315234829) (lf 7315234829)) (node (lf 122609976533143) (lf 120957017227344) (lf 122609976533143) (lf 122609976533143)) (lf 68727329366109)) (node (node (lf 97316510998665) (lf 7084387488397454164012) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 738665112659066888) (lf 1482805) (lf 1482805)) (node (lf 122610245099679) (lf 8117459201921619902512) (lf 122610245099679) (lf 122610245099679)) (lf 1157564758855778496)) (node (node (lf 51131384569883) (lf 1112473779482869768) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 738667310071709708) (lf 68723570860077) (lf 68723570860077)) (node (lf 8121032805) (lf 999907975907491910) (lf 8121032805) (lf 8121032805)) (lf 3211601)) (node (node (lf 1017911383462019235) (lf 12013797480) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1867976) (lf 7305703371390492999706) (lf 1867976) (lf 1867976)) (lf 8657903697) (lf 1008900884195442732))) (node (node (node (lf 13355786375) (lf 9150593952646429409308) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 129754385449064) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376104027) (lf 130852622024808) (lf 6376104027) (lf 6376104027)) (lf 9445872513900345131196)) (node (node (lf 12147990681) (lf 1008916279371497518) (lf 12147990681) (lf 12147990681)) (node (lf 2023609) (lf 8707709954294892953608) (lf 2023609) (lf 2023609)) (node (lf 8657838173) (lf 9445723854422925869104) (lf 8657838173) (lf 8657838173)) (lf 3293453)) (node (node (lf 121506840682637) (lf 98417029251084) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905906333) (lf 7305757406889440149516) (lf 139100905906333) (lf 139100905906333)) (node (lf 68726792478821) (lf 1153043558988234832) (lf 68726792478821) (lf 68726792478821)) (lf 3514795)) (node (node (lf 3154452519) (lf 98417297391652) (lf 3154452519) (lf 3154452519)) (node (lf 13490503816) (lf 8781541976481743814682) (lf 13490503816) (lf 13490503816)) (lf 1859795) (lf 1144019868133081152))) (node (node (node (lf 900812294115631238) (lf 9150359772062875484200) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16040468655) (lf 630578721601978376) (lf 16040468655) (lf 16040468655)) (node (lf 53332555816989) (lf 8707709969688055742500) (lf 53332555816989) (lf 53332555816989)) (lf 9445881521099734106302)) (node (node (lf 14429708439) (lf 9372080998813587701818) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 8707854069482969071624) (lf 8120705081) (lf 8120705081)) (node (lf 15504007331) (lf 9445624781828193304636) (lf 15504007331) (lf 15504007331)) (lf 3244331)) (node (node (lf 12819112095) (lf 98415686778892) (lf 12819112095) (lf 12819112095)) (node (lf 17114325179) (lf 1062926485121794060) (lf 17114325179) (lf 17114325179)) (node (lf 8523735143) (lf 1153043558988316766) (lf 8523735143) (lf 8523735143)) (lf 3416479)) (node (node (lf 57727649128485) (lf 1112519961656279088) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 846766900637040676) (lf 7449731143) (lf 7449731143)) (lf 16443416757) (lf 8264916047727113371672))) (node (node (node (lf 11745353873) (lf 8265105207707556298792) (lf 11745353873) (lf 11745353873)) (node (lf 106114751766697) (lf 792721504474628104) (lf 106114751766697) (lf 106114751766697)) (node (lf 1135030266232520916) (lf 8781641061171104284708) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658067553)) (node (node (lf 50031738707987) (lf 1117015866312949856) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 693631315408535564) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008066820260004) (lf 1071960072790016060) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3350935)) (node (node (lf 106113677893777) (lf 135800693194788) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197728433) (lf 9445804899425009385484) (lf 141300197728433) (lf 141300197728433)) (lf 7449976937) (lf 954848892573876252)) (node (node (lf 7181131821) (lf 135802974240838) (lf 7181131821) (lf 7181131821)) (node (lf 14698569875) (lf 1071953479075741744) (lf 14698569875) (lf 14698569875)) (lf 136905708437688) (lf 6862945485923151052828)))) (node (node (node (node (lf 1335443) (lf 9297969746852769595420) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 130853897093200) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108007568553853078) (lf 130852622024784) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139105067180253)) (node (node (lf 1204243) (lf 7896071249239915102252) (lf 1204243) (lf 1204243)) (node (lf 12416622757) (lf 7305703361494888349704) (lf 12416622757) (lf 12416622757)) (node (lf 9371954918371161194654) (lf 8781541988576371720240) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326211)) (node (node (lf 103914654638235) (lf 806241099449761800) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221912093) (lf 8707601870102859120652) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449976939) (lf 1071965570348154950) (lf 7449976939) (lf 7449976939)) (lf 3342673)) (node (node (lf 88255274414894044026257412) (lf 135805525033068) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504854511682) (lf 792718203792261146) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 111830139851395718072385586) (lf 837768496401563700))) (node (node (node (lf 13355901063) (lf 9150620974244193681436) (lf 13355901063) (lf 13355901063)) (node (lf 846773498580074636) (lf 140749501890664) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376087579) (lf 6936768495413189017636) (lf 6376087579) (lf 6376087579)) (lf 9445872510601273245884)) (node (node (lf 116558702772370) (lf 9297996781644673400884) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564839) (lf 8117459179931387346952) (lf 1564839) (lf 1564839)) (node (lf 123710025212065) (lf 9445732861622180626480) (lf 123710025212065) (lf 123710025212065)) (lf 3195163)) (node (node (lf 14832607389) (lf 806241099718197260) (lf 14832607389) (lf 14832607389)) (node (lf 9298010295745849426076) (lf 8707709956493916209164) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 139104127639781) (lf 1071986461069115472) (lf 139104127639781) (lf 139104127639781)) (lf 3178861)) (node (node (lf 11342766215) (lf 1112519960850972708) (lf 11342766215) (lf 11342766215)) (node (lf 876611) (lf 1062934181703188506) (lf 876611) (lf 876611)) (lf 2007157) (lf 1144031962760986710))) (node (node (node (lf 147337511018500) (lf 7822284270745919422504) (lf 147337511018500) (lf 147337511018500)) (node (lf 1450033) (lf 720660611901636616) (lf 1450033) (lf 1450033)) (node (lf 68725718556701) (lf 8117459195324550135844) (lf 68725718556701) (lf 68725718556701)) (lf 2105473)) (node (node (lf 1677910025) (lf 9150548936441364922432) (lf 1677910025) (lf 1677910025)) (node (lf 16711622837) (lf 8707863076682223829000) (lf 16711622837) (lf 16711622837)) (node (lf 57731139264549) (lf 1062952873400860732) (lf 57731139264549) (lf 57731139264549)) (lf 3359023)) (node (node (lf 12819095707) (lf 1112518859728715788) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 8707854071681992327180) (lf 1581121) (lf 1581121)) (lf 69826438324327) (lf 94567664214060)) (node (node (lf 97318121824421) (lf 103359462211635) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695943) (lf 999889287967916068) (lf 1695943) (lf 1695943)) (lf 974935) (lf 963880281621315608))) (node (node (node (lf 95668115996806) (lf 9371954888128416448552) (lf 95668115996806) (lf 95668115996806)) (node (lf 864788446912544936) (lf 990879888079290376) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1135030266232471708) (lf 1062939679261524004) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926620958785)) (node (node (lf 10404369013426366930962) (lf 9150593983432754987092) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9224227824150620029082) (lf 792721504743063564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143526599) (lf 9445804925813288452156) (lf 131407143526599) (lf 131407143526599)) (lf 3162439)) (node (node (lf 123708011454609) (lf 135802303807548) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 891800697484918810) (lf 141300197695649) (lf 141300197695649)) (lf 8657952873) (lf 1134992877669023772)) (node (node (lf 1342130966965370924) (lf 135802974437446) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14832804051) (lf 990895282852692028) (lf 14832804051) (lf 14832804051)) (lf 16980599003) (lf 8412471988117571960860))))) (node (node (node (node (node (lf 286725) (lf 6862963500321660567580) (lf 286725) (lf 286725)) (node (lf 3288702989) (lf 120958292295760) (lf 3288702989) (lf 3288702989)) (node (lf 16443482325) (lf 1153024869438324796) (lf 16443482325) (lf 16443482325)) (lf 16846250171)) (node (node (lf 9731940489) (lf 9372080988917983051816) (lf 9731940489) (lf 9731940489)) (node (lf 434227) (lf 1153009474664923144) (lf 434227) (lf 434227)) (node (lf 123710025195735) (lf 8117414165925346115632) (lf 123710025195735) (lf 123710025195735)) (lf 141304224751841)) (node (node (lf 981871590655615122) (lf 9372063005305799114848) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026797) (lf 999887087602483212) (lf 35738222026797) (lf 35738222026797)) (node (lf 1108016365720617126) (lf 1071965570347958342) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162443)) (node (node (lf 8265006124671624741008) (lf 16577200208) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595480224) (lf 1062937483325308954) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7449747505) (lf 109962438246440))) (node (node (node (lf 1105927) (lf 8265006121918684200988) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 140754065293392) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272537) (lf 1071977668331552860) (lf 6510272537) (lf 6510272537)) (lf 141304224653533)) (node (node (lf 1728659) (lf 8265096202707324796972) (lf 1728659) (lf 1728659)) (node (lf 9002857885867424759972) (lf 8707655911099364409352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338141) (lf 1062946276331094064) (lf 6510338141) (lf 6510338141)) (lf 3260681)) (node (node (lf 103914386186381) (lf 98415418343432) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 792710505600253964) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15906726115) (lf 120953259130960) (lf 15906726115) (lf 15906726115)) (lf 3277149)) (node (node (lf 125906229469349) (lf 806241101328810020) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 846761399320805402) (lf 127008023044231) (lf 127008023044231)) (lf 2007219) (lf 1008908580776837178))) (node (node (node (lf 1188972292462395396) (lf 6862963506918730334248) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8707709976289488437388) (lf 1153057310265835630) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967070931) (lf 792723701350400036) (lf 14967070931) (lf 14967070931)) (lf 141304358985951)) (node (node (lf 5838675991) (lf 9150593965840568942644) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 999873890375827464) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140752589668512) (lf 9445795912016963928112) (lf 140752589668512) (lf 140752589668512)) (lf 3178789)) (node (node (lf 52231030431771) (lf 76971183071244) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 8191246158425383026700) (lf 4228341807) (lf 4228341807)) (node (lf 130307833233580) (lf 9445732885811436437596) (lf 130307833233580) (lf 130307833233580)) (lf 3482023)) (node (node (lf 15503581351) (lf 98418102501424) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 8781641055673546145818) (lf 1925339) (lf 1925339)) (lf 16712114405) (lf 6346382606463792283672))) (node (node (node (lf 10470162573) (lf 1008916278968844328) (lf 10470162573) (lf 10470162573)) (node (lf 4362477609) (lf 8117261021547782684680) (lf 4362477609) (lf 4362477609)) (node (lf 12839492374438441811996) (lf 990882084149657636) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023808609)) (node (node (lf 10805780617) (lf 9371954901322555981888) (lf 10805780617) (lf 10805780617)) (node (lf 16711622825) (lf 1152996279988322312) (lf 16711622825) (lf 16711622825)) (node (lf 15906676963) (lf 8781641074365243818044) (lf 15906676963) (lf 15906676963)) (lf 3391797)) (node (node (lf 88521357631641) (lf 98417029365786) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691421857) (lf 8781650055176219508748) (lf 106115691421857) (lf 106115691421857)) (lf 140203773255855) (lf 783720897659125804)) (node (node (lf 101716168319113) (lf 1112518862949941308) (lf 101716168319113) (lf 101716168319113)) (node (lf 184724396580942) (lf 846773497706807344) (lf 184724396580942) (lf 184724396580942)) (lf 2039929) (lf 9150539907251877609496)))) (node (node (node (node (lf 548871) (lf 9150359765465805717532) (lf 548871) (lf 548871)) (node (lf 7315234853) (lf 12013338704) (lf 7315234853) (lf 7315234853)) (node (lf 5839052823) (lf 108862389420102) (lf 5839052823) (lf 5839052823)) (lf 70926889492573)) (node (node (lf 11879456905) (lf 7896017206044386557996) (lf 11879456905) (lf 11879456905)) (node (lf 1532083) (lf 738665111048454152) (lf 1532083) (lf 1532083)) (node (lf 140202833862863) (lf 8781496952580097933360) (lf 140202833862863) (lf 140202833862863)) (lf 1157564759124410560)) (node (node (lf 1286173) (lf 806221308240166920) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 6493992581253686394892) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731273498665) (lf 8707854103567829532742) (lf 57731273498665) (lf 57731273498665)) (lf 3293515)) (node (node (lf 11208532131) (lf 122057804480606) (lf 11208532131) (lf 11208532131)) (node (lf 15369674953) (lf 738675008263716890) (lf 15369674953) (lf 15369674953)) (lf 8657936465) (lf 837764098355052588))) (node (node (node (lf 1122439) (lf 8265105201110486532124) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 1112519964609069148) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120868889) (lf 1071978767843180638) (lf 8120868889) (lf 8120868889)) (lf 139104664527037)) (node (node (lf 12147990675) (lf 9150593961442522431532) (lf 12147990675) (lf 12147990675)) (node (lf 1564857) (lf 8117414143935113560072) (lf 1564857) (lf 1564857)) (node (lf 8657838175) (lf 990888682024828976) (lf 8657838175) (lf 8657838175)) (lf 3195149)) (node (node (lf 12684894365) (lf 1071955126732570632) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472861) (lf 8707655913298387664908) (lf 139101174472861) (lf 139101174472861)) (node (lf 1126030764565946594) (lf 122052770775120) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3211615)) (node (node (lf 1026919682362613922) (lf 98417297195044) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1035945575462789254) (lf 891797393983979546) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2056419) (lf 1008911879311720512))) (node (node (node (lf 110512261177481) (lf 8264916056523206393896) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702695) (lf 630578719991365640) (lf 11879702695) (lf 11879702695)) (node (lf 16846119067) (lf 7305757420083579682852) (lf 16846119067) (lf 16846119067)) (lf 141304358756543)) (node (node (lf 10671546515) (lf 9298023806540972556346) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 1152996279988125704) (lf 3825639449) (lf 3825639449)) (node (lf 15772459235) (lf 8191246184813662093372) (lf 15772459235) (lf 15772459235)) (lf 3326245)) (node (node (lf 105014166282395) (lf 990890333708189708) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114341567) (lf 990868890010124300) (lf 17114341567) (lf 17114341567)) (node (lf 1957999) (lf 8781713149551467921500) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 22542605918217) (lf 135801498042416) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 1071941381092343834) (lf 6376005711) (lf 6376005711)) (lf 16980549845) (lf 900814493674995736))) (node (node (node (lf 10671497351) (lf 8265096200508301541416) (lf 10671497351) (lf 10671497351)) (node (lf 106114751783081) (lf 8781343808202534502408) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510733455517) (lf 1071946878650286116) (lf 121510733455517) (lf 121510733455517)) (lf 70927023611969)) (node (node (lf 828750302635278472) (lf 1008923977697722454) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124059) (lf 720660612170072076) (lf 4094124059) (lf 4094124059)) (node (lf 134706081079461) (lf 8781650081564498575420) (lf 134706081079461) (lf 134706081079461)) (lf 3473719)) (node (node (lf 106113677910161) (lf 135800021450778) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557171377) (lf 1152998479011577868) (lf 106115557171377) (lf 106115557171377)) (lf 1144045712696787118) (lf 774704907478728732)) (node (node (lf 828755251310133384) (lf 108857020432435) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698586323) (lf 999895885037682736) (lf 14698586323) (lf 14698586323)) (lf 140754200477940) (lf 6346391615862070296604)))) (node (node (node (node (lf 9518817198302440767492) (lf 8264925057125391384604) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 33538393350181) (lf 129750358917200) (lf 33538393350181) (lf 33538393350181)) (node (lf 1108007568553951430) (lf 122056528871504) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 68726792364093)) (node (node (lf 97317584773261) (lf 7896044227642150830124) (lf 97317584773261) (lf 97317584773261)) (node (lf 11363716799950966136882) (lf 8707601867903835865096) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202699612319) (lf 8191246178216592326704) (lf 140202699612319) (lf 140202699612319)) (lf 1157563659344150720)) (node (node (lf 51131384569869) (lf 98417029218312) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 8117306059743079727116) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047258153) (lf 8707863110767084290118) (lf 7047258153) (lf 7047258153)) (lf 3244369)) (node (node (lf 1351717) (lf 10738393192) (lf 1351717) (lf 1351717)) (node (lf 15302557896) (lf 792718202181648410) (lf 15302557896) (lf 15302557896)) (lf 8657903665) (lf 1035922481959714860))) (node (node (node (lf 1237127) (lf 9298167905236374257692) (lf 1237127) (lf 1237127)) (node (lf 130304812884133) (lf 135805524607080) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241869907) (lf 140748226822248) (lf 6241869907) (lf 6241869907)) (lf 9445872513900345000124)) (node (node (lf 14295670937) (lf 8412724199592309817390) (lf 14295670937) (lf 14295670937)) (node (lf 1564851) (lf 8781496930589865377800) (lf 1564851) (lf 1564851)) (node (lf 70925010313297) (lf 999895881279586352) (lf 70925010313297) (lf 70925010313297)) (lf 3326221)) (node (node (lf 121508719763613) (lf 135800424595468) (lf 121508719763613) (lf 121508719763613)) (node (lf 7084401006900703232156) (lf 846753701128798220) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68726792478765) (lf 129749620686928) (lf 68726792478765) (lf 68726792478765)) (lf 3457381)) (node (node (lf 6912548903) (lf 135800692736036) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 990876586591518746) (lf 745551) (lf 745551)) (lf 1859763) (lf 1008923973939626070))) (node (node (node (lf 900812294652502150) (lf 8264925063722461151272) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040452263) (lf 8707493781512778776584) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057749) (lf 8781496945983028166692) (lf 68725987057749) (lf 68725987057749)) (lf 9445881521099733975230)) (node (node (lf 14429642887) (lf 1008916280579457088) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 8781641045777941495816) (lf 12953526453) (lf 12953526453)) (node (lf 15772442787) (lf 990895278289190972) (lf 15772442787) (lf 15772442787)) (lf 3260715)) (node (node (lf 14966595743) (lf 76973800751116) (lf 14966595743) (lf 14966595743)) (node (lf 12819226783) (lf 1071933684510752780) (lf 12819226783) (lf 12819226783)) (node (lf 7449927727) (lf 8781713150650979549278) (lf 7449927727) (lf 7449927727)) (lf 3383707)) (node (node (lf 31338833158153) (lf 1153019922709741616) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449862223) (lf 891802896910827556) (lf 7449862223) (lf 7449862223)) (lf 991351) (lf 9150359763266782461976))) (node (node (node (lf 13892837521) (lf 9150548923247225389096) (lf 13892837521) (lf 13892837521)) (node (lf 97318390276241) (lf 846764700003172360) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008927827197329564) (lf 999889284209819684) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658067521)) (node (node (lf 10404224882845128286226) (lf 1117018065336205412) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001394393243) (lf 8707556834106585333772) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892455) (lf 1153024867290644540) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 123705863938193) (lf 98418103156784) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197728417) (lf 738678310154043418) (lf 141300197728417) (lf 141300197728417)) (lf 8657952877) (lf 963856091828633628)) (node (node (lf 7181131823) (lf 1112510067527876678) (lf 7181131823) (lf 7181131823)) (node (lf 981902380739747986) (lf 1153018272368558128) (lf 981902380739747986) (lf 981902380739747986)) (lf 140754200477880) (lf 7084306414808068325404)))) (node (node (node (node (lf 10872832134) (lf 7084387479601361141788) (lf 10872832134) (lf 10872832134)) (node (lf 59927477755949) (lf 130849870561360) (lf 59927477755949) (lf 59927477755949)) (node (lf 6510272597) (lf 140748226822224) (lf 6510272597) (lf 6510272597)) (lf 139105067180221)) (node (node (lf 1812127763) (lf 9298023798844391161900) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 792708306576998408) (lf 134702591025317) (lf 134702591025317)) (node (lf 9371954918371161129118) (lf 9445624775231123537968) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3383707)) (node (node (lf 121506840682651) (lf 891811141637423112) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311917) (lf 8781388846397831544844) (lf 68723839311917) (lf 68723839311917)) (node (lf 893035) (lf 1153030364848783430) (lf 893035) (lf 893035)) (lf 3162451)) (node (node (lf 95119098552483) (lf 130852622024755) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027664488512300269574) (lf 8707655920994969059354) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2023669) (lf 864790094165835828))) (node (node (node (lf 13356032135) (lf 9298275991627431346204) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025444) (lf 140754065293416) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14967087323) (lf 7305703376888051138596) (lf 14967087323) (lf 14967087323)) (lf 2089087)) (node (node (lf 116560313385106) (lf 7896071253637961613364) (lf 116560313385106) (lf 116560313385106)) (node (lf 1564823) (lf 891787499989942280) (lf 1564823) (lf 1564823)) (node (lf 141302345490593) (lf 1062946276331290672) (lf 141302345490593) (lf 141302345490593)) (lf 3277083)) (node (node (lf 121508719730829) (lf 1112485874379390988) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808193998979228) (lf 8781496932788888633356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307900350637) (lf 1153051255569743952) (lf 130307900350637) (lf 130307900350637)) (lf 3195245)) (node (node (lf 15503532199) (lf 846775148047990832) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 1071941381092147226) (lf 876635) (lf 876635)) (lf 8121131109) (lf 1117015862554853472))) (node (node (node (lf 147337511141389) (lf 7896071247040891846696) (lf 147337511141389) (lf 147337511141389)) (node (lf 35737416622121) (lf 6051225685288554807304) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441861204) (lf 8191246171619522560036) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841401)) (node (node (lf 3825410057) (lf 9298122889031309770816) (lf 3825410057) (lf 3825410057)) (node (lf 12953526441) (lf 8781650052977196253192) (lf 12953526441) (lf 12953526441)) (node (lf 59930430971941) (lf 1071960072789819452) (lf 59930430971941) (lf 59930430971941)) (lf 3440943)) (node (node (lf 14966579355) (lf 1071955127001006092) (lf 14966579355) (lf 14966579355)) (node (lf 70922862567473) (lf 8781641047976964751372) (lf 70922862567473) (lf 70922862567473)) (lf 69826438291503) (lf 13422952515)) (node (node (lf 92919941079177) (lf 103366106153020) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845519) (lf 90170691747876) (lf 16040845519) (lf 16040845519)) (lf 2040055) (lf 1008916277895102488))) (node (node (node (lf 113260302041222) (lf 8486529186987256873000) (lf 113260302041222) (lf 113260302041222)) (node (lf 797232803100295312) (lf 999887087334047752) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1826911) (lf 1071946878650482724) (lf 1826911) (lf 1826911)) (lf 8657838145)) (node (node (lf 10404369013426501148690) (lf 8486511197877514797142) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126003273486450842) (lf 846764700271607820) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 131407143297191) (lf 990900775847329862) (lf 131407143297191) (lf 131407143297191)) (lf 3211591)) (node (node (lf 7084274890716363292816) (lf 108863664947270) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197630113) (lf 87971265642522) (lf 141300197630113) (lf 141300197630113)) (lf 7449944145) (lf 774711504548495400)) (node (node (lf 1342130966965354530) (lf 1062958375723958342) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14832804051) (lf 999902482107449404) (lf 14832804051) (lf 14832804051)) (lf 16980598971) (lf 8486258964412544385052))))) (node (node (node (node (node (lf 548869) (lf 7084324429206577840156) (lf 548869) (lf 548869)) (node (lf 7315267629) (lf 135804450734160) (lf 7315267629) (lf 7315267629)) (node (lf 2007253) (lf 108862389223494) (lf 2007253) (lf 2007253)) (lf 16846119099)) (node (node (lf 10805715085) (lf 6862972516317008347180) (lf 10805715085) (lf 10805715085)) (node (lf 483379) (lf 6493992579054663139336) (lf 483379) (lf 483379)) (node (lf 140202833862875) (lf 8191201142220318539824) (lf 140202833862875) (lf 140202833862875)) (lf 141304224751809)) (node (node (lf 981886983952629915) (lf 9372081019704308629600) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026781) (lf 87970326315020) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870067985174806694) (lf 1153030364848586822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195211)) (node (node (lf 8265006124671490523280) (lf 120958292852828) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602263833815416992) (lf 1071944682580066330) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8657936489) (lf 1008898685172187176))) (node (node (node (lf 1543577607) (lf 9298023790048298139676) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511141) (lf 1112511168515915868) (lf 103915728511141) (lf 103915728511141)) (node (lf 8120885273) (lf 1153042461624369244) (lf 8120885273) (lf 8120885273)) (lf 141304224653501)) (node (node (lf 10403111059) (lf 9150539918246993887276) (lf 10403111059) (lf 10403111059)) (node (lf 466983) (lf 8781442887394336833544) (lf 466983) (lf 466983)) (node (lf 53332690051153) (lf 1071953475720052784) (lf 53332690051153) (lf 53332690051153)) (lf 3293449)) (node (node (lf 121506572230797) (lf 135798813687816) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 8117360102938608271372) (lf 106115557187765) (lf 106115557187765)) (node (lf 16846266603) (lf 1062970465587003472) (lf 16846266603) (lf 16846266603)) (lf 3293533)) (node (node (lf 810742502202319010) (lf 891811143516471332) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035945575865450695) (lf 8707709964190497603610) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 2056439) (lf 1116994971833925690))) (node (node (node (lf 1188972293469052934) (lf 7084324435803647606824) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1433647) (lf 720652915320127496) (lf 1433647) (lf 1433647)) (node (lf 16846151899) (lf 8707655926492527198244) (lf 16846151899) (lf 16846151899)) (lf 141304358985919)) (node (node (lf 10671562903) (lf 9298167918430513791028) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 74773770665992) (lf 1515577) (lf 1515577)) (node (lf 140752589652128) (lf 9445804919216218685488) (lf 140752589652128) (lf 140752589652128)) (lf 3195173)) (node (node (lf 1288081174635470870) (lf 98415686582284) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228341791) (lf 891789699013197836) (lf 4228341791) (lf 4228341791)) (node (lf 138554371817644) (lf 1062970465587101788) (lf 138554371817644) (lf 138554371817644)) (lf 3391859)) (node (node (lf 15503515783) (lf 135801497845808) (lf 15503515783) (lf 15503515783)) (node (lf 15705260238) (lf 999883786651680794) (lf 15705260238) (lf 15705260238)) (lf 16712114389) (lf 6346436649659320827928))) (node (node (node (lf 11543904397) (lf 1026930677478359080) (lf 11543904397) (lf 11543904397)) (node (lf 11215908654132681343016) (lf 8191047997842755108872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709890978005) (lf 999889283538616356) (lf 123709890978005) (lf 123709890978005)) (lf 70927023808577)) (node (node (lf 12416458905) (lf 9298276011418640646208) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 8781713103371979554824) (lf 16711622809) (lf 16711622809)) (node (lf 130307497681061) (lf 9445723861019995635772) (lf 130307497681061) (lf 130307497681061)) (lf 3359031)) (node (node (lf 88521357631633) (lf 87971265962010) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691323553) (lf 9445732841830971326476) (lf 106115691323553) (lf 106115691323553)) (lf 1144045712696983758) (lf 1008900880973979692)) (node (node (lf 101716705222793) (lf 1112519962461585468) (lf 101716705222793) (lf 101716705222793)) (node (lf 6107586579) (lf 891809493980594224) (lf 6107586579) (lf 6107586579)) (lf 8658034793) (lf 8265105198911463276568)))) (node (node (node (node (lf 286739) (lf 9297933718055750565916) (lf 286739) (lf 286739)) (node (lf 4094009357) (lf 16576741456) (lf 4094009357) (lf 4094009357)) (node (lf 122609976631495) (lf 1062958374448889926) (lf 122609976631495) (lf 122609976631495)) (lf 70926889492541)) (node (node (lf 11879587985) (lf 8264952087519248678956) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 8117306057544056471560) (lf 1466531) (lf 1466531)) (node (lf 140202833862815) (lf 9445579739234849751088) (lf 140202833862815) (lf 140202833862815)) (lf 9482770506747171569856)) (node (node (lf 33537051025421) (lf 1112466082901360648) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 6936714439023520940044) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121032807) (lf 8781641079862801956934) (lf 8121032807) (lf 8121032807)) (lf 3342667)) (node (node (lf 15235063971) (lf 122056529076318) (lf 15235063971) (lf 15235063971)) (node (lf 15302557896) (lf 8781388854094412939290) (lf 15302557896) (lf 15302557896)) (lf 8657936433) (lf 864785696119324716))) (node (node (node (lf 10134560903) (lf 8412724189696705167388) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 135804585050206) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120967193) (lf 1153043561135997022) (lf 8120967193) (lf 8120967193)) (lf 139104664395965)) (node (node (lf 14295474323) (lf 9371954890327439704108) (lf 14295474323) (lf 14295474323)) (node (lf 1515687) (lf 8191201120230085984264) (lf 1515687) (lf 1515687)) (node (lf 70925010329681) (lf 8707854091473201627184) (lf 70925010329681) (lf 70925010329681)) (lf 3244301)) (node (node (lf 14832378013) (lf 1112519958971924488) (lf 14832378013) (lf 14832378013)) (node (lf 103915996946589) (lf 8781442889593360089100) (lf 103915996946589) (lf 103915996946589)) (node (lf 1941613) (lf 1062971565098647632) (lf 1941613) (lf 1941613)) (lf 3277151)) (node (node (lf 1026919682631049378) (lf 90167940087844) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575865442438) (lf 891797395594592282) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2056403) (lf 1116998270368809024))) (node (node (node (lf 756688309946753158) (lf 8412490009113151242280) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12819243183) (lf 8117197971152999383048) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029675162) (lf 846766895268331556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140204578824415)) (node (node (lf 14429642899) (lf 1008916280176803898) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 8191345235418162102280) (lf 4362543145) (lf 4362543145)) (node (lf 15369789603) (lf 8707755018878469062716) (lf 15369789603) (lf 15369789603)) (lf 3162411)) (node (node (lf 122606352326811) (lf 999897532962947084) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325103) (lf 999876089399083020) (lf 12819325103) (lf 12819325103)) (node (lf 7449960551) (lf 1062971565098729566) (lf 7449960551) (lf 7449960551)) (lf 3187075)) (node (node (lf 57727112241161) (lf 1062947930162167856) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 8781713113267584204826) (lf 7449747535) (lf 7449747535)) (lf 16443547861) (lf 7822194189957278826520))) (node (node (node (lf 11745239175) (lf 9150539916047970631720) (lf 11745239175) (lf 11745239175)) (node (lf 97318524493969) (lf 9445426594857286320136) (lf 97318524493969) (lf 97318524493969)) (node (lf 123709890928797) (lf 1153011673150914596) (lf 123709890928797) (lf 123709890928797)) (lf 8658067577)) (node (node (lf 32437539397651) (lf 1035945575461994582) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341787) (lf 6493947545257412608012) (lf 4228341787) (lf 4228341787)) (node (lf 15906676901) (lf 9445732868219250393148) (lf 15906676901) (lf 15906676901)) (lf 3178813)) (node (node (lf 123705863954577) (lf 1112519960179884058) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557171361) (lf 8781713105571002810380) (lf 106115557171361) (lf 106115557171361)) (lf 1144045712428351662) (lf 837755302262030364)) (node (node (lf 828759099802173576) (lf 108863664291910) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14698602707) (lf 96767761514544) (lf 14698602707) (lf 14698602707)) (lf 1153058410315284664) (lf 6346436651858344083484)))) (node (node (node (node (lf 1204359) (lf 6862999529118679597084) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 135805524607056) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951382) (lf 10738270288) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224768237)) (node (node (lf 97317584773257) (lf 8264979109117012951084) (lf 97317584773257) (lf 97317584773257)) (node (lf 11363716797751741530148) (lf 8781388844198808289288) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9371954918371161194702) (lf 891809490222497840) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162371)) (node (node (lf 10805813403) (lf 135800424562696) (lf 10805813403) (lf 10805813403)) (node (lf 35738221977629) (lf 8191093036038052151308) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121032745) (lf 8781650087062056714310) (lf 8121032745) (lf 8121032745)) (lf 3260753)) (node (node (lf 88253503491431971867082756) (lf 16577200232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1867988) (lf 8117360110635189665818) (lf 1867988) (lf 1867988)) (lf 7047094321) (lf 1116987275252531244))) (node (node (node (lf 1368199) (lf 9371954881531346681884) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 130853897093224) (lf 130303739076749) (lf 130303739076749)) (node (lf 8255152219) (lf 1071986464424575084) (lf 8255152219) (lf 8255152219)) (lf 9445872513899808129212)) (node (node (lf 14295670941) (lf 7084387492795500675124) (lf 14295670941) (lf 14295670941)) (node (lf 1466535) (lf 9445579717244617195528) (lf 1466535) (lf 1466535)) (node (lf 8657838161) (lf 8707863098672456384560) (lf 8657838161) (lf 8657838161)) (lf 3391763)) (node (node (lf 12684861581) (lf 806234502648332300) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401697948) (lf 8191201122429109239820) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8389500973) (lf 130849266532432) (lf 8389500973) (lf 8389500973)) (lf 3408231)) (node (node (lf 11342766243) (lf 1062947929356861476) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 999883785980477466) (lf 876623) (lf 876623)) (lf 1728691) (lf 1035945571703898198))) (node (node (node (lf 1155085) (lf 7084360464600666636328) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 8781280757807751200776) (lf 16040583343) (lf 16040583343)) (node (lf 53332555767837) (lf 9445579732637779984420) (lf 53332555767837) (lf 53332555767837)) (lf 9445881518900173848766)) (node (node (lf 7895918115861830975622) (lf 7896161332227578953792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 9445723832432693313544) (lf 12416622761) (lf 12416622761)) (node (lf 1053968771944571042) (lf 999902477678149692) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3309867)) (node (node (lf 122608365609119) (lf 135799082123276) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325167) (lf 1152998479011381260) (lf 17114325167) (lf 17114325167)) (node (lf 8523735087) (lf 1071986461069115496) (lf 8523735087) (lf 8523735087)) (lf 3506559)) (node (node (lf 57727112224777) (lf 1153057306105086000) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 90170691551268) (lf 14966972615) (lf 14966972615)) (lf 1040503) (lf 9297933715856727310360))) (node (node (node (lf 11745353863) (lf 9150593959243499175976) (lf 11745353863) (lf 11745353863)) (node (lf 106114751766673) (lf 891800696276959240) (lf 106114751766673) (lf 106114751766673)) (node (lf 1135030266232520860) (lf 8707863092075386617892) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658034785)) (node (node (lf 10404368998033204142098) (lf 8265105231896812109908) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855787295844221082) (lf 8781343810401557757964) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029942616135) (lf 8781713131959281877052) (lf 61029942616135) (lf 61029942616135)) (lf 3408193)) (node (node (lf 106113677861009) (lf 135801498501168) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 792721505682587674) (lf 106115288670369) (lf 106115288670369)) (lf 7449976913) (lf 1008892088102420508)) (node (node (lf 1342104577880981538) (lf 1112511167039520838) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1744981) (lf 891816091050360892) (lf 1744981) (lf 1744981)) (lf 17114833147) (lf 7822176177757792567324)))) (node (node (node (node (lf 872488965) (lf 7822257242551085383708) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 135805658841168) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120885333) (lf 999920074293493852) (lf 8120885333) (lf 8120885333)) (lf 139105067049149)) (node (node (lf 10109185075051814371347) (lf 963880282963492908) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16443187381) (lf 8117360100739585015816) (lf 16443187381) (lf 16443187381)) (node (lf 9371954918370892693662) (lf 990888681219424304) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178761)) (node (node (lf 10537361549) (lf 98415418146824) (lf 10537361549) (lf 10537361549)) (node (lf 33538661785629) (lf 9445471633052583362572) (lf 33538661785629) (lf 33538661785629)) (node (lf 909419) (lf 8781713137456840015942) (lf 909419) (lf 909419)) (lf 3178845)) (node (node (lf 125905692565667) (lf 130853897502830) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 9445525683944693301274) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056437) (lf 1135006071808557108))) (node (node (node (lf 1122313) (lf 9372062967922403770396) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 1071986465699643500) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832853203) (lf 792723699739787300) (lf 14832853203) (lf 14832853203)) (lf 70927023726687)) (node (node (lf 116560313417874) (lf 8265006135112823734324) (lf 116560313417874) (lf 116560313417874)) (node (lf 2023615) (lf 8707754990291166740488) (lf 2023615) (lf 2023615)) (node (lf 141302345474209) (lf 1071953475720249392) (lf 141302345474209) (lf 141302345474209)) (lf 3293467)) (node (node (lf 8117414157133615939724) (lf 846775145632071692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592315) (lf 9445579719443640451084) (lf 4362592315) (lf 4362592315)) (node (lf 139104127639725) (lf 1153052355081388112) (lf 139104127639725) (lf 139104127639725)) (lf 3309933)) (node (node (lf 11745419427) (lf 1112492473865175088) (lf 11745419427) (lf 11745419427)) (node (lf 1486246157188972610) (lf 1153006175592775706) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8121131061) (lf 1135030261064368224))) (node (node (node (lf 1206988891270258692) (lf 8265006128515753967656) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3288719401) (lf 6493947543058389352456) (lf 3288719401) (lf 3288719401)) (node (lf 12839366271999406669852) (lf 891802893152731172) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658083965)) (node (node (lf 10805780631) (lf 9371909865326282195008) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 9445732839631948070920) (lf 12953526425) (lf 12953526425)) (node (lf 64328477483045) (lf 1153024867290447932) (lf 64328477483045) (lf 64328477483045)) (lf 3244337)) (node (node (lf 14966579351) (lf 1112519959240359948) (lf 14966579351) (lf 14966579351)) (node (lf 96718788228421268288241712) (lf 9445723834631716569100) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 131407411994799) (lf 774704902311346204)) (node (node (lf 97318121824393) (lf 103362079621180) (lf 97318121824393) (lf 97318121824393)) (node (lf 1827023) (lf 1062939682751217700) (lf 1827023) (lf 1827023)) (lf 2089207) (lf 1117002668952191000))) (node (node (node (lf 113261375783046) (lf 9150611973642008690728) (lf 113261375783046) (lf 113261375783046)) (node (lf 864788446912544912) (lf 87970057879560) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105785658228184424664186958) (lf 1153011673151111204) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002361)) (node (node (lf 87421711769747) (lf 9150593984532266614870) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004372998078618) (lf 891800696545394700) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108016365720846534) (lf 999907975236288582) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3227975)) (node (node (lf 8264866511433774596240) (lf 135802974896198) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7121298999747529801888) (lf 990879889287249946) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7449944113) (lf 810740301567524904)) (node (node (lf 1417261) (lf 1112518863621029958) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 103364831281212) (lf 1745107) (lf 1745107)) (lf 17114816747) (lf 9150341751067296202780))))))
set_option maxRecDepth 524288 in
private def p28621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3482743c58f0b22341a742ce7f07963a0e1e98d3b1d03162c69b4e7f9cfe340c1e78d1e9cff15e42c88d049cef11240ae8e7695fb2bf473ecbfb02222de273dc1d9008d39e63508e658ea21ab2361c01f1cc919062158462828f190436181469cef041473ac01700f939ce0a58e009c47091c71148858c02195235cc01f0d71220e44188790cca2212738c02d009d39be32582570ad90bee146835105f539b6736811502262bb2736cb03021e2dfa3d9c7b30c7115c62d6852b0a0615c23d9c5a308311ebe3d987ad0cca1eba735c3eb080a106415c8e409cd300140fc474d82aa383a307c60f1a4e18443a64e5f85da2eea307c60f0c2a34ac707c07d006a12f43248e0f1c791d3603e8035142e34f425e86491c7a126c22284188e731d3439c4dfd821a397c5a681131bfa2bc272fc10d021e045472f4e6787d616e2732c1d91af11d1e3a3859a9cc70bb4377c3b50ddd396e72d80fa9cc3047c05180be9cbf37f45da4e5d85da2efa3abc01903551cce08681131bfa2df2361c7570e661b0a054c0a9014e106272dc00f03f9396600281fc8ddf0c8c07c8d690ddd38463248e07092e057c2f18e108d4719243514e5782ba37f2351c6910d160b841bf816104ae12741e2856c80931d243518047809200040234e459c8a11ca72ac40107f638fa729c40308e53946348868b05c20dfa727c1b904b139360858e4b851a0be2724c00b0085391e016808500fd373e21e8dce9c8b1014721c3fd1c8338fc1e34dbb8bc636ea71fc52b0a5216e271ec1551bd538ee681861519f938e670582ed1c6f1b5435e80f89c6b06b414d82c49c6738c468283d519fd38c61e783cd1a2d35be21e8e071ade12726f5c4bd1bd516862d085ad0c7138be324856c9c5b170c31c4e2b89763652714c5cd0b71389e2fe82f89ba7046403246cf9ba61b3a712c2df06fd388e1768e0b06461b3c3a786ee9c4312a42304e0b876e382a70fc0e90589387607280509c370fdc2314e19843a340a70bc21d04362d2270ac6f30d693846324843d027212e423a8e11092d384e321856c8e431d443904e1187fa1062707c49b088a38362f184189c170bb40fd4e07887a19247034e09887a381e25c849c9c0b080c1038cce9c0700b4042807c9c03028c31d4dff805a022c03e4dfd814611240824dfb810e21d26fcc01f00b537de2f185df094137d62f185df092d37ce0b08357010537c615b85b50a0137be0f280548d73016435586ad0e9e1d4435c86a101ee00240224ded803e011235ec7430d7937ae324849c9b9704b46e5436b86d60dec1624de985220a3c00e4de78962307a6f2c2ed0f191b8639886e09bc7055424c4de18e361ca41f283b508bd35166f08de3095612c46a24de39bc234ac2528d329bc312b425b84b31a45377e20183909bbb05440a982c4836b06d427c4ddb8e621cfa24fc2e301d9126e24f83c10935376606784168dcf177c1a986e68cab177c32a4dd78146007217bc28d05ed37560c58d669ba71d3c34f4dd195f604445f54dcf897611da6e6c6b50a3a1bcc387c70f077d372e15083369b93016c1f28dc78d6a1bcc38d42f786a20bda2f8c5dd0be1371619380b89b87016c3578dc1808a36fe3a486a28e7b1d4439e46e58dca0a526decd690d5536ee1f584189b731cac3a787109b6f044452d4d758bba0b946ba4db58b32163c2c18d3a9b670d5c2b54295850a0a526d8c5df0bee19423a5c74d0e9536be6228c5104362c626d6c5cb0c6935be2fb86328bdf17742e482db0bdd0b2e17782ca8def132c28146e58dee1d4c37246e78c061952165c2cb050a075c0e78d6f052d1a7634e86e7055136ae2d882c4854b0a2c1524da9841608345964da7988e084c5864da5825e061a6d1c7d508521f3a0e4c18d039118ee22181048c6f18ec2cf86369b430a342fe82fc9b3f178c06583eb082d1f8e2ee85c50fc536762e586390b5a13ca6cdc28d05ed36662ee8d989adb173431c436386820d8c437c2a91ada1bd2430c5dd10dd216e2f081c109a614021c3c86110ba107c42d4385870e0ab41c24d9985ca171c2f94d97855a0aec0f64d95825e100c23a4d938146041243ac13300c921ce095806482af03b40ab82c486d30de41b482c48fd708dc03346eb827201922fac2e10be91b7612582a90dba1d3437547e98bba0b942fa47e58452019a282c0cb01d907c60de850483d707ac15781f08fc70b942f9441d8fc61f943f4841d0fd521be17385f28fcf1f9c43a8877083a21ba3f3c7e710e6107c43647e7884610a443547e38fc21f9c20f87e28fc3108c21487e09b23071426585009b1f17142f64d8d80fa01fc029805101a60d541718d629b171d3c3674d8980ba11846c3c6b11b0b1d0c3924d838a46360c0c9850309de159c1cb85430c0217341f685b89b0707040df856a9b0300840eb80448d331a6436b46cb8e621b2a6bfc4450b711b463a886d09afb11241e34d678046359c02d4d7b83a235e601580449aef147c12481f89aeb170c2f84d738ea61d1a37dc74f0df535c636387510d4135be15486e31adb1d543734d6b8d9e1d3c35540e381c60b126b4c74f0d71359e0cc86af0d931d243644d6587ba15ba6b1c5e1037a0b126b0c3e10105357e16f817701d922062848515110135760de85009ab7032c20b435f85920c0c1af44f9899213e20cec19d0039) (ReplayFast.packedGroup 6 0x1bcc36c46cd8de61b32360c6f30d811bb63a886ec8d8f1d44363470b8e8a1cd2384c7530e8d027e3a9809e8db71d5436d46ff8e921bfa1f4c74f07d11ade3a786b68d2f1d3c34b47078e9e1caa1f4c71d07d10efe38583be8e0b1c241df46ed8e0e0efa374c70d077d1ade38283be85531bb4154469b8dd20aa204fc6b7013d005634d80148d2f1a5c00a4d8f87e2376237bc5e10ded36262ee8d8e8beb17742fa4d5d8bc236420f8c5e103e119462ef865085ff0a3417f42fd851a0bf232cc5df0cb1194e2ef86528be717742f945ed8bba17b232bc5df0cad140e2f085028a0f178428344ff8bc213fa6adc5e11ab914062f0850083270a3c0c947438bc6356a20ac5e30829105e2f184168837178c20d46a387c21a8a2d5c5ab1be11cbe3a1872e9ae70b140738d21853602e244bc40109e20e5a443c3d9078d10a6220842884db023c0728e7103ce077c6ee826d02f921d61e08474839309340e440a7811e052c31d8183002e029c1b3837700f6204612682c4901f0ecc1c947ed87be10f425d8de28f670f8439fc2530ad509b66ee808f06ce09b4162803500f51bc607286f0805f00bc39f47a58426016a3ccc3b31bbd1d3604888748e7f00c416246f18de202ea399c09510e91cc6109805e8e4f084c02e46f1802e013a377c42100851aa637986a88c67172c31946d7876a1ad630a84608d4b00ac6f640a981521a9466d86ad8b1633622cdc2a90b3635cc37446a5879616446674107876a38e2054c0a9020e06a41e88d030b163402351c03704aa01fa326c5cb0c71183e1f6844e8baf05641624429887e16e220cc00f01f506a6697858b1a59051e71983d107a634c2083c3cb079a164468a40a98792041c0548155035234841e583d31c22051c31b860f0102095c101825b0f3209046e98d9b0f5239742c78e5e828f0f240548155035234841e5810701020f4c708843d0976051c24e41a98792041c05481550352383c7418e7e835302a408383c907961d3473f40a981521bba0a3c561078d02a608383c9028e06a4054810d1cee385a054c1a90406051c054814102ba1ecc1da8e6316fa098471c40a988320f2444386490352051c083825b0852128c1e48e030406301c3d980a8885301f400b808104ae1924351849d088e0c946b6837f05be0b5405e44198406051c083825b048210640ae813f0ed910661e48107110e192412d82410352080c0a387b30f323624251842883530f2c32241779602043c5be4147828e05dc10183c91c0e057408381610dd606a21f1c6990d7d06a66cd825b04821e341768b7c82ef05dc1e981471a760f4c7404177980e051e25c810707920f2c2c883e31cfe381c0b0815d1b362ec417687a4820f096c083841902aa021c04581470c6e34841e586a51bfa1c9c10181770482203c0b9889c82ef0f2c39383b504ca0d745ab8acd00ba007c01586b50d5a1bcc3a887290d421184231842b0081051e20c808b010e0554083847d04b60f2432d84bd0e6637f432683d3035219246f58203078a112422382411cde366c192817302ee1fb440887c5100a030c1a385d7028d0c963488e2d0d2506a61e9825b076e34a469d8b551596087430a805d003e1acc35687310ea21cfc36b86f10d4214e426c8d790396097c13281d1064a31b414983b7048207e40c481a88c9b05546fe83c91c3239fc5a08e3b0c9237ac02e84490c9a1acc5d682610e621b5c7054733883212f4043815504b60f241e5859107c6381473f8deb078a11241208e6f1b36225a20cc4190ddd1c9e30886151a791a96693858f1a5510660838df70796106470b815d0e65106644386490832128c6fb83cb0406041c71180850e4e1a94054814102ba398e7318b7c81531a941e580a88e4f0f2c3d946bb8ea21aea392c4490647028c08540a987920ed44c28c1308c21c9c39886f106460bac1768b7d0892042c05484a08d4b0f2c1db83b504ca09846098a7908c200ac39387250e621d0c36b86a51cd20112711c419094637dc1e58203020e1ecc6c4c3b51826362458047b3983218546094419910e1924083825b07921a8c20c815f00e615b42b783c50a5617843d984969c2f304c0898b7c88330f24083888704b61a8c324849d09360f1422284470bc639bc31c85c30d260dfc15884188e671ccc6094429893a37f42248447048204fc31c8d6d101620242e18429101937de3228c068c9b0f241e284490ada388c5d646458b2218662cb8d18820f0f2421e861902aa12ec6fb81071a420f2c1e98e110c9a284c322464d9a420f2c1e98e11079210f46fb858f144219167228d6f0b9a0be62e58396820f0f2421e86190116021c71e8e7f07960f4c5658b55003e086c02d86ad0ea21a846bc825f07a60f2421e8e3d0796286c25d8155093a19143268e17023a0be40834e17879210f471e83cb07a6022c565808716aa007c02d86b30e621b5c7058bbc8c331864377cd2107961bba708cdb51a7d186630c843d079212e470888879cfe0f2c1e98c1a8c33385c1e586190ddf30642c78c1c8c333a1470b8203087a096c1e484b90c92381c351849702820574039860b0c320bec12086ef0bc6043473584748ddf0f2c5be82ed0dde09844434e179d0a096c70b8d21048212e41e48d211c0e057412d86a30c320bec603859107c6225e5d882ed112d34867438d030b32)) (q (ReplayFast.packedGroup 6 0x27847578c4f03163b746ff807b0786091c126824f03f2038c369804f0d92072c1348ea303313b76045802d02ca054c0a88d8d009d3b6e31285429db30ec476bc4ef07253b56011818b00be3b4e6b58d769da3025c767c0e51d2d3abe11584ef1d5d02de09580b69adf0254437c23100cd02de4378aab1ade02da168c1d9008e099c6f6859505a2002c013802903ee3b0619f8e689adf0f6c01c8b35003e35cc08680311d8233742918e13078e08ec21884ef00be0e5c35883f708da36146b74ecd88c63b2e30585429d832cd400f851f1d823b26641857f19b13b061ed80390c06091c6b9810d006208ac627818b1d810626355805e816f02dc66e8cc910de06245554ebb89de0e5a0c4c0310a460f841e38431166a007c6b9810d00be1ac46c28189047613bc1cb83f708da35be2a18ebb19a9062635586fb00620f84291802b1c0a094c0aa856b19ae13d41e8839e81e715ac27a839e816f147c664886f15562cd400f8d73021a00c40798c8304760924277805f072e1acc35786991b7e1a940fc81cb031202dc0d640f3821a35cc5558b3519920f4c28f802b071221bc00f80310456023c627818b00be1acc3558d6f0d321a5c35b81fd03f203cc1238ba3029602026b7cd730d661aac34c869703fa35bc35b8cd501e604745d14ec78d2a1a4c762c5f70cb1180e03f816701050d4e1a986030cb13b0e265850090df2cd44378c4f031600c4555801f1ae60434097811719aa2e8c21c805f0d661ac43658d851d6e0e5c1fb84630c16152a760c05f1ad607e275fcddd00fa020401a824f05893af603e803505893ade26c819903ae3362437c0311556007c6b9810d13ba2784277839707ee3adc66c81ab1906076402f86b30d5e1ac434c8dbf1b0a37b40058d7719ba04bc2918cd50a9221bc75dc60b08c506ae01c83db011e384c03f807d049a05540a88ddd03c206ac42d83af1d730fac20b4eb7806213bc1cb8aab003e35cc0868cc900be1abc6df86a5039602dc0d84ea389b215126b9c12b1ae53a8629185449d3707841414d73966a3a8c0188b3503fe04342778e9b1d4233741028d73190600b404581e3009e02cc0d84d7399aa00c4277839707ee081428f8c83011e3adc6c181411ae605540a58cd717463a3471d871e9d6f00c475ac4ef101d3ace21c80fa81c703ac0714e8d88663a32758ce1500b13a8629181ff1d493a6e0ff8ea11d353abe0f181ab03620064059804e9d5b120439787009d5713ac2a485cd072d3aa61028c829d4f173431a4ea589de1512751c20b189d3a864ee89e10a4e14941058c4f112e13bc2dc83fb072d3a7e6f6839f1d3b1bec34f4e9b89de152423883969d3308a40314e97876200cc0284e958d3207e20a4c649092d00c60188b35010e05240324e93819a034400e4e91831607e2747c08710e53a36252845e9afb0f746be486f886210cc1e383dd19ad030e1688361018621ba745c5cf09e53a261fb83969d0f0e440288d9f0751005628e818b002a1c3a740c43908662e8c38e8cd69bfb1ab40fc4cdb805e013a356c6d90e1d0526018812b166900c666d8031079205246b98cdd02aa335c1e88cc90072384c3564d7387aa055466b414999b600c40a48e8919b91f861e28566829315e43f08c828063336c6fe8cd504263a1c740805713ba27846fc805d155604340888ba3029a052405186ad01ca363404b804f006200bc6b9837704860a0a743ce8102821aac0a58e8717453a0666d8e811d1338143564e83822e364a740ccdb1bfa335410989dd13c233742ba851b0af2337c641837d011e3a04741805f021a04440be8ba31b260f0403e8081006e093c7054e818d661aac70a86991ade3a0403e8247002e00e466481fb07120bac35b84310872042c5d14e879bfa33540888cdb0a3a38ea6b7c3df07b6335c66484331add3a161278e4a9d07023c00f80231556313c0168e329d0301ec040803907be332466b838908661c3a73fc18d003939de21c80f89ce70ffc2dc4e6f86fa0a026f8c1171be113c627484f10b7139ae22487469cd321bc1b04e638c921a4271dcd69087238ec07b4e5f87ee117a71ecd69087203ec71dc0110d6d38e627b839e9c670394718c1e3009d38b617581fc9c4f007c02c4e1988060e5a709c08f04a601fa6feccdb1c26336c3568dfd025e336c4ee89e102a6023c70c8cdd0d4637741bb8e0b030d388e28e86b69c3315cc66c4e13897e337c2c38cd89c23087c6fc4e0f84a60202356c6ad1905382e06f80e7058937f666d8dfd097e337c2ba858f19ba38146414e0787b20ea26feccdb0d5a04bc66d8c831bfa3816047825307c202026fecc8319ba15d466f837d011e060a6fbc3db0072020a6f8c0a3017537ae21f844109d216e26f1c60306a6392a6ecc01b0171364625d843d07ba12726c6c1df03ce0b126c1c3db007201f26b7c3890d6d1f861e4808f010201f4129803919ba0f4c66447558782360a3a9c3dd1add055e06381568ea300b46c645718b4e15c23a7c3e11cdd1d262958e128e8f0f746f5474587c238f20dac5d903691cd61008da88bd310bc3f044f98bb213e22eac5d50bd10e861c483a087370e241cd439f87120e7a14bc285052d0e761c4839c86bf0cfc1af472b822e39ca386c28d1c4d051e38681468e3b0f7c73b470d879638c2379c3dd1c0d005637980148db3) (ReplayFast.packedGroup 6 0x14240cc4ef18316066266ac3cb003e33547784f718dfe1c5277ac52304a60f843518ef50a893bc601586a10dfa3bc224cc3df09313dbe01580590d561abc37d8dbf1de13db67778e3e9b8f371c02d4f6b88721bb27b4c3cb079a0f3c5fb8cd1190233347b3c1551c0909e60478e0504a637741bb81e104f13d9626784cb003a0eb41d583d71b1d37be0748dee9ec712e423b4f6187ae0eaa7afc5230ad901d61e080751b2535c60eb8d709ebb02140324f5b83ca07740ce8f5981420b126b8c02109ba27746b881989eaf102c240475187621d427aac3450db9276e1e989da9ea720447a8c15f00f93d3e2778397080e0ffc7a6ccc90a893d2e26585b89e930ecc1c84f47888e11147974f45837e064a7a1c6ff0e093d0628e86ec9e7f380c1aa8e469c830f647204f3d8a3a07e2641c109190604123a8c3db00660eac3a883a8824f049c0324f3b8582096279cc0890fc93cde1a881089d0f00b41d883db1d0d3cd6049886e9e6711342258f2e9e630224784c15d089201f404083c7002e093c784810a9e5f139427585b89c1f02247074bf99b0a0efa018c03117f13cb600e84d38382134c0c94f2b8762377a791c02d011a20446c68f229e53100c70c80bb017e174407482a49e4f13646b34f25858a3c8e0748e709e43034c20d4f1f8b9613ca690c0e91a413c761ea86b69e37028c00e818d058a056c127807a902301f4408807e9e33113478bc34f1c953c5612a8257058938c6016808d1c613c4e0af8161058920461aa881087e30fc47064f1187ee0ffc203845f19923c3e21883c6834300740d080be9e1b048c05181089e170f1c0848f098c0a392a783c0a50e17103c1fa42a98e160aa2782c1a100393c0e15681629e03147c0fc4eff806a00dc1624efd889a112c77dc4f1072d38e61e98e388baf056c2eb4ef9814633646c94eb7845606c2751ccc9078d3a7e32484c69d030fdc05f4d73807a0b12202c62b080a11e266ec5231af9336623c810919070d443864c4f9dde16e24f0c4ef1ae527760eb8d788b370ec420180bb017e031c16c80ec80633a3c01842f185de0bc42cd4689846e01aa1c0c523110d06ae10b805a806306ac072803080a3102c66e40318356022c016805103560394018417f82aa0f7c6ff40b781160f843518ddd1bfd00c60d58e9f1d02320c045802d19b202dc01889dd13c2013c0bf8381071a0ffc2038cc9189e0f846ff83c702aa052c227823b0bf615221c0cea3072d05fe045802d009e13bc0ee81e51bba37fc03d817d02fe0f0c1a483810d12150a74fc1ab01ca3a7a757c4bf08ed3a7e0d58e81011600b405b803113ba27840278e9f1c32100c751c4eb01820b5c1524e9f811600b40ee81e51bba01ec0be817f069212fc1c04e81835602dc4ee89e104d9384e1f08e1299bb0f4c27b839a99ab399402d4cc98a4e14942dc4c4f8afe33722e9c0b90176174c1524b358a8e0f1c305843108c51c8e37f87229557102c1ce49df840a147c6fc8e150e1d0b4621485b90a4e0f1a0d5c1ab15562cd416889df00622aac66c8c8303b23b5c62782171bf21acc35786cb1b7e00c476b8c4f003e37b40058eb70725277e0478ef919aa33640188cc90056277c66e852307c23abc1e349df871202dc0478e8107a613dc1cf86fd13b7147c37642d199b206ac5558b350062276c4ef8e9f19063a8c66483db00720ea4102857f1bf2337435986af0a461b8434c8dbf078e10fc21e82d1082e091c0a88d609d472cd455581ab1d3e320c66c8ea30d853a7e0478e9f1df30f6c01c8d8300fe0eac1d48e1302aa054412685011def16cc20b4ef58dee15aa74fccc9011e2aac66c80311dae313c0eb8e9f19ba148c1f082530d4615ac37b8e189de7072c0224ef1873e14443524eef814a0fd2134c21703a209a43524ec19bf239e46f64ea9840a016a66bc20b00b52e8e0058d66835733641d98b351556007c05b89db13be0f6c01c81ab190607647778cd51d52313c10b8df90d661abc35886e10d9636fc6c28045008e002c013802901b203740cb81990526170414a80c101721b8c1fb80a30d3a335c5d180830872044412386b90686099a754caab19b2320c0ec8031003e276c4ef84ef072e0fdc7548df90d661abc35886e10d3236fc6c2857f008a011c66e800b004e00a406e8cd71ac2091c13381f70b2a3b0266bc1550296335c5d181111d193bbe01880b713ba27847758e189ddb052c0414eeb89ca13ac1c6842908f214ec1e341ab80720f6c018801f13ba27840478e131b0601fc66e81550296091c28f8cd7174606ac627820b031607e436986d50d92361475b8e1919aa0e5c08883f71d1906ae277822b03560e5a774c20b1bf13b9e22585b89d471a847328ea29dcb39e402d4ee386ee0a02770c5430c5610a41e34edf82963a0a764c2690d853abe1f08523011e381412986a302aa052c2b5856d0a0618042d9844e9d3f00ac1e984f71d3d3a8e1028df89ae7148c115854484d339e46fc416989de386205bc12b016d05961f08e0281c7111c2dc40b7816e022c0718d8302ca3a5a071ccc9016e022c0168d7313ba278407183e10d4637fc7098ddd02d205940aa8151009e335c0f282e50476106c20587d1115210bc45540e3816e022c59a803119ba147c1348eaf01c6008c62742699d923372071c0b70062022c0168d7313ba))) (q (q (ReplayFast.packedGroup 6 0x12c41f287130e22399437d86e719de30147478b3f1c4e04445d58f8b88923e2a62bd06719f6334c2018ebb18ae277467a506799f6334c01883cb00561a7c37d8fbb081230148338ce70dce1fb4677506799f6334c01883cb20cb36fc38a8fcea0c700ac373506193b61bf282fc02b0d561bec3734cfb87b633ea82ec45f079a3fce6c28ff29dd33a3c6024cfb99f62cfc774812b18093ba667d8b3f00d608c464780310b2e33d267dccfb19ce00c425889eb13d2007c77483ff080e0fdc66483c720ba016c71381ff02222eac22686351e5e152282ece651c2a1c4c6f083e5021a04441e68bab1cae33ba774c0311d76315c67a8ee91cca1c4c2cb88ff191e33bc602905b811e3ff282cc1111c4e3f5e7328fd699f7386467a89eb13d213ac272842900620e042be8cfaa0af0ec41c8505587d61052829c4331e393e8e0c58fa2a0a300b40468fb8a09f136470c456f842e017a2b4c56f078615a273fc0a302052aae01e8e7e8dcf0f4455545658cae1b9c1a683388ac315842b283c6852b170414a4afd9cda2bf2826c2a1035d412e1068b08a03b084c5ef4dbd869e0bfa20ccd8b1ad207ec0fb83bd0831172621c901d1b7a017223bc62908ed0b6e2e482db0be5412616d85c905490cc61988478a08f189c2a350458046410e1058dc8808336fc02050418b8e218281fc43905da409c1f18fac9eaf10cc7ab503d827a08ca81dc18b1aed06ae01181aa8c5f18bc2dc50398072007281bc11f00c93dfe21c82ed204e003c7bf4233846601aa7d6c51f1f5940d60c9801ca067094c0448360a0630bb428f8e3ca05f043402e502d84a60d827dcc2531f7109e63518278a057006442d83aa93bb00844ee502987a6403a6bcc63f120913fe26584fe99af1c4c7328cd68777008c66b43b9805635e474e8e3880230ee400883bb204e0bb435f869903f9409e176811301f5409615081a6a047048472b5021825a0dd419e501f8142038405e501d822203da80dcd8700b940661ef807ca02f020c0b7807ea02b0f8401c84fb0755404e28e821105da0efc37486bd0d3203ec0078fbc80d308e40344ead8056102c756839c9eff35a46c580f903ee05047bf5011896e0f92807c02b073d40360e88044a017087c02d500989ca13ac214847286d701f40c28035006e0daa803c0d3082d3cf60c58f3ca00b052c6c1500388c23ac675887289fbb3f7402f500183b237b27ffc0871ffb05546c14ffb86da09ea7fcc6270a953dde21e84b91eed3d567ee805c9ae73d540fe403b807635ca7fbc15d02153fd600d80bc914b22b421688a49b8f0f940ff8dc69fe71c5c1f2438380720f6c1d442df85be0e0a7f8c0cb1c193fbe15e82ad01d93fb600d81ac9fd70c143ce404980921aba7f4c22100bd3d860998068911704ec06048079c1a3d8420b4803882e107218fc31b063e0c4445b4317862e0c344018303100d0c3618b8307061a222a47fc3cd112712ac1f24889882e0eba18bc80511120c5c449421d9fd223fc10e4fe99fca084c1088b209fcb1f7c596489d9fca2c8a44cc135067122467f4889d11220c0c44c4fe99fd2224c187888a9fd30c2418c88889fcf04bc20180be9eb30a2c14880be961f04d4314847a91ff087c3ef48fb819e007247cc4fb075d23ce112822318751f7e3ef8c8b0442311a3efc21b042e314a10ec21d16761f6e10a8b1a819b033400e44238c46173c23d436386c61f6c3ee84230fbd1f6e213842511e50d8e47687db085e23c212ec25d03660d8a10ec21f0432087458748f7878a0f0447ac5e10bbe159a2f4c0a10171107620e85e911ea109421088fa91eb23e421588fe8bd310b42f4842711ed21a606080bb05163d62433c8670a2a145c47a486790d2144c4334fe588162ca27f1c59118893f86096837503013f7e088843901ed3f766c3845e9fb716646224fd98e8a31fa7ebc7131f9d3f5621983cd0dd93f4e7a08c7a9fa30d5412c4fcf89620f927e6c6bf0d3207ea7e5c2e303d93f261f08dfe9f8f0bb438786d903f53f160738377030d3f0e31f88369f8303a47dfc29901713ef628e81fc9f7700ac1ce4fb987c201fa723c3e11c8d3ede0e285009f6b00746f481bf05893ece2fc85fb078d13e628584f89f6300640d74faf84ae054c0404fad849207ea1b0c03907b601fa1a1c34306c13eae29185468bef17dc32a4e21886638827d4c43d1f4f0f741e34fa58046088c02d4fa3844613746b3471b87121c6a6b2c6491ac93e861ac86589f3f146430585469e6f3cdc6c940a7823a029a7cec3c50a893e6e01a83689f3312e40a44f97827201aa7cac4071ce53e4e08f8d929c9b05047264f919c2a37827bec01f1ef93e3e04486ea82930f740a44e2d8da2399428e82130dda016c21880051c5a042272cc1110872117a078c6d11cca147410986ed00ba016c0788e589f1b0efc6c2845c9f17045c0a78d929f1300947c3c3df02aa01f25fcce8d08662fe2784c3df1e113e160aa81829f07189425f8477078a150a7c0c5b30a593dfe12380809efb016c7bcce651ef21c4c1f24f7b8a4e149420083fb0b713de601586ab0d5e1bec6df8043084a0e723a0c09510e51b3636687408e3738e428d8f428d371aa438d409f813e1a6a7b7c3cb1edd37561058dd49eef18942394eb789de3ada7bac70d02153dce35986ab0d961bec1cf85110a13) (ReplayFast.packedGroup 6 0xb12378c12f0de1456e1098df888f7456c23d515f82222ee28aece3b0d55456e8208694a17b089c85e51598c521a428abc70d1bc61a42325cfa103010946128864b0ad14556176810f083206228a9c0390751433615090cc9df3048c2218ef88ddf00ac37750cf8246433a4facbc513e9035e06b9151882a168c1f590ed203e04b4152404983a201240d5514b827643b243ac3c107be21d48a5847895d34474574514f85da10628a6c02d0116079405b514b8c5213128a4c10f180144060509100a28f175c6fb5145831e00722a8c55108fd450e37d8baaa2830f346aa513f8b32165c6ac513d86c207147e8513b86f6061a89cc299018144de1768faca26b0f7c0aa8082a26705046c150a38a3a428a898c07d002e02e416a817ca25f1024838512d85360302895ce0d094144a62c48cb4a24f3dc437351258b1232b2891c5e30bbe126a890c2490a3e062c6fe511f8e26419a88ec1550de5446e30a811308c144661b78180a22f08fc19e51158c521a52889cd8f075d079607581e4a22310e4809510f8df6418a1aec35d1839443675c8504a2170fac3a180b88caf146c1e986b6869b0d3432b51099faa1cb48384f7f82263dfa883c58917dd441630282fca20713f41d751018146058a282cd8f017e02ec16c8504a1ff08f47cb50fd831e135a7b1c4a714f91cde21e8f628c13193c3044709827211e20dac7090e6e06d287dc43b202543e62c585791a6d3cee15e8f3aa1ef192425c8692a1eb0a2c14781aca1e70a4414580bca1e304f411e50ef997a15f46614063826e018a876c0e1014202ea86bd0d7165943ae12390e68213048408450e9818e0b1206bc0e10142035a873c51d041a3a42872c4390226404a871c5890aee32fa870c5890b1a330286fc5851aaf165c6ab50dd8aee2cba86dc589165543661a78258a1af165c5b450d582c2434e12b8df6978b0f6c5e24e7587be057473a810a9cc3363c00e4cd9848e0d82366c51d1de21b3429c43319cc2047c2218f9706623362868c25702c23582867c44308f14336051812101713f466c18fd106c1432e6f782c49e1b110c78650c9805a37a2779c24f01020d2c13f4e7d83c20a6c0d84757804a3bcc3ab4e6d80ae39b473e50c7822a304a191c323027d43166c3805e9ea300d47a850c38872044423050c18bbe178c0aa84a0a17b0a8485e50bf841e2ad285ec12d21770dc419e50b9878a151a75fc08f1d7e06c47d881af03b60784859828f1ac53afe047828b05363afc16090b7806e204275fc08f1d7d42d6127808099cb023c01c8d8302a220425e2c5e10bc600e41d74ba99752043c08a8bc497532ea40888ce49807300c08a8c2498ab082c1078c54a167023c127815300f5299e21c843314cd350e1e783cd1a8542c60728e7081a3023c12990831c1e148c1f0856d01a209fc2d8837d0ca942be1e783cb182130be25384b5185d0336066808d06c2093c1268d8307b600b48188e711bd203a4791907f215b17841d740cd83ce02341b0824f049a360c1ed9051005a37a483f83af0bc2216c0664f0183163c02855c543078a11ca854c3d31f75429e1ef82530a4638ba852c20b17b9428e1e690a188761ada78ec4330a3e3c7284fc02b1c71427621c8433176d3d4e1ef802d011a3d4a19dc28b051a0cea84dc291051a042284ccbd902222dd284bc07d02b2204284ac4d90a85424e0a5807d07823b7a848c3df02ba01f41358082a11f04740a58e750c7507960f2804ea11b028c09082a1017d422e76f8ee7889a3b9a844c02d01163872843c15d191d42161e28548a1070f7c0aa8080a1030f0c2a44ebd8ba20a926b1cddd1d79034612983e10a461ecc7dc856d04fa09fc04080d106b20b746b1507f8bc6034c162507d8c4e17da83dc12d1c1605f2837c27d04fe0b740f6503f8c6204d46e740cd805a03346c6503181c239c2813ccfb0e213ebe089903084bb0b3c12e4f658b523d922cdc59b1bbd15966d885649d5b080c81f45c98222172218fc3d11d590c3618f830c9edf007c7b74ed5840a3b52798c3df1e6123ce21c90268023004c00843e9843e23ca1c5c38b07d139ae26a906e9ba7021c6e948f987b223e2587c4bf161d383e1f08fae8a1b0f84707414f829e39aa0dac50d036937ce1ef8df2a0f3032c6dd4d8f8bc6363a83bc3c30a8d41d6318822f0a8d41ce28f81fca0e310cc240506f8c0a14b27c9cdb909053ba61058dfc9b6736cc2b34e018996356a677c43d19bf12ec23a4cd385422aac70580b8991f048c700428987620e4a142c289050a008c0cb4c0588823cba5d5c3cb201d04a6221812908f1053608d82f3029a040a59fc13700c92ade291856a93d3337c6028bab156e27a4389808b005a3e1c7c949eb84763a824f4cbab156e00b4602808b1f0e33bc1e68e651dd22cfc4f589e91d0e12ac66983e508161c4437d839d00020164086826d1dd2323c59f506d847a019a835c3d7078d41a636486d28ddf1bbc1ce4c8f9d52323a055c0ab0039419e1e684a707c93e4e47f8cee99b304e4051844319b23e4a67cc0891f7133d608f8e568b8f171c2f64bab80622eac67a8cf89f47084c7bec3cb1ef933d62c48cf48d87007c3618e7920153a160eb8fa299f70e2421983d10d6d339e22680811d0a39fa62bc56b0ad20d64295848f0ca92eae0188c5719ce33ec66983cb0056)) (q (ReplayFast.packedGroup 6 0x15f456847058a3e1c12718c57716d136361048e909b0f1024777433b827618c419d8cd7827618c46ef84031c323bac602c3c108f129162038f4c94830e643cc4a3d803e0a8401586a50086072c06c8dd9204928c603c8798945b05740414a29873201e475a8c18893311240ae849893cf15dc2be8ae092df0e6475a490186e6445243ac43f180920467bc805a8f6f1554780426f810609bc03e47258c4e0dcc8b9810b0d2a093417281ec8e370f4c20590630c7e1c04397847e877308241dc470588720bb438786d920e51bfe044886e8b53057439241e38042078a2cec20b1e010ee6176907283cf00ac1e9871a83c7075c1dc40e9871210cc06bcf4320c502d61c4906308664182046c4cd0a5901e601680791c66023405a9051134502d603c8e3103c6023405a80d7236e285a06bc08d0aee46e2046c08d00f200b4719408d811a01e40168de901ad03860518e2c81af078c7188f2301c2035c37f40b59d7608ac27780b50361035e03c8e3101d203840168de91e3503362ae81f880f300b48288079019a035c51c8a1f12be268c0bf8a31095626ec2ef85dd0b520b0c0c98589003a2904051896f0876164c522837d0d1a182c3128627145a279c5d484611b0e13da066c079178a023406b80cd02fe1c142ce808d00f22f14066817f0e0a079c0468079178a03340bf87050f6e15f451747b7819a01e40468bc502fe1c142be808d00f22f14066817f0e0a41440a384ab081626d41c485df0bba469c28f818b0b0215dc51e8a3506fa1a343db8625073628a47ea86fc8f6f147c2ef85e30aaa154c6fe8901086612fc51447058bc2178c4f98a0f2386282a2cec57d12ad035e046802d00f216a42ce82c301ad079e2be89fa819b033403c857d132d035e79a806509e6064c1cb80af003903364c28079805a37a403c808d20a2035c06681e70ea2346c5a58f350b12347a066c0cd01ae01e404690510ea2318c27f8f231a2d13fe0118cd711fd079e04690510ea2341206bd05100f2035c0f38c1b161630cc79a8589186d079e06b8f2300f2414461680d700f241445f080cd20a20e64791814709564112066c0d700f2414460d4079805a37a404680cd00f23cd40f384ff0aee15f468c44ff9a0615cc8de41e780f23cd404680d71e46019459f810d023e079c79a857d0aee30c20f3cc1500620f4c1c48b7d21f6306203cc0d700f203340ef81e689ef043c1df426d8afa2eba0f3c0d700f2033460341df8afa303206bcf23019a00b404690b3216209b46c681e71dba035a03ccf2303be01e447e43bf80463fa203cc079077e13dc2be83d30712304c028851f08663d0a27bc079077e13dc23e808d019a41442018e1909fe1c140f388111d7a407c20d87b68e0b00b404690310dff46c403d824d049e3c921dfc3d307122f748528c17170610ec255840b0a3e062c38283bf1bfa1bfc39791ba902300b40468403027621d4876881090eb100c43a48fd960e15f45804079805a023487a807903bf30a42be8c1480f3023401690510146007442d90f5019a01e4738903101d2032c4088fb500f605040ef84c3221213dc2be8c130816129447e510987a60e2460b8c210956102c28f910883bf100c43a8ef880f3077c0f3802d011a028c2eb909700f60f0403c824f003a364c0c981210b5a392a8e1c4f70f6f102c3db4ee98a3e062c77451c18c4e13028dfc54f07353bde42d81931dee0eba8dec7511a01032e065841aa0e7062c83951bb8736157423f4f1b811a3c6a031c22d00c546e62b98a0ea36f15f451a5189a31230c27dac24f1f6946c68d881629ea30f7c7a851b58afa2da28d9c209166546c6016808d049e01ec1a58280a35f14fc1e351ad8416083c6285171829645c22d5c5b70b5622228d5c37d097e061a792d0311e4946a610589b685070fbc20b410b845e0a0a03cc3c100f2042a8b9c22f22e5041608581050236392a8d3c20b136946262be8c368c5f122c20b461f8c3e18ba6d5c2132311169e2d38daaa303084c8c0453b8a7611ca8d2c12d05420cd207ac3fd014a02ea007c0f501f2003c1de81fc978746940878115178546965d3811119c545268a48b84865f0cbc05e5181841e46028d1c37d04fd46862c989e8a33f07840ed82c4a33b300408a8c22a33743345dd4c4f87960f920e1cfb503860b1230dc2ed2331101620284790c36313a8ccc3b5076e396a8cbc22f0a9618b47a64cdf887a04bc66f5195825a0dc40c351938c2238828c8c625097e1a427bcc3cb1ef13fe61178ff88de3025c378518f8146045c05c518d841625ca8c5cc2302222e12194c329017d46261058c60a30f082c5ef518581363f7a229c4530d6d460e1058bd2a303082c629517f8c6215226dbcdb714f53d4e43d866b10bd21d609d88749e473d4c1ef82b1055a3c8a8acc37322b145f60908d9285070dcc14150f587be057403e4e3583ae3bc200cd0f5003200d471a517b86d20a020e4c03903b613f40e45179821e45de1768fbd001e03d28bac37304f545ce1b9827e8f5f18f43d786670cda1ef28b5c6990b1245aa8b8c11b02f928ee1be8377147628f46ee516f822a043c5da516d889e0f1a0c4cf1d022a06228b5d0e718f945a62c685750b0e34da809c43b021e404a8b3c22704f5249649389250589459601d8413075d38ce04b8e32a2c7177c2b451618532) (ReplayFast.packedGroup 6 0x4c41e38b8d18a2148c88282ed040608f43c64e55826631c41ee8bdd04b6015c1028e55096a3f6272ac793078e148c11f4de597ba12f463f859918d10bee4398b1882672f7421e825b07ba0bec0998f611b9e46bc63d823d0c52395217dcbdd087a096c1ee8b19040a396c628823b078e1edc2958c7b0b1e31fc3a3814f05f637945c64e5b97ba04d46e786310c5231ec72ac58f18fd38e672a8fa89c5f35dc63449f993f22f726bbc59118f5290e1448e8b20ad27e663483cf18fa290c01c89f918f6384c7f14a439486317a672c9b513663d1a4fccbdd18d20f2c1e689f918be31d47ff8b1893f30ed44da89b307960f341e78c5f18ea31f429183810f6e35f4223844518e212c45c6811113f2117c1fb8f2f072d290e1e58c68947f04447134a33879e3f3a4fcc1110e52385402e8e2713f127f608890c30e5238544bc805d003e27e654980791383081462249b999ae31c240ec247229d1e2640080610f110ca609d80a306523c32378c0bb21da0fc420245d988061bc2264c20122410c5e8a8841a836b176426481b4861b0c5c186881d102e0c1440c481d862a0c2c40e40c9819226e4470866b120926e6334867d11d1032633c86770cc62392063c0c7019201f23d7c7af0f8126de29284d6891b01fc1aa807c890f123424383c6934f18947d5499f87b633924bcc11100b11b0636086d91cb503c673287a5000e03c24b0c58900e1256601c83db07551ab635681fc92770a34148814b022e040a496c3dd1c5d24a6047827e923b08ac068491b825e1cda034c13100d1246608e8fe88f6f148c7d44091812221ca3d8c1e9009d1e567c88e268a0f1da40d7c28b05223f9a0d3c2b7055606bc3ca822b03dd01c62838071034d03ce1e580f280e301c41478291003a00e401290c90f6e246476081cb0f2a3df43d8491983fe06bc4d247b7a1920adc15a82ab0572246c2cb89248f6325e44e04795851e0a2c27781ac80e31da43d8887300e20a3c148801d0072009414587948f6301c41478291003a00e401287690516021c3cac941126e264c277893f035a072c1e590c9121a1da4146828b05223f9c4a684b107ca1c4c38887150d761bec6df86e7008a253c00185a911e624c2038c28f0522007401c802521921da43ca806f010e01c44868941127600840e8818b04020114350869f0da21bec6bb8bab0f6225723cad0c9051e0a4400e8039004a1da41458795121a250449d802103a20f2c022869f1b7e1bec38a839d08123f9c4a6906707ca16144a78599094625740aa849b0c9225823cac8730ed1069e1478291003a009486487691252273c0d389b70042074402286a11cca06ac3ca41a7851e0a4400e803913fa43244948769034e07fc7be87959d1e25620d3c2b705560a3c14581a68a0f1da4147829100f2023c00e80390a0e24a44fe8795136e1f944ac801f102207fc519857d0b2628fc521825323451e561478291003a00e428389fd00f224a43b4808f00421e540ff881110e625623cac0790a0e24a40108195051e0a4400e803913fa1da40478067133e2562283c28f0522007401c8769011e01e42da82b7055624640ca891d01a2141c496802304161e5402d86b30d3207b43be85110f6d24b63b489191ade0a3c148801d007224b248ec9190ed235bc1478291003a00e448e892d928201e448685b5056e254c28181e320c2257248ec1ff12320a3c148801d0072009403c85b5056e008c02d86af1b7e140c830892d123a36044fc492d8046016c3578dbf0d561bec359869907960e7c3db89dd1c7224b23dbc7b7146d24663b48d6f051e0a4400e803900f226e40ff822b126e24647be89a693731da40d780d1137215f44d94ab7851a0a440a5811b02052696102820b1349267e8d48810834f07bc0d34999820204fa4c9c235035d25f61468291020601b46f447b189ea2ada3cec79d0f420c3c3d84979923a07444d347698ed2165c4c9497588063d624b8c30f1f79024e4b880930dd525c615582b905160a4409c90309267100c87941af851e0a2c27781ae922b082c0c58f7300b51da64ba8079122a0a3c1488769131a0f3425583e50e221bec831903912f91e8e1f28f7120c51da603c82ab057203b42db828d126602243f280670dca21bc6f4897103fe08b44b289990072062c4bc897d1c1a0bb41e587690f463ef421286990e320f92499c079122a24cc00f8de9007225f447e8f79133e016c10587a512e227844cc50fb9e821bf284dc4f520c3094c1f08ab69eb304e47ac5051807237a273ac0331bd11b962248e7485930b241afc3030dca0d7a413c827061e2072818c0ed0171409611c806a9fd3110c84d4fb581760b6405f4189841e0622730c03907b639827c0c1d7008d39868a9902b1cc1076e01c83db178a076c0f08f808c37100c70c813b087a3c1c1e38479099a187a17acd690422186c7d7410981460bd40844f819e2609ba7a1c26b1bed3cd61e38f23882e16bc7c04a2989a21402382c8fd011221bc03186eb07a60e243f28067206e07fc5148c0118462f7c3828b84945323f40448065021a40dc03186eb07a60e242bb8c13145200c278dcbff22222e0a514d11116f923f603c88fd14f201e42be8a7e91fb0e6403c88fd14523df42be85771862203c27790a49e0336fc51e4a29982e15cc51481e317ad3b761ef83c69c67)))) (q (q (q (ReplayFast.packedGroup 6 0x21c5ee4007800e014c63a87a318e2419c38887070df61c4c7328433095627e44da89b300b225e45ee810d022a2e3462880a30f4e317c205906319f611fc1cd8a930ab63f0405b8c7c8f4f1e8c638800700a631d483387131cca25e45c68bdd00720f6c0a5807d011e3aa4622400780a631d43d18c7120ce1c4437d87130e4226d44d9800100061b9c62f80070f4e2c6400f8a930512415c27584e507ee0ffc2dc8e8d022204545c68c510213113408447a78e261aec3d18c710de201ac11c8c5111e62e346e98bdc800f001c0298c750f4631c4219871313f23f4a0fac289076200cc7b28a4281fb07d407e47a3938200043d18b8d00a631d425589f9136a377c3d38b1907ca2f743898e6500b2016c08781ff18a2246c19d83b318f601e48058c448f4f377c37587a7010a0eca3d3c1390f4d1016214840493832f740298c75095627e448d8c5f1373449c1f2491b9bbe0f6c3d18b8d00a631d425589f9136a26cc70c812f1bf63bac58c8c7b07ca23f607887128f4f0f6c0328089188a26d44d98ddf1c323bac6bb43298146048c2018f2902530ca409447a38f4e31ec2c88c450f4601e454947a38f4e31ec2c68c7f0aee31f401f87a307b2110c05181231e6e3c2c31488fc8f4f110c3d387a3070231f42c08c7f0c4a23f620190ce8f472a4c0298c75095627e43d18c5e8f4f110c03c8c450b0a31f43bcc52307c20f1a3b9c6251d5d1d761cb806b0a8211e239bc08f04a639ba029c053029e31140478bdc8e4b0e4c1c885cf099a13ca2e5c3dd0ad5053e0a78e2e8833023c382414f98d2053c732871313f20f940a78e650e2627e4258901118e231fc5ee862512350cb6224906a829f2f740a784191632007c549832d18e2172c02980971381106620c806b0de304ac5ee441997ba0cb463881ff0b96106458c432d829e014c4da89b3087a0cb40ff87251632007c54984031bbe3864795804b09ca40bc378472584621edc6348c450b0a31f2196c43d029e014c4da89b31f2e2c6400f8a930806377c70c8f2b00961394378810d0276017403c8dae829f053c638832d163204e439b86250e491cde39b87259f2e31fc63482311fb50cb60a78c7100b22f74086832d1b9e18c4628414f8e4a2c640a780588e4b2f7420cc08700a504667bd83c680a731a420c8b1900a62a4c00f811918fa26d44d9857718f61c943898e651c4e016c08691ad0e3a2e344bc89b88e4b046463e84191632014c549801f0aee31ec4fc858507ca160462284a318fe1c946288f09235a2e3402d91550d56091c2aa86fb06c2403c62f40538832014c63483b118be046463e817f11fa1614622405380a6377c638405382320e4c0298c5f18d21d7463e89f909620f9438989db08722e343acc02d21e9014e1eb80330756380402945cb829e017220ccb3f0dd631c4032811f171a019c0ff810d023231f420c803918be0e2421c8c5113f2147c17685338d821c3a20cc3df00ce07fc032811f171a04343758c7118a2046463e901900fe0504123851f05da3f3473b411997ba0464638839d887a38aa196c10f1eb1046608c81331632053e7b08bdc82670434032411998d204cc58c8119188a053c4378c7a829f04cc58c8119188a0f74297858d18fe1bac638814f00ce08b47d98d9c829f019c258822d18a218543df84bd17b904ce0a78b8d083231c40998c7b065a0e7435589f90a3a44cc71d4419823231140998c7b18d20e743558d690d661a640a78b8d07ba084c2c68c7f0c9212e4704814122ee4564628439d8e4e31ea196cc6918be04cc63d87270712046462289f90d56399437d871307ca16342518c7f0a3a1adc218814908120e740128fb8829f04cc0a742fb82ba12720a7cc7b18d2163463f814f17b904ce29181330a860f7467241338232311430582fb045e3144099862b0c42170c6388c7f065a2e346d082ed13fa19dc3d3432d82323c2462241338a4604cc6be8b8c82670bec08c8c45045e3144099852307ba0bb43db8fb30c6a192402e856d0d56091c20c42fb8c1604cc29183dd136a26cc750876d0b960f1c6be87b71f6639545c68c710c6a31fc4fe832d0cfa1e3a099c52303fe3eac305813318fe46b43188c711afa396c5c641338c4e46b208cc3dd136a26cc5ee813318e20bec58c8f611cc63d2c5c684390232148c1e38f470a6601740ff85491caa182c72d8c7e8a67148c231c6b11b0a3b3208cc13318e23d2c5c6843902322f7417d8b191ec2398c3b9875904b627e463d821f00ba1db47aa86ab0d62091425186b71b0a118c30585330c1a1de463f85cf0c920dd40c388610d1d3d2e5ee813318e20bec58c8f610232096c7a54e6397ba04cc63882fb1632398c7b0c1111eb33e2c5c64e6385f62c6408c825b1cc62e347a5cd7d0a4608fc102876c9cc70fdc17d8b1907ba398c355805d043e31ec1cb852319cb33941e34e63826631c421c81190eb20f744fc89b513661adc28c83c71d123d1c71742fb80ca04665ee811905f536766ce8d6d072d396e25989fc9bcb12f4731411980ae0464218810d17ba096c102805d0d56379472d812d0475396e08c813317ba26cc4da8e55088e0f147d585450b9604b431a4e55888a111c1e283dd0c923eac2a285670c423d2a6f2c9f918f608fc28e875b8eb61ada08cc3dd17ba379408c8b191caa31a208cc25b0232) (ReplayFast.packedGroup 6 0x35ee4da8efa93d316242c9802f13d233dc2918649088a111c7a38567072e150c27d8e2898a735ec62980309af700c46448d7b0b1200ba6bdc9bf137a35de3bc8441087e34867978e1888eb0f7423a4cf587ae11d229dcf7b0a760e5a23ac43d02723864201875d08ea1c2425c8fb30c65334e64083db1dd612ac0178ccf84263722663d1010b3533162f68d890b86150a660c08500cd06de0db801c997717fc32844659fe6119259dccb318822cec5474cb3996632b40e88ad09967074c0eb8a9e9953101c1cb4c9d899e064a463c8c70606238a625c5b30b5a113a5fac0211c692e7e01782ed170921fe28e80e987a203a243ec1930b6616b426a916c8b7f144443f435f8a2e143c289887c85a70b4c2df835e874b363c00e83a501aa106a598c13720492aa66cd8e4b0146113478549d59e8e3a8a394cca90e52333c65d8cc513aa32cc09c8403087a1d724eac9d515522cc466049d58e5202144ea4b3197ea1c546df87130d7633143948b31046e312c11c89e9199e32ec6c0800911e633d45cf4bf5998a27543948b3100c208e411b8fcf189627a43948ccf19760f2c1e78c9d198e1d4486a8cf5155233040f58d9b173e075c08982ed0fe52cc6394806b02562fd24ebcf471f392756394887317e914f67a3853d078d1ca66698cb316622fd46608ca9198a333c65d89d513ae1ca41cb8f4719ee15f46634cf78a463e9a394cccf19763e2c5cf843902220fdc258845f0e52385451f817f1551334e6548cc5199e32ec65487b719a533164f28cc499cb399488f4ccf999e33923a8c0850ea1338e072808b1d2d337e0a58dfe999f337c5548ccf193a0ec48448bf499bf32a46678c9d07b600e41e68ce3196611f44ea89d709823f3c3898bf51cca28fc7138b9f021a04540518eed029627a400e814d19be06fc7054cf19e5e0e4a671ccc11952333c64e8ce31e562aa2671cce316622fd44ea89d7003e1cac5cf88ff0e26399402c810f13d2335c2c48cc4991f028c64781230b3533b64ed871299d70f047754ce98472018482480c0999f333c672cb3119c73a3c5fa4ccf999e32a266fc0a30302371473f4ccf87a212ac5fa8c751552333c669ccc70afa3302667c9d513ae45348228c4a999b38fc7d44c8b84ae3582643ce7707c70f8c0fb4c7f86ae3b1245bc66b120d0c861908313116d31f623e8d4498d336a46d348bb860a0c7418a88ba98bf0abc16080ec98a73224622c57d1919300601c8361226a02625e1c0211af501561d8803300a92a265448ba783a22cee0ec800695132ac40e98a889567083c62f46658cce1992557c59121f1290e2c890de9427164487149e58b2243824cfcbc5133d276e1c489da93c7080481d49b789ce26da4dac4451e0d1d4686487509303022c858489387be43021f8c0d31369033e06783f08fc31da44c0473380e2284a31dc12d19a50bc614382f0834b17fc1e3404183a2007c0d58d670d5e002c020402f806230040178e8f167500be0d28ab30c76338c39980f3079a00bc82c8ba6805f00bc3f08c8b1007052c0478d828fc3096c0d28ab30c76338c39980f3079a3f3c3898e6518be37e20d2c1a5005d1cce01787331566069601983b11c3a025c0d24733805e1ccc7ff8b3a8e6718ec671802f18d2389c73287131f9e0f3c67b80391c26069231dc63b073a03ca31dc3cd09560f943898e650c762cec255802f08fa3114559801f00b61ccc0478c5e8e6718ec59d802f08fa1ccc6228ab3003e016c01c83db0e0e0f341b08d83211e05045d3843b0902102470c83af1aba3ee462f4733879a1c44449463b8e660696645859719e100be0178b3b1d1e3002017cc01005e333c1e58389034a338c2ec8ab309620f943898c7b1cca1aec5d381f380b2017421c80030dda07cc07d41a5805e333c0d28ab30bb3007c7bc8e26834b04bc017863b1cca016402e802318a638640728403018206942ec8c5e8c77333c1e5871307ca12ac0bf80f2805f27944f18aaf1566200c08687e122924674794863b1c32100c7868d21017e0d440178f0490072abc559810d18fa2f0c072840301ea030466f90ed19e20b6c521880298fb2abc5598c7b805a022c8494aaf999e0f2c6008aaf0e56338c7e78f8b0e22443c0794aaf98022f0c2018cdf18ea03ca3f0c0a32291025604a8aae829319240a483dd0fc131d61e8802b137312ac4dc4c718d46383c6b146578712195a634d19d1f162f0a62fc213040a322a628cff308bd290e25f91a081e703cc03c8a42988b022c7434bfd804240325eec2371f2d26de0c784fb136d03ce5fe80f3011e290e5218c86971b189485c8772963304ac3444aaf82563a62079ca43190e2c64079803103fe33a45578b379f7200e477a4aaf8afa33b2079cb1914862abc5c68b37190e00c400f80f319da15f467440f38062016c35586fb0a463ee412983e1004a00e40798ccc971b290c643886f163300c4675858919d12a4e7dc86a31f35290e018859719d127f62d984f287870f0c2a149f989de3afa4e0cd890b8e0e5a4dac48b1d7126ce072812d02f9246e21990fa877f04541df490b8c7a11fa3efc5e711410fa61f487de8f4f123412c46f18cf21bc23d1c6630cd6197c47346f18cea242a332c65d0cca238a2adc2b90b6e105a198c4030661001e0038c6880a7157c0e28a28800f001c58c86f100ca)) (q (ReplayFast.packedGroup 6 0x45447787f70bf646348c181ff007e1da405181090eae3cbc1ff844b07220fd41d9840f0a091d5e01f876907260e5c1fb840707fe33242a4860b07660f6c787845c8bf71da400f84b11b920f943898e651c4e28fc47787f7021a1c546df81ff08a2015c492888d1d7613bc20383ff01461d5c66491450a9216e42fd8c82924b1da400f84b11b920f943898e651c4e28fc47787f70e2a36fc0ff90cd0542036402381cb09de06c23fbc1ff08a2015c3fb896915fa3aec277840707fe4134664818f0a9218742dc48ef8962007c6e484570ed212c400f8dc907ca1c546df87131cca389c51f88ef014604340ff84510426266c8ce8109147a4234607840707fe00e4486d1450b7123ee1ff80ba91df084c5c240e3821a3aec3b483cf07961c744b48b7b170e101c1ff89b701c61de23d4c2051b91053e25887a9029e2f423d4c4b10f5223bc00f84b1041637241e688f197da165c61448ef803e23bc1f28dc90e26085c1108e6500ea28fc8118b7691df015c01f809907960f3c01f81eb11de2fcc5f38bef0ef2360c0eb84890f0d23be1e583cf03a2165c3c38c33181a1de442cc4891b05053e00f82051b920f345ed8597029d1ea6387871ba20e2fc2387c5970b2230c213ec07f006a09f4779919e8bef19fc2fb42e185c217c21aac35521d1035606a88fa8dab32ec6d885468b6b001402f45b184063eb22d5c06721e201922adc0bb017a0a8409f43bd88160ef41db84ab0ab6169639785508ab7102c1db8701237d143e256871a8a0f146c07442b58c16400a148c12d066d079e28f83d30e1d068e73a89ee8127271403c8093138a0adc15a82ab057228344928015003e1da40478071056e37a401282130aee370c51b81cb0b1a094c7028a3b050103be21984a7200502563058e1a812727142da85b1056e0ad41558093012a094c077808f1ece0d8428185690caa0df439b827f03da068c40740ef84a61da40f389ef01de0d820f3c3e104a616d415b83990a06079c15c82ab01da16dc70685a50be603bc0408291091f0ecc1b142918ad614642b4848f130e03a44c641e78ed2247a04ac9c503ce1da450d87050129079e04989c5011e21640f3852f00e2247c4f78a1b140a427c14589db0df9079e4e2808f10b2024c3998589140a079c145c7a9086628220f3c91f13de079c50d4093938a024c82885b7057238343f687e08127024c077c08f0fc1025682889ee81270254049896113dd025615c803907b63ee42d540938ab6024c4b08a08812716d415b83990a06169415585f308160ecc477850f11e1005600a89470e8241444f7808910ae1c143f2886f00ca07fc1168a1b135a1ccc08680310a1a062c0a0903712d60bb47de86d50d7a39dc0498a04802b1da43a0801500e21da44a080391c2615dc4ae40158ed202546f48025139624dc283894d002a24ec498401580f224340108769011e0f2c1c4807105160a4421c820d0a3a062c00a870f0d6e37f436c871f048e3ef484182ed01de253c49f84a7025a3a0422f49cb9d1e1da204ac0710ed202542c4895291d71e8c37888ea938b272c4ea89cf0b1227124eac52f13a9216615c803907b63ff42d548578112019a146c28d0516215c187885893ab01c44e24131826201923d4c28d052210c421c8ff712d51e7e3cf83030f5121c627589d4907b20f4400c205041631023fbc20b2131116e636820b16a911661038c6888af084c8c3407b86960d2403d445588ae116c22c84550fed115e438887908ae200222dc45b0ff132068258af898a708146344c459706311461042c3858642da622c111160d30ee5248b2b03ae2c3241ecb2704022c52410c4b3094a2d9a406c03700f901ee016807a8627208441e831310192f962558de69723063c2dc4b2194ca293c0878aac90db01d408a811315dd116e436845b10f12a6600f89bf841e45524dec34b02c524d601e83d9220520ee337883a92132bcc59c811316b122068a48b0890571c1453b481f821e04545e048099012207c189882a82ef05dc01848418bba177c345483b907a198c4204835906a19cc32f8836906b20f433b88348ffb20ec28b850f0ff920ee3ff8511107519760258d5e8b7f197443d435f86be22042df8908913715dc6a4488d926a262408a897a85af007c6e442d3806e093403d41bb9e0a3af20dbc1bb036d01d603a8be510e600c416b80f317ca22346428ddf1c3204bc1698a991642007c4df89bd079a31d466948959f6e0eba446c2d701e6129459082d31532007c5f2807500620f3463a83e519021c4c7328979200a2e4216bc03117ca01d416b8ffd1ed10b5e1698a9917ca3e2c5c8839d190a01d4439905916410b4e5f2817f05a626045f242d380620b4c6448be5137e26f48a68c4485a736746298b21006230ec0798be500ea26fc4de83b119023224205857d191a383c1f080b71bfe337c16e82e505ae082c11d8d9b1e4222ac446889b112a179c1694d9d805a2f9403a8e1c98a702445f249e98a560f1a1a7c0231b9101d603a808b17c901d66ce8b21153200c46298c850962007c4df89bd00ea389c7328f790e26320483383e507b603cc1e78c8d13d2322203acd9d16422a640188c53190a026408681111722052c7c58e7f00ea03cc63a8c811bee0d3c554479589621e52320c4390c82430a6d0c4b30c1a430a6cec08717c9) (ReplayFast.packedGroup 6 0x110e221838094771cfc3894a378b261ca2504c439200527564c586f70acd22c61ee85668d0f1a1c17048af916222bc33188ac916319a433b88b0939f25041c942e390b63b0c0d641b985c606e2217cda3085610bc45349cb97d6268e2588be89343084c60c42fb88920f7c17d464d800e08ac69a462f81a618ba238c5410c990cae2388d6c84e70b74139837e85ab0b54195837e807700ec1d7499d9dfe020a4c7c5e1038a0b124c5c567038a15b24b1c5230acd1cd60428b3e88b3116462987351635244e29183e111ea10a43bc44238846298a1aac627054208d481041b983720d52488ce191b2a225c6f543fd9c320ff4278447b88823ecc23c4423813e108c532811514c211ec488822f046a297c52e802303561acc365869913c629b448986270b3229ba489c5230a8607fc26c8ef103a629a2488c47b0846299408a8a61021a262c489891112c618743138f2f14de0ffc0528599072202fc52f8299133e0eca4b1c98b09de29740118911133a0e444c780a5017e0a641d984b1133e26d452f821712c526764c583ff131f244c27589111992151a4c5c98b0a9526360aa81809317189c537898b0c4e0344536858114dd192e30e862d1d7613bc1ff8b9111e111ee535858914d1108e0868a6908461624535442394d2165c52f89131222263453784bf06fa1dcc5c68f83084618941e083c5087a110421484cb08f6192c2b5826b030d26362c98a689317166452f498789560d3a23bc4bf08ed192e25f869108f6192a4b5d05707f61004144803307620f0422083a71cea3d942dc496986ea37924b3ce6512cb1c4c47f49638b2e37241e68bc6874f178c2f083a690eb21d48424041842e0102494c253125119c648289070ce223924b0c4fb21f9253e2148e42865f0cbc05d4129880604a24a6c00b1bd925067a38cf691e308d48264233826e08ca034c08700d120fe092822d00d520ce15d82ad03dd201617b88048927124c80347f785fe0cda39fc7210dda3e7c230473b846201aa391c02b008a14445d546cd894e10cc82e46b7a33e0a0234bc14b022e3b7c78c8e7e8cf73b7c0a58117011e0f04673466d88ae320227ec203005d0ff605283fc88df103c1d743fd82760a841fe80be88db11b441f866d106511b6333867b106d10362468162813f027c5be43aba0c61c8c746403d807a13f41d5409f813e2ddc2cb8b8283fb0f840fe43e78796102c2558480829f1acc34c89e281c712c46e4409f813e01e452d409f96fa027c5c180e3170e27840a7409f813e038e5be857d1705027e5ba8b8701c62bb45be896912ca022442b83e104a621bc032822d06c22e1428e8b7916f60e241e5809f09b20e5c1fb81fd16fe18542588ca907fe3e3471f8f0e83fb11bc23684711c89027e5be80e315da02244378b85170e094c1b08b7b0796215c1168cf9004a07fc032809f02722dfa04fc38916f2062c28e802112c6259c30a85390d9a1cec0e681d51b161bec34b86b721ce07f47dd83e7068a103404f42b584623e5a071cb8316fa038c0a7c5891709038e15a8b7b16fa007c0a7805b0afa2e1c1ec86af1b7e1acc365805712d22594291873f09f627845ba8d8103ae002c0cc84d904a61de42a18ee11bee15b43058b7f01c612540778b80829f2df40a7857d170d053e5be87f7029d0ad65be80570afa3dbc66a8b87056a1fde109820f170a2de43cac52320e91d5e0118ee513b914d62b4856d09a3134428143f59b9a1e9215acaed056a084c8c542b595da2dfc4b287f681c72bb45bf80e300f236da0a7c0e316fd03de21c811109620e241f287131cca1c84376805d0a6a430a071c75707ea03dc1e688f107ea1d5c07b814f00ae00fc04c82b51d760fdc3ca811101c51d5e15a83f5079e0f341e48769215e30b44d187570f2a24fe1fb893b872e26d44384757821a044472b8b8681ef0ad44f080f6856b0ad407b46d78c2a400a15ac2b50dae0fd41e583cf079a07fc3b48213041e08144cd8c2b186e303c5f8802f03b607241298df71ff63c4a36bc0f707ea0f2c1e783cd003e11443b4805b0e1e1acc35586991ad216242c9899b185630dc6078bf11872076c0e482531bee05740af918b170a0da48cc9167173d0ad607b83f507960f3c1e6801f0962114402b8769186230a46198c0d132e1e9438786b117de36140ed81c904a616346fb8c3502ba057c62283690dae459c5ff40f787ea0f241e683cf0796053c3ab82b501ee24c66078589181903de1fa83cd079e0f2c0a783c90eae0ad422880f7186e24962c48c3281ef0f3407b8c2b11df162461440f7803e016c3558d690d661a6412d83cf076a015c1298df7028205744778c31000e26444ca8c451706439c8cc86b901ee0bbc0ea81cd013a1b72477c58923162e1435c888d83ae2f7a15ac01f00b61abc6df86b30d320fd40a7825b079e0edc15a852317c226844ce818b1d22223461942b589620fd400f814f07960f341e483b50ed20f1c4778c0b12fe0ad2477c7690962007c1fa83b5079a053c02d83c9076e0f3c3598699078e1abc6df825b178a0ad45ed898f131630a40c58e91111b075c6c081fd008e009c014834501ba1b7215ac449088a114402b8f47232e150c57e82b48eaf115c1058bdb17c22f5429182530ada37dc2fdc495078d0fd600f84b10ed20f946e487131cca1c847138a3f021a))) (q (q (ReplayFast.packedGroup 6 0x32461a414983da0f842a78f3f0f66019c3518769013e052411e872312fe26244cd897b07120f2c8724723805a3d6c7924149813e07b42a78e47048e05940a087b300ca043403381ff0a5e1c8c5f5807502921fae176818b190d1c8e3d981ed0a9e019c0ff8065021a05940a08e47048e027c3f5877908621c8c48082ed1cee1afc34c81f7031624c62cb80069203165c5ff472397f62f64176818b0e45153e062854e90231de421f84410f611ece06280850a9d1ec6797880e8a9f153c5394127824e0f8479f802d02ca1a8c3f587b702c60ac406387b08e7b05943bc810100c91c8e71b81f68a9f165c53f42fd8c0e0bf2270c01121c910de3758a7a83db2bfc2c2857d17dd077e44b83e107260e44274894e83ab13d43d941cd89b22fd20dac51f08720bb436081e682932fc43f58bd0818b077c01583cb0a9e1c8c01081490b1210dc0da8b0704463e9476086b30d561abc0e681d50d321bec6df8fbb008603144c8899504b624c20dac1df0e4605242c484371866265c0ca854f007e1da4044850d19f2094c35180350b1a30d40da8a9318420a040938d9703da0b9487b8162836b162442b822d17fe0224032810d13220f2c1c48f1b107e06d48338c28886f077c382854e886b17848b141b5841a008401583cb07121c4c38887151e821cf437d8dbf086a10dc2708bab036a01120a4c723032a077c0a4890102921c8c0ca854f03be00ac6298a3b1022418427a8bab0dfa1c0c73286a91bf236048524a3b960e2c2c4ee90610d3e13d48a1427d804209f2480cb09186219b466a481198661cee1058cd484fb082c408414984fa1c8c2a781df07961bfc6188c2313ba078c34f8dbf186e1bec38a859317563eec1f29067187213d420484a3029230aa391c72303be28ec2c48fa3160d1c8e51d873b0a9e077c01f87231d6a2c246188cd503fe3dbc08683cb041e00bc57c83e50b26128c61c89010c520dcc16d833c95f3083c01781ff021a3c0438a472394761cec2a781df079600fc5e98af913c22c24611801f0e463f3a57cc03f0e762be45e9ceb518612be62be8bf7186d28ee39d8f390a9d1c8e38887150df636fc39149739d3e128239dc54f03be001c39d8af919aa40742be8be119aa07fc7b785230b262f8c4d3832117b204545e9473b800e153c0ef83cb07122fcc60589730ed208c4750873b128204345ed8bd514762f62605c58917bd2fce2be8be09227162458344ed89da139c489427d9f1e153a114c22904a602241f0827c947710cc83384a71475153e2a78bf30e35302621e8f9897e716442a785971861153e60581df0a9e30240158bef13ba078c34f8bf30df61edc3738bec9817077c6048bc30d3e1bec2a785970b0a2bfc3db906318512f760b48bd097ab2f744b9875d9bbe100c09c8e1919d61d72498c18b041a14746b990e68a9f153c38d870f0a9f077c2a78bd5181624c457d80210796272c8214bd583be153c6058bd515f62f4400f83cb13963f3c7bc8dc90e2a389c0ff8dbf021a045451e807497ab00fc2cb8bd498172c0c5f588b1803e0814408454f83be153c2918c090aaa302c5f789dd0d3e36fc37d87150b262eac833872909ea22c45f64c0b9786165c34f8dbf0df61c542cc8bab20ce30d427a8c29116319244584c099812165c01f8eb517a1302601f8bd492630f2c605455597d6165c610454f83be30241e58931181a16147e787130e221b4437d8bab166215542a78d8d00e930361e58bf3181741945e14c09807e2fdc2be8bd497ef3ad45f04bd59d6a001a57fcbf312e3165c6194931984a16145f541df981a31a46058c0912622f5460681d703be320c01f852320ea2fdc4b88aff04423b040058c811acd302e4988bd5181a075c0ef8c8312fe1da46088aff0b12303c12983e10ef232147af81ff1bf23b0473280250e26020c8338495181532167508fab04a60f84830877912823ecc37b8f2f05820abc15d844b172130466068c6912e31bfc641469b8d36419a35ac1150d691cf628e818b0e7a1b1c368819b8a7225c40cd41df83be3042641cbe70b2e3032640c4d9101d24c64988be7190200fc75a4c818b22303a634c589181d24c66298c1113c224c2629c70503bd20ae03c882b15051d2e08b8e7e837b06f437b4739894614bc038862509ca13ac42084291ca5173e29283c68a17173c73344f9a25232da098c08702610a9e67e84a519fd071e3a587390a160a9c27c41c18382071c00e4c45910a069432a4b9182c626725c3c64911392e166e8809e970715cc2be8ca497030ec41c14b7f974e32d40ec81d718852df61ba869496f709c434649ad896e12cc63245d580e226b22dece170061049609290248a1716f428585d496f331541048b1c96ef083c03a4b7594de328c5578d3494df290c5098cbc8fb700bc1f487db1fc9177e2ee85df0d19127670680d309390bd608982f485730ae453748f7840644da23bc13508ed0c86117904683cf0e240f3431d863a0c82378c66b0de120fe41f8f308d0f170c343449387de124a01ec3d900791d5647b87548c370f5c30d4b3f81ce44c2576cd691efd0bd66c582f4803300dc00c4a6f8562459248cc21322f1029e48c80a694c30d44041416d80fe05b40414a5fa18a118252ec2ed001d296e84a8ef093d3165c2c58d3c904f0f7c22389e89047209c18183191045) (ReplayFast.packedGroup 6 0x165c011817f195620040b8437b8e46013c1cc837b00ce1ed4011820b079637240b885930e7201e47b38ade8e731ce44bf47b58732019c2c9857d004628bc0ff822110821ed409a8b8c945f0e640b88079011e2bac56e8f510fda36ec7bb484180f22ad23dac0790afa2baa1bdc723009e0e643da80670b1201c42cb85930e5218944bf84bf09d61394420842908e60fec79786430d161a441bd85f28f6b1c8c02785970afa164c55387290732019c1cc808b02fe32e4255840b0f691c8e3918a2f0732019c25b804e945f013c2be858900f22b9a391c04f0b2e162465785930e520e64033804f0b12165c3918cc3004629ec88e845902e232da391c04f0b2e2e0a202c4eb09ca101225bce13004a1c8a053c3591915013e53d83cb0732013c0538067096e28bc5ac8fcf1f162bcc21c8ced15d128be51784b695d33d9c5b544b7896e029c53d8c7516c12b6e25d812f1473023c7c24a2f87322faa493c441078d12de02780a714f601e452940e380f22a42053c0070416029c027802301c63df4583419f8046067a19dccf314720cea053ca7f0416008c1e58dc9014e013c1cc8f7d0946096c04984ab096e01e4047892715b22b941ef81550fda3ddc83c836a814f082c0278f7d0416008c02d86ab07963724251838900f2249c5708577014e2b8c5348f6721462b624a9c403161d199e31e8f5e84fb3a845f18542818b35240bf84a71aa1013e53d86671656199c0278cbf000e0e64033866704fa008c1e58cad018a12c41f28cb50e2639947c58979173509f6333839912a609f45f58c4284fb199c517827d1545254e517866712a631d45434a2f8cce28bc1cc806702fe32d2517c00712a7008c10581708ee704bc3b947bb8c2e1a32333c5850cce001c10b8023009e0f2c1cc87bb1a9205c46e48d51094610f46ca80668f77085c01180e28ccf013c2c286668f6b12fc31287b520aa105421f84728ccf29ec5b540c5877a0f2c25883e50e220e24829404f809e199c1f089c5000e008c06289cd0f7632f429187b7078e32d4220843f02e23cbc0ff822122fe01d23ddc0230732088c0b889e5196a447403340c5800e008c1e580c519591ee653d84591ef91eae1cc8c75147e019c6218f8b1711199e02783cb0732001c01181ab042e399438986670f5643240b890110b22019c0bf8a2f1a9e354c29187358e6a1de23d5c1ab1cca1c4c10b826900460f2c1cc8171202216440338afb15d22b6a333c007042e09a401183cb0732199c0b88dc90962019c0bf8d408ccf0f2c6e484b115a105c61e5864a809f29ec595839900ce29ec00383e117862d640278b610fda05fc2048bed14a5013e53d83e117862d644a98957073211f420584ab17da294c0168dff011602dc0a98f2101d61ed402784bf02e21fa45b68c450f561ee433387ba978729ec1e584b107ca1c4438a87071b7e2f0c529817f1bfe2d840a08f5697db0f2c5e18e9d1f75242e204890a8f53007c3d44beb873a019a5f1c63104752f763738b6297ab04548c94bd38a4624b25d5c7130e2a39946df8df904c637b25c2c3b303bd2dce0a083e6966f021c098906c960f01e456849b9879626e257fc57d18861edc6244afb8f6e2b6257cc74100cd29fe1cc80668d431a843638bf487e70fcc00e4a7b8732272a53bc589188d29ce4a0880e94e3165c2c48cae948f382c434d12d10d128ee8139066945b111c1e341b5822606d24e5ce8f00cd266e1ef8a2c846f148c11b8ea4932f161465e499580f22b524c8c7b714a926267bb8b7292ff148c76d4127810a049a4bdc43d1db925de2c890dc929f094c21a4917872e32a473949158462022459b490d96d6161459549018d421b1c415cc811de11ece3138523193a150a3cbc3dd11ea35fc1e347598b32352a062c4b12085019e03380c514ee01e40f6cc8300cf07b403c80668aab083c02e434f845e18747d5419f8416038e1e580e280cf031453f8067148e07b40cf875914e216245408023122e0f2c3b48c8503fe0d3c6e487b70aa91d664f0858915011c8e01183cb1229192e2558dc88aab12ac53e419f833e07b21a7c3cb14e20d3c53d43bb9f66113a195c489092a1a4a0f6c55517de07b42c48bf083db155419581ed0c962f745f7858907762fc473287b70e2623fc5f6464b8aaa0314539802d03da0cac1e5838900ce1da44e58beb07ca1c4c732872107762f443258bf101ee027c0518213205e38b2325cbeb12ee1de475d843107ee0fb4203845f170a028c226890c8aab07b4195864b0aaa1c3c3bc85231d7613bc23585428aab192c102870f0b2e15543bc85231d7610c475283f7096208d47aa811517fd192e391864a8e6b10fc2208f2f1db51c8e1f087691c321c3c2cb877909ca13ac4cb843f05a1192e10283cb0b2e1554003834f89620d3a2a7c111013d053e0a781aa886f08d43258548809b228402687968657019c583859715f508f66178c26833f0314415419d847615120a4d0691f7904ce2c48a7e80cf03140338079011210dc062806700f20224415886f1502143453b813300c629d2099c51d07960e248728615013e057453e8433094e33ec38f813308c1019e3d986eb0a9e1cd40f683e10a9e3cfc0168e4702ca1ecc033806502921d6439e810101fe08f41e38561003a06742958053033e013c1cb8e252082130c195835f0d1a)) (q (ReplayFast.packedGroup 6 0x17406280e3009e0e6475a8205154909e60478a2b01c6013c2be8cd51a9a07fc13c490fa0ca28f2420c1c3133917662ec80e288cb2a7c2cb8ad0818b01e4062846514fe27140278589139a453450947278e4e038a3d5c2a1025a02e2232c591018b01e423280c50afa265a232c07908c906ee05081ba88cb013c0b480c501c6013c1cc8465108215f43d54465809e3aec20383ff07ee13bc0628071079615f42c28cad139a332425884650a85243608a80748f5732b408881150f56019a420c585018b01e403880c5009e0e644868cc313a22102486c90d00e20314521490d80e20314038804f0732165c51a8841a29a019a412c1091f2a4232062c04f02d2013c07183cb018a210465889d309620f943898e65086e01d42aac1150aa910de75d840707fe3324277843688cb182c23240c5809e3aec1fb80e307322104412820500ce031463d8ba8818b01742cb8e151a9203146f04825809e13bc1cc882500cd23c6016808b0f4f1e9c03f4841809e210429184ef07c223c447a889c91e3148c2a1489d9d76101c01683e10a4613bc7d986351f2a1d3c0c791451d4a3d6c05881ac908320040274825825a23c415080e51bb111b623688249003148c11a8ea48f5f165c51b47ab973601d407290cc825304a477c4739880610a47b683c687fb100c23d83fc8c9f0fdc6c345718c9e15c2071c7390f5e1eac071839900ce29ec2c48f6716c11ce607187ab0732019c39c89b88f73164c52c47af8f56038c1cc8067009e24743d5825b0126013c071839900ce29ec4ad808f04a6384c70286a31c1e00d46ee919f1dc51eae3d5804f073200fc1d98ed714f61ebc86d8399009e00fc1d98ed70b221ebe53d90d68f5729ec071839900ce013c3d58591138a1eba3d5c0e30732019c0278a7b00e21eac3d7c93d229a29223d5c0e30732019c0278a7b00e21eac76b83b30b2e255c8a647ab94aa256c8a647358b2e2c9a1b3c44d1dbd038e1cc80670e6a1eac0718a7b12be25741cc8367011e31d45b287ed21063d44067824f03860ddc56d40e38f56038c53d873516de0e640338b5d079612c41f287110df61c4c53d838906ce418c5b2851d1f163dac57b47ab81c629ec39a897716dd1e1621c911a8e7716245b5473581c629ec2be8e30896f15f4537446787f63aea1bdc43d0231078e2938a2c833f149487e40e381c600fc0b8c96f009d038e071817100f229ec486417194f6294a071ca7b0e7601e41bd404f94f6013c071819f02e2162458d417194f6038c0cf8939126e013c0b88b15096e2c7429185930e6a2c7a0b8ca7b01c6067c49c89370732078c2338b1702e200fc539469f8b262c7a233d0670e221bec8318170871f165c58641e3833e038c0278a7b0afa2c720cfc171009e0f2c4ee869f0df63eec204900f09ea36fc38a85890056038c53d819f1f9e164c0f1906117ba2d6c6048b7083c7013c0b889dd1b7e1c542c9803f07320ecc1e58fcf0d3e1bec831819f1f76102480784f50b12075c01580e314f607ac3c2809903c62f743f68b5a83c7078c29183e10ace165c5c341e396ce1edc5af419f809e05c44ee83cb0d3e1bec6df87150b1201c40f180e314f62dbc4af90631f9e2d945ae843d07be0f1c7bd8593131105c623380790732019c3d58467071e0f2c25883e50e221c1c0b880e314f6067c1f0877902fe37fc2188b7316511eae53d804f01c60dea233c38f079612c41f287110df605c4297807101c629ec1cc890f08ce12dc52b87ab14e629423d5c3cb0816426c1cd4467809e29ec07183e78b2e292216ec3e1016e022c1568787188a0b9416e87ae871f0f9c1cc83b301c629ec0b88a4f121e14bc03887ab0ef22644220843f14a21054255840b11da119c797838e8f570f9c02780e30e7729ec2be8a5687cf05c403c80e3009e29ec1e583990afa165c2c98b27165e1ca429183e112fe1de47d489d508622ca444e863d095611fc6dc8c4e86f715f42cb8b2e86cf01e452b417181c629ec0b8836700f229521b3c589009d05c6071804f14f6067c2c48b2c81c7013c0718f6f021a33540ff801f0b2e15f40b8839906ce044403383e706f631d47bc873b01a2310a1bdc17101c6013c2be8f6f021a0d9c08883e70732019c00f85971ef20dec39dcf670f550dee0718171009e335463a837a87cf2e3c63a8e5718f10d9e071804f0b2e3dbc049810d073215f40b8836700ce0f9c39d8f670f6e310239dc0e30f720f9c1cc80e3009e05c42cb8f6f012615f408687b506cd0f9e1cc80e3009e05c466a85971ede024c2be810d06ce019c63a81ff188603441bdc21318ed0d9e1cc8c73189226ec63a806718f212ec047815507be28e4169836706ee358a071c17106f61cec0718399096e0f9c3dacf6700cd1cee1bd8171009e0f2c47f89b9081615f4389871100020f9c73286fb0f4a0e6c27a906100f22a5225bc57d009d0f9e03c8a9686f705c41bd819f150e05c41cc83e7188605fc03343e7879605c425883e50e221c1c1c483991e3a10cc62483e707c212da391c14b1f910dee0b8804f06f6067c5438c4115fe05c402783990afa23fc624871107c21de4383843107ce12de0a08dff00cd0dee0b8804f14ee067e2cb804e82e3013c39d819f009e0dec0b88723073212dc0334739804a384a391c57d132905c61bd804f0b2e2a7c1cc8067009e) (ReplayFast.packedGroup 6 0x1e464f427992f2027a00ac137009e0e640498015194601e40de4015826e024c1cc801504f206f640780e187c2094c7af852311ea1de48308941009a03840de86f7110a0b041578737172109e603c8015809e0a34018852f002a04dc1cc82791d6a2a7461f82210ead09e609b804f138e14bc00a809300ae0e6413c8ea1047645345f4428d826e024c1cc828d045e0342146c137012614bc00a804f138e0f8421b8c3f0046082c02d87570d562a743838be902fe37fc650814107a2102c2529070826f096c297804f0732005402b81370556001c0d586af0d6236fc6c2828d158e05c4352428d8ef210c4692852304f20e5c2a2854307ee08ec305862708ba12cc69c4095812a150a09bc52f002a0e64155828d0732013c297801505561de41f0805704b6148c13c83970a8a150c1f6823b0c4e3ecc09b82d484f34324016877909ca09e43aa83f285ab165460e42ab8a460f8447a8ed709de20041d9854321922272146c399009e081412d8ec9151a06ac35986cb151a008c0b8882a84f3148c1f08779219223d44ea86011e8e3ccc22742738b2a34aa11bc44f10fa0fca119c8011d4e3aea101c0a50146113a071cc4b078d013679983c6802b00540278b53009e3a3c60c401581c6013403c8015045608c40278399149a2d4458981d713ba008448041f3951201d2026c04d16621de474782370a460f840278399006209cc0f58171101e1394101874f11ea275430086491bc608cc2a081f3051a047c13c9036851b1504598839907c2148c4ea8de30ef21804272804f00623a3c2de844f0f1216dc0528755003a00dc37b856b00de1e0c184878083e70b54712837f03e603041558f9484671924300806b023e113c1ff8f48840700c429183e1070a02ac423854101c2218c1468202815702ac018417182e208cc563427396621de4747852307c200b46608e471c063cfc0428de904aa40dc16e88f51e4a07a413982b105ca0cac0b142dd96620f840168de91e7e0e64101c7790a460f8447a820313aa2504442404d846e013c1cc8b2516a22c4c02684530a460f841e3804f16a22c9458981d3128e252c1cc802d05ba08ec313854309ca27543aa8601003a029479742dd969a251c4a58b5709662c040bf84c105b901360278b5107320134229ca4d101e00ac5fe84d90d41013629183e1078e013c5a6894712960e640268e551f5615144ea8b4f1f661a0420584a51e5e0fbc454404d809e2d5c5a88eab0bda2c042f3804d13010d762f388ac846f08dc22940ab86ba2fa200cc18f003245140d680ab015a02c4434445387323ad402789471296453458043cb8b2a2d5a1b3c7fb0a261ffa13cc97d1e6507ce086806103e61e22119c171153a074c5464203872e150c2e68fb30c6907ce3bf830f0f0104de391817f089d038e07181ff002b013c1cc801481c707fc02780e303e611640358137005e329410a8c6a83e7038c02781f3046613f465241f381c6013c5a940e383fe013c0f980e3166200c41018209187d07ce2918ea482e32e9c65181d7187d03de5d38c3a81c7013c58982011649005600a885716a6034683080d10bc23212070c2bb0dee36ca062c5891135013e07180e11f4603141cc87990732013c03340f188f63bea027c0f7009e01c407880e11a8e09e4657404f80e203c407080e3009e0e642778ebb02d20ffc2038c751efa019c0ff8f9d1e9a224c51340f781c622c407040f181c20f2c071801f071207cc07180f1022a0444086807102e20e6407083cb00ce03140278eb5005e290c07b8227121d05c61c483cb01c6038400f817103e71764109851d0f4a372422986aa82e30e6407080e300ce013c0b889e10bb20454017822706e224a20b8c071073203841e580e300ce00ac062804f01e2044407b8bab1f9d03de75a89d101ee2e72078c5d901c303840628a4081c305c4070858907960f9439384b1160d038607881710e4e03842bb899481c303c43898e6502e203140718a7b07960e240708a7f0426016c02e80050d5903de76f83671dfa0fb4278880e81c303dc3938371009e089c071817107960e2409690bd234a17f40f980e105fd07ce047824f04fd03de07183cb02e21c9c062804f0e0a24bc49c80f714d903c63898e6502e203140718a7b07960e241cc80f104261e9402e80050d5a019a078c04f0e4e1c4c0b880c501c60f2c0f9892301e224e453241f38e4e1c4c0b880c507960e241cc80671ece38140a58a671e8105c606283990f321c9c06283cb03e61c4c1f2817109622b4a0f9c04f018a038c1e5838902e22b4c732892b03e629ac49c8555005d24e6051825b0126089c1508825228a13a47d841f38d76399408881f28e4f031439385890b222a8a393c0c512721c9c0b4804e8e4f031423283cb1fae1c9a49ccaa5123b165c57046ad8d5a108e211811116411ab60868edf0146052c218810305d614743564727923a1c9c1cc80c500ce1e640718591153e044428e842314763e2c55049378222108a393c727123b03140718a7f123a24e449b802f022a043c569872b084524de02780e3018a247449c8a7f14f624dc02d800102d2256c5908f8b13722b3a4adc0c501c6044408a84231f1626e4079493980ba24de1028b76923b01c406280e3009e0e6448e817112561e64569811108462094274880e82e303140b8491d81c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c1b08df7013205bc0b3814b03d62dfc5e381110ff108e61ec82531ebe37dc01c8e130a4617ec61440f7801a034406380f7047212c41468c01048e0b76105802300b60aa635986991d220edc6e4428d8b2e2a8211cc0391c2629f40f6c2531bee0f647af85230bf503de25880f681fb044421c86b881ef003406880c701ee07ac07e41a3848e049e011812681fb008c07e8247024f062c1058df91b9208e435940fd83ae0d846fb8c01013205bc0b3814b0ff204442cb8b9881ef075c01183d90a46094c7af8df706b20f1c2188495110a0c8407981150442400c760860b00163c9c2a1400d801a2d6400680d10e6a00e47098b02801b068c21984a7079a049c0f680d1018e14bc83387110e0e0a3416e90670e2a36fc38c86e10e261b4436386bb094e00841ec895112aa2cac07b81eb17fa011c0058009001a009c01480dd1faa03f412382010a42065c77881f704ce170419f82a909c503f621980391bee3bb480b8855028203f457942dd894e11f404c80f703d6130c3c3428d8072094c1468fb8834712c406380d103da049c0d18bc500720f6429780710a460b741e38b61088e3d1c86a8c0102aa0954705839713d63e5409684fb11f20ae424291191e290b761ec80c70a460f1c07b81eb069d068e1ec852304a615b46fb85fb16c1049e0f680d103ae068c1d383cd094e049c83380090e261c4438a86bb0e0e36fc7c08597018e07ac29183d9078e0d3c06c843307ce095412b852307b20f1c219847d0072103426983a51bae00741c18aef046e02844798fb30b4e01d416e8542881b0f644b1890b075d0f9e1b0828d851a37da1d3c4b10a4603441ec80c703da075c0d181eb078e0d3c1d38597104e14bc0388bc5128200e429183d9078e0e5c4f584071f2a16dc2f688f90e5212142f38876874f165c594434f8132360c3c384890985068e01c83d90a46094c70981a31bee15b41e3849516090b761c6812d227107b606381ed14a508e61db8e9483db031c0f68a5107ce429c3dc41ed81a2031c1f381b98866129c095c3cd0072094c7dc8df7051a1cbc38b88fe81a306e409580150a5e01c44fa80d11926059468489410b32019c68885b713d5034601180d10f6a3422068c4ab079a14bc0388dc701a104ae06381b9037a04ac0f684b10a5e01c400a852313f6325c68981ab128233743588baf1b0a3b2c86141ed8256031c0de85970a5e01c400a89c314e63252095c12b037106f62978071037906e600a8b47002a031c5258667002a2d0c0dc87b5168906e65a381a38866129c1e68253024e00948338fb91ac20b74388416592ce06aa09bc4a7208504ae25383cd2089049e34d8d80818f005403c81ed069e04dc0938f5d19821de40ff82390062031c3a88c58818f0f8479f8e4704aa01e41238165028204ac08681a3010a00b41d38bc51e4a031c24981b903d20b9420643a7975a1fac67e40c7805a01e41f086a3018e0fb21a7c3a707c2338c3f0834e874f07b400a89ef13e635dc00a81ed168201e46488c590046085c67e8c0713e627bc01683e101161c8c6ff80b700fe2eb40a08247022226fc02f80310d5604b46b491851f8107b6016807907c20054297807103da0e9c09b8f5d02ca391c79f80850ef204ac12a80070d021a821d3c01503da24c403c8c3d0a5e01c41f08ce3069d07b61d381ec8d032f1479280c7092606e40f482e507da103647c848903260074057841c874f0214439875100cd0d3e1d3834e87db103403e41ed83da14bc03883a707d90d3e29183c712d60d3c3bf43ed83da01e41f0852320ae0ec41e38b81007a0fb439342918c5a0cda0f6c07903da1e2400a807902fe14bc038868105221fec2cb8d0b13f610123fdcc9313861012148c02302fe14bc03884510522165c0d58e650e26419c6894291805a0f84045807f048e1a8c0bf80790a462e4c4e183c7137e02dc11b80751f66181c14c836f05211a0603c86808f131c8c1f085230f12019a3efcb510bce2d5a3c4c0331bd21e241e343a787b20ec41d389ce8f130a241d883a71e65142e26983ae8217042c3f1868c869f0f64019905705120ec42728e07007a0e9c1f5850b069e1c9a3bfc3d90066148c82b828907620f1c70383a707da3ccc6c78743082e04fc15885d28eab25fc68e444f889e2c441078c4c889f082c8d943ef846e113c1f78934871f0e3c003474d841630f410d8c4c8e7b08ec2a547279b3e1ab602a81e90562105a350c59718791a065a386678b2e2c8a063c02d091a0ac406381e919b517a6150812d01be17a232ac11715520caa2fec52307ba39541e345d984161f7a2dbc62712d115561ce840489fb10e40888fdc88bb152c7ce8f7483cb41f42a54015802a0e640f2825b012603863bc852301c2150c235839686ff044c57841278e9a049a0f2c4fd06fe0054045802d07c2383c3bc8dff02fe01fc22081510aaa43240f2845d131e19544b1455586fe005427e839901161a8c864817f080a260415981e889fb00543bc8441087e013c4c287e11a4113b62ca8bbe89071654699445d89da25fa229c23b134d1016072812f01ea100c70c841508090fce088864086ff290400a42d585aa0e5a195c14b0e950b76383828c85ab3ecc7ca428d87c205040398667090504de042873c802b0054027828d140a04dc64f839903790a360278015026e) (ReplayFast.packedGroup 6 0x189c3d985430a7a07dc74983ec84732c94100823884e721e4330887a847302640f68779164a2d444a58a4d128e0f6429181f7128216dc08089c1047107de5a8818b15e2252c4a28949169a251c5a78c4b094a040426c8bf50d8a1b2c3648d8b0d4e1b7c5fe802700520f2c02380dd0602196c1ba8273048e07dc13382ef1cd109ce01c901710aa098442f41ed96a2251c13a41e5801a2c940188215169a00e40f28af1022609cc04a80c70132059c0f6427395e200c464581a283db08ec3f741e5801a252c4a383d90a4601344f541cd8d96296a080c2d50a85025611d877c8083031c07081eb001a05c41058041158e2b0c04a8a630222040454e802300be1acc36582dd0b2a2b32080c00d0062031c5318a9d0a4616540f28acc812b031c00680e102e207ac1058041158e247c13a80c7001a04045614041818e03840f5800d02e2025402081cd04e607b213ec3d904f909ce64f833304e509f66fb8f5f02a631120f6c00d176a327c29180310b2a079469541cd801a03845028bc5018e07ac1ec8523009a09d44f5404184fa025406380e103d600340b88041039a0c04011805b0d661b2c14286e105e20b3419984ed0b2a288c0f643338046016c3578dbf0a46189c2a184d91ace0bee0058bfc85e31de45e285231802091c133859506b60bc45108bbf198a25042a18545066604441b342f18b6e189c324809910b21a42166c02300b61acc36582dd090507365ca81110046016c3588d850d5e36fc35986cb0a460b3465082dd0e52388430581cd0a850b76291862714b50b3608889c5178a148c4a085430c16190402340418046016c166800d006204543588d850ef210c41ec852304763eac2a28b350c161364230842b00810b360068b95138a00c4011805b0d62361429182cd19422f540f28728859b2f142918941033909f606380e1012a07ac0068171020209f413a428d80720d84776809884fb2adc3f042758a460f645e2804d0ef2150c31686271dce331411cc4fb06bd04063bc803907b200340638031022a040404c8eed04ae1952080c1011b0502563bc8431178a00340708523141a34946fc86b30d621b843658d8504722ee408882751a5a250404a839684eb00345dc81110046031c0b8852304ea296c30586271c4234e213ac00d1772031c0f581710a4600c45ea81e51a7108e6070800d194628345e28039018e07ac0b883d90a4633740268d2d13d6305c776824704ae099c1ad85430c4e41f463e84c11ea634e2080c1010ed507b610b8df90d661b2c011818b032e051610b8df90d5e36fc35986e101fa37b40248141028a050c01482cd1bee1a7412386f504ce16541a141e58e9e068e176823b1b362112070c0e1001a00e47098b0081c3003406380e10072384c53c40e184160034070800d07b2094c7af8df706b2418427d80391c263ee40f681d70046016c3578dbf1b02002c6b384d9034608bc0f241a38a4623d412d80930062431c1e38c451d42150c31082750cfe3b9c09f836681ef00e470940e18072384c60b40d184b6024c068400d802a03dc0d18007001a038435041bd9e5e148c13e40f7818e005407b81a3157a06f42cb8a9a837b068c00680e18a5e01c407041b981320fb207bc1a3002a03dc00689430a5e01c4063881081ef068c0068015037208e43bc852f00e206f407b859703fe1d344e1863110e906f621f84410a5e01c44fd8c971e5e06f211cc3cd00421e54227864a837b16643aa41b983460034063852f00e200543bc87b7088210fc4fb87b0834700340d181b881ef075c07b41b98ef210fc2208bc50a4609f429780711e5d03de07b84d912fe1eba0d1c52f00e2034207bcba31d8103461ec852311ea41843bc84fb087e0b442758ee0801b031c00a800d01a22a2c07b8931150d04ae175832a81ef2a3c0f681b91521034600680d1002a316c07b80391c262f6207bc9311881034600a800d01a22c4407b84a7086604ac1c740f7801a03441c78b17214e1a7c00340d181ee034400680150346317425383cd0f5230f20d1c0d1001a00544d4852f00e2250406880c7101d03de06880c70379034607b800d01a2129c21990670e261c447328707147e001c1e68039081a134c2cb8dd71711034600380d10f5e0f64324896309f62f1429780711282209c48b40d181a2001a07bc00d07b2094c6fb8f5f028218f407b84a70866068a07bc0391c2607b45ed40d18b2e310a006c0c7001a03dc068823904162b3c1e6898684732b4401184650472164c56b42398a4635f45328bd30642091c4df8aac81a3003427f80d083470f347c983e481a303dc068823903460a340eb800d01ee008c06883d9018e148c60082470b2e20f44e48df91d82062c16e86b30d561abc00480270052359c36586991b7e137c26d83c7032e07dc7c08d7d08620b345cb842b084a0e2c178428d8b2e32aa0d1c0c701a2003407b82391a823004123883d1bf21acc37081a309460a34154c75919590a36011864905f62f046598cad137e099c670835b0c4e1a420d1c2390346350211cc1ed0072384c60f4137879a04da07bc0f7094e0f34822800c81ef003406880c701ee08e41468ad91802091c2588023154606ac10b82a8851b0f6429182531ebe37dc2fd8ad8847312c4068800d01ee08e4063828d0347068c600428d81a2003407b82390346)) (q (ReplayFast.packedGroup 6 0x1b541b8808f059910de1078a5c885f3d0c6c14423978a2802206c20b17c10f9e84e843b17690c6e308831a876f0e9c1db83e719450bbe21782ee87df3aec75285f91d4d0f9e2c18d3687bb34a42548d308797130406443b78af6165465343a78b321ebc2c08cbe871f03841e3438b8b8e3aea1c2c6171f290ad615a87c10cc61ef21c0cbc5228d0dfe1f08c7086cf284c877435180ae108a1a7c3dd0ae10cfe03c88f086670c045bc43059b120c1213ac67504e90ade4c9843683db0adc0f642b987ae0ae2161d0c922990aae222870a840314ac100419f89ce067a119c3c50a7507b616082c281a3179441d400d81a207b411986250556003218ec0f30d9a00c218dc115200508ce0f6800d1d760f843bc8fb308d608ca18ccb3317420444665431581623fb2188c067180d0c2e0aa912a83db148c0f6854285e32c8c4868c9281733fb405c426584ca09f2177c8a50fa508f611e82ef05e23052182c5ef0fd206c2132c67304c908f611e8c1c85e312a460942ef985e12bc60f42dd86a2434a16ac2db0d190b363d6866b0f810ad633b86690f850aa62f9868c850b0a14154831b06221e82154c78d060e1e3a142c76f0eda0c143b840d181a207b6277800c812b07b404a42658cee19f4473425f84ca098412f87f484cb1fc4132881284fb09f4481867911c509f633a86730cde238213ac65f0ce62392139c823102e206c184881884cf220c2df887684730d646224201888e18220fbc15b191507ce2f190ac83db07b41858fea83db1e6c18a87a083cb079446388d083cb079418c830f1195079645c8309117d06f628a851310ed069e3ce879f06120c643cd41a39212207c5d2811119c1031e063803081a3003476c81a707b2148c47a89b70201031e8b7837f169901661b385170a2a20e200ac01511220c74460830b119901363d188eb0de219bc47440419fea407c70f401586b622ec448400d809a005402080c7001a27cc4f78810801b068c0268015008233f40268031002a010462c8209018e2ae468081d7001a1de448a81eb01a22eb417e811300b103460268015008200346e98c06818725d43ae4041801a0104055cbc520a21d72020c00d1662010202cc2ed01a1010602c8041007200346f48bc5009a031c0b881eb07023a3c2de80c3104e07b422281f301560e143c180610fe9030e01c838107b201340de84c30c023ecc0f280c280b3003401c8de900b1030e05583851a8a217a026c00d009a0ad40fb8597009a031c061852f00e200544e1881083ef01340638015018614bc03889fb1021030e006804d178a14bc038875c809b00345988015018601340068007122a1a82070c6071c9501360618007001a14bc038804d01c207b43d741f39e5e3a820f6cbc50702111441383d90a4619242b38f2f09f6245a026c00d03da0f6475080c3000e0e0429780710a4600e45e289151d1e01340de86011f66130c0f287ae83db003406180071d1e165c006823117a2030e0068b310185068e598800c81c3148c1ee83c7104e08c447a80e08187003406189ca81a31fcc3c080611089030e0618bc5104e14bc0388941122e0e0401c83d90a46068a061c00d0072030c020838107b2031c06881eb037a167c3008fb31d1e130c5f281ed03ca2cec0f983850bda07dc33886110cca240a0fbcae503a61ca20f6c4c317ca07941c281cd15090796291874f1ca103862fe80e0839b09cc42f40c387b214bc0388bc50186250441383810072148c48b81a389f623e424885668187003406880c7008207ac74784c31d1e068c1ec8381007206f47d986010b3e312c5e2852f00e2148c080898b0ace151c43e8061074a0e0c1c681cd0d160e14064872903a2115406141cd90c233a20dec3d907dd068e01c83d90d46360c1f6887d1d2503862a28dad21710346006852f00e201661ec852311ea0e0402683970a86173408f805881871ebc154405987b223d422686351dce1d3c27d84d70e1a15ac00d810300e60192020c915001b00340208059136214bc2ea8cd701a1016606380e1001a00540208c5903d6001c0688b1318ca14bc2ea8059022209d45c54059801a010458980c7151a038461f8c650ef210c400a8c5903d605c400380d1060226ac4d7852f0baa09d45c5801f00b21abc6df86ab1ad21acc3708ded008e03f40048029028203ec6fb8347048e08142ca80c304cd03860688041001a319458980c7151a007c00a8c5907b226c429785d50a4608bc75083211f560134637860b1716044421c89ad20050346068800d00822c4c0638c3f002a31640038031043605c42ca8c6f03d60f644d8852f0baa148c3a7823b0a8a01340d18b8a81a30034020801518b200e47098bd68083003402080c7002a2d0400a8d011572075c6408dd4812b1e2c3c683030f1d010600680950082252c4a38d76812b010404a86310f2a2f143bc80d103fe269443a40d18046016c063800d0082008c04a879502e218c429181cd0d65025600680310442010406380d102e2031c06881eb012a031c06881eb0ef210fc2208bc5013203840de80d108a61edc0068031088609f412b8d9b047621142ca8e5c837b271469040e181a21de421f8441178a003450681bc8083031c07081eb001a05c40208b5103ca08e459282010efa360c35181ed0ef200e44a58a4d128e0f64291859516ae) (ReplayFast.packedGroup 6 0x271c0498df7051a05040a98b9504c7172404d863a84c32a7400f838907a20fd2110cc3f04460882122c04501ae1ca40d48245193e022c119424599c62c941ba8c9108160394096808b136645c47908b9502221dd20fec3c108ed035e02287290352035c0fe824504c23cac0278be6848b09140fe8261a1b6084c1e684ab0b120b5c551424583fa035c049804f048a2c8c4b5905707f610040278b23127a15dc7208b2e848b013c25f82130116338c4e184ab0f2609142bb8589058632fa12fc5e1075907f606b81fd17d1068670c83290806048c05181a083fb2c940fe84bf0426271c04989110443328c54e8df90d5e36fc61f817109ba2e8c6c041fd9e562c9403a8c9107120f440fe8ca70ae6328a0fec72320262e5206bc1fd21b601d406b912483fb2c941098075193e10cc25280ea81af084c21984a701d502de1e880d680930fdc1974045816e01240228597009e3462078c40301e102de022870f1d1e02da0a2c03907b63f4489e9113155502de022870f19c602dc022804903520f342cb8b690f522b8205cc1c505c6095c7058869071a02e205bc045095606a2024c591008b02dc60c8e8f016e306405b80451a7a06a41108ac90092349c0a2841503f908ce25f813506ea0fbc5879041030d07f60a28d03081607f2110c0b7035234f402280491a4e05146818b5318d607448318e9d0d4905167958c6b159207445a9821703d61cac201812f17762c3c0188245021e1fba024cb5300920514681840b046607f60458b5318d6085c11f8790828b340c6358217159204a682f8df88093338c5a98c6b159234d425282171bf21ac46c286af1b7e1aac6b486b30d9607442198023142a28440248d8101b2002c00481970526463c5dd8111028a430c07dc30f01f5011605b80451831011e2018128808b06a405b8d3d16a6011468180471592285c69a857f058634ea023d0630dfa1c0c73286a91bf2098c35240458e66285c0fe8d3519c62b240ec8b53003e3aa435586af0d6235a46df8d85008a011c00480d904420454088919b005d088625284331d1a400c1fb860b1be22eec47980fb005e0bac1ba8dca83fb088469340b783520e2c05b81fd0b1634e4747825e820f041c270425f8b162b1c5a88e110d561bec12f90631a01097e2c58ac7141e28341108aaf0b162d4469284331c221ac46c2826104be00c2130c0391a4a38443588d85141e28341ba82a1025a0864252893511f220945dc811121863a3430583f7066e030416e8e0a84bf129435a42199b1e442c05f41fd816e0e2c0d4858b1a722cdc2c5800704322b1c557817103d62d4470886b30d5e1a640fe825f07b20c5c122803921ce091c130816d108d0c5e1ba83ef0c5204d416d911684bf36fc5638b510d4a34020fec58b158e2d4470886b11b0a001c0f58d25086607f425286b500620dd40968aaf07b2162c5638b511c221acc34c90eb16a20a348af825e83fb162c5638b511c221aac18b8d00816f0e2c0d4858b1a7202dc2c58aaf141e0b0a075c115087d02de0488aaf016e00cc1d8803d072a381a05bc58b000e2d440118219141e28345578d0107d6349425f84150882022c05b81fd01d644ea220c4bf0816001c10c8a0f141a2c3c12288a3115210ac05b80eb0fa10fae557858b094a0fac3918bb887d7044402f86ab0d6233ec6c2853121850e5622083eb07ba0e52220c7430d59105682a841507ba0e5a21fd01b0d690fbe25f862916f90f762d189fc81e3225c1cb84e9085204e42828eef01e10e2e2c58c16869b1b04381433b87a2246c83143178a3a33ea119c41b05620c5a0d4c1a9046613e218dce3f12c109f61c9839112b2132c7454233835208cc2cb8d4e84630ec45c083db0462256213ac04f192908ce2c881a8835b18a444b837508ee2c3c25f8441087e10a434a84f1031e0b6c6cc81ac846340ac1d24221897e24420d4c1a91941025e32d800d076e1bfc006865b046236c419d8233012e18fc256800d0cb636c43e0857b04e9025e0068b55095a003460d8631006200340b4809718da1a1c11082b504ee22ba119c2330af608cc31f800d0cb608c46d8833b1a4a12a43e08275811e305a119c00d0cb608c46d8833b16aa34a41ee843308b6003460d865b001a025c3438371115e00c41f7822118d9025e0068d370cb60324166838b1aea025c6368f5303ae2b2a118c25b01260cec32d800d04fa08c46b7854704ea08f44c2823284eb152c275865b0daa110c13a82e108c109f618d834d04b6024c19d865b001a15ec507827c86370d3431f833b001a14bc2bd8d2516a210cc2548443045e193418d80308887196c36a854b04ea241c275866f05c224121a6c00d0676287c12d80930cb6113413ec4651ef6171c2a384ad04fa0d342214465a01242aa226c33b001a2d5469483dd0866113422dc22f045600c4636831b80460c6a226c65b001a1b542a5827509de13ac170845b115d0cee19d865b001a0eda19dc33b001a1132230c65f0cc6240a19dc581067511562778ebc88a707b46b143338666315459e444f898222ba19dc5930675110e13a82770f82197c3df427584ea22dc471433b86760f34257804f1ade00346798b6b1a363b44571801f041e372219dc22f060200342c085930676110a226c5930b0230ca221c581001a164c619865b095e130432d800d045e))) (q (q (ReplayFast.packedGroup 6 0x24941004333844a0e12100c20116161bfc61b42018126007c1ed8bc5186e12c41008c2d03c60aac13c809f1c2a044449f8de0855705742d490231e2e37da100c4b1003e11441e688ff1b921c4c7328e2718060adc206413781de04dc1318201007233e448942018126007c1298df7028200e45e28333067e09e404f86ab0d6210e40888d691b0a3f7c07c809b05d623bc1da84b12006117c30583f704020aac77d43b58b1a094c2c48c351e5a359219fc15d11dd0cce00f8ce50f490ca62c48b4684c703bc0334137801a03bc033803919f22c2412980ef00ce00e467c8df7178a00340798ce504c604dc258800d08a2462c1298bc5007233e407986af1b7e1aac6b48e15003e37dc0a0809f1bc23f7c1fb809b0012010c06c855a84c737dc0a08263001a027c07e888d1861098e6fb8137801a057461540f3803e1144713827901e624e48ce40f38cda37e2077c093065203bc0798e8f0e75049e1c4833e81e703bc079899f024e3ce40f08b6f05363ada093ce8f011e0d841268247007242cc401899f1ffa0f6c5e28451163a2dbc57b818b10fa049c00e8b3d0666026c17683e311e5049e1178e0b025a0a648ca91c1217503ce077804f169635bc68f40ef811e007c0278423024e04dc07780391ffa0d846c188032166091c0a083b5179226fc109826301e50ed600f83cd0b122f3428e87a502224572077c04f0846007c04780ef1a2e0f7c0aa9083049e114c25882131b922cfc1da812d01d63342077c04f003e023c1e684a7086603ac6688227077a2ecc0888a3f01de1aac29b85310eb50ef62118938826f049c04781371ffa0ef416b8d54877b200c83387131cca28fc16b8bce826f013c75a8d1e824f023c09381371ffa0d84401824707861acc73286990e26419c8738c78826f013c0478c631f4a1acc73286990e2643ac84188ff1a2d049e0478127026e3ff46c1880302820f0c732871320ce31e45e481d701f904de027808f1a3e318c1de8bb3147e1abc6df81371b023e2468b43bd809e023c0a583bd026f007c09b4127809e023c68d80071ffa0d846a88247094e049a1e1ca3f1bf2082c5c743bd9a2e0f7c87a908303c6112400b824f02090ca604983bd0786162404983bd1c0a052c0a0808f1ece40b47478b4715e60ca45b043c39c0a052c0a0808f1ece40b40068e8f16922bd41948b62877b023c7dc80351ece383c8168253077a0f0c1ec8737086a467a1ecc589009e163468e43c3809e00346d58df91cca1c4c2c488ff1a250ef60278e0502963d9c047902d001a34545d88ce5147d0eb61158f4e873736ac6e443958962049a1c5c3cd199d03ae11280ea870b03ac1da8dc886cb10e428f83b904121a6400886e8867f147405b432f84221382194c439094e0c7a18bc2f31c150b5e115808f133e0ddc74d42b3811e200c6de8360854b181c1e342899c461aac3984275926a363c555405184ea0034028865b076d09d602882750512329432d87af19790a26028859904ea01442ca8d3484eb01442c6827500a2161c65142758b1e01420f8c57d192d07762c285971a3506b61b78365058901460bf805081cb0aec76140918746159a02ac57f16e9014604880b900aa01440068329011716142cb8b6a80ab014405c800d16aa0c5c59240518172014402a852f00e2013c70c80e502d2100c795812f080a030415985dd14060fbc75e405581720144045800d01ca015413a80b9001a039402a814700a2022c0d681dd0afa326a0eec04f00a106b665f8cad192e12ac16b408b801a039402a8597009e161468d40518172014470c80e502d2100c7958933025e13ac2aa80c10566177451283ef0549014605c808b1942327c21984a51942003465383d51946039402a8c910712102c02886fd0e021694376408b817200340458d310afe34b2045c0b9001a039402a808b18f60f9c0d68c7b03ba15fc68041dd894a0e24205857f177204440ee86ab0e3e3a341fb8ebb000e008c2b741dd87aa1c1c2a890a080ab0ec482b828900aa3b6401983ff09ca356c1d6880705821c9a045c0e5001a34fc69b8a1f143608146948ce3011639c463d81471a0a072c0f88bbd02220cbc6368ebb09de07740cf833f070a0f0a197c40b0046017c35986ab0d961bec373839b0016142216bc40b077a0b5a194cb2b0afa2cba18bc57f16a10b5e1c484331faa1bf4396839b0aa611fa161c57d195906b62bf8d248173011405c81a91d1e2fc20d4c04501722fc405c80450e5206a416b82c3194a12ac25f8b2d079a27440498f2b154a007c6e481ad12221f6a16bc0b9008a329404981a9195e0b0c2538b2d079a27446718aa5003e0f943898dc91cca389c4bc8115173a00bc051814d0c761162161cca5009e326205cc0b9008a441c05c804517d102e674780b881af04ec66340b9808a02e488380b9008a035c86d42618c0e0cda06bc0d7008a024c3948261035b18a41ba85df035a0c5a130c261017206a402283cd05860b5c54f42c3894e0f3416182e38b122a8a16bc4ab0587007c6674261808a02e40458ecf048b013c110c589192d02e60228be9008a035c39481a9048a02e44a98c9e81732c940968221054208645928221054204b42198a9d003e271c0498261192200e41ed8383075e147410987a50d661abc34c8dbf0586091c05c81f903962532161c3db164a) (ReplayFast.packedGroup 6 0x44421c801081db2b04027857d1579025600d8039012a215c79c86ff19f208b403280ef13ce03b2077cae7079e0c2a032c08900ca360c01c8cf91e72069a04ac01b012a02b607b800d02662a0204ac01b012a024c1a880ad150503b62c48ae2815b02b40768bc507b60c944f340ed815a0d44228831913cd02b61a880ad0962114457e83db178a03b452b8a6d156a10e40758ae712760fdc85f8f5481db12c42288afd07b62f141e780ed066a29ac21c833c81db0f3c174893b08620fdc22f871f0afa03ba056c3511506299c7b1845115fa04fc0568577079e299c19e40ad879e114426180f30ec602b41f28df70e2609ac39f40958126006c1a8809507b600e45e284510242042449c8dd72046134c4ac83af221a130c07682190a0a0af41378e7f064e0b6c1c6865906be03247638ae4812b02541a88a82812b0d4401c84510146375c1ae90f502ba16a472b80951cd60cb21aec35108a2279c191c0391bae028c1ed8bc510b6040c1d78237212e02540ac815b20fe105c0c683ff050902561ed8bc51bee093c135809508ba3ccc191423787b600e45e283ad046d0d464cf880320b60f6c01c8451067f039c0ab433d88a229540178a6b06a2004628f820f05da00442994157855e0ac40ab80d0866b29d4197809e861700bc535836515290b66105835c85ab0c847fc84eb19910aae15b82a109de0c2a082c22f0c4e0b5419e40ef95623ebc53440bf872e3ed422a80be803703bc2a681050072006c42b8f3901121bfc1168d8300ca0aac0d3c83f01fe069c00e42ab8aee0f3c017857d17960d9400340f39b060f6c01c82d8803703bc082809301e6006a152c605054903ce2bb810501e6408c04982ab07b62f141e78325013e41645844325845e0c764eb82e881e715dc049810505560f3c2a6845117ca2f1418c83e50e2639940798b0886330f6c01c8bc5056e0c6418e80e302c60aec43e801d1b1e034218ec3db00722f146fb824d10fa00740528d8f232e3b0c1d74319845e2f1409080ed1b263ccc7ce42d981c60fb2076c12101d90b0619a82d9030d0aae82d899f08a21534401808f06c200e485982af05620f6c01c8bc504e60aac1d742739c16055a0d1c30d0a7e09ca0abcd8f082e00742d983ff03260a6c7fa401b8aee006a076c15907b600e472b8dd7221a216c1d740ad87b600e42a68be509861ddc039881501c6058c15d8359106e1574056883081c70b0406980d1875e02b62808a2901c502567258605071d006e2288095015a2bf409f80390a9a068c06881410036007404d80ed005e2c2404f820f0b9103b62288afd07b62f141e7893b05d20fdc21884b118a1006e17b83db00722f1400d885b20560ebc24982e9005e055c1c683c709aa3e547d980ed06322e7c3b740ed8036057c78980ed031a174a18cc2af03260a6c73e827704e5055e05d8fb518be055a174c1e31276173c7ca40d187b600e45e28d831bee09bc123824d049e09c41358d9b01a2007405282b9005e0c3416d82d70ffa357402c42d796d22a645e542b9927621c452240d18036216c81583af0572103c1628fb5080e0e347a68e7d005e064c18685ad09aa168416d83c706260164242849101a20c946ac41a388a22bf409f83db00720f3c2a68be50986068c3bb801d1b1e0ebc16b8073220220541ac8557106d0b5e1ed854d1bee0aae7db805301c502b604a854d015a0434081ce57014600e46eb83db10b60ebc28283ff082e0af40ac8aa9020502b605682ab0b52181419640ad8072375c1e78095014611445f283e50e26399471382d70072375c2a683db079e114404a8be507ca1c4c7328e2701462f140c680ad212e0e042eb824f04d646d4277845c815b375c42d83af01460ac4156829b03c2105c75b85af0896393405642d78a9a0f6c1e7845117ca0f94389872100722f1411b8b091e220a161cb8c9d08aa317c05e423785620abc77b41a787b600e41b08d83049a056477b41a388a22f941ed803910b60ebc1f285050e260fdc73286cd1c4e2c12056c85b075e0f9420487130e2239943838e2720e22d8a04ac8030a9a114404a857d034502564cf82af0562023c1b0905b07b600e42288095005e0b5c77b831d003a0fdc6c783971aba0eba04ac0e7100600e48598d9b06ee0abc158808f06c2416c1ed809503c20a6c1748eb7034e170c2d086391f6e16bc444409587b600e411b80951dee007204ac0ad015e02540d382430a820e5a11bc76f050a061c3b8824309820c243bd853f0c2e08dc1e3430b9f6207ca136c3ff136904de0f18f9482370f5c49d4105812615dc09b87051d1e04dc08d91b507663b5c18584190e0a0f3c1369083049e04142be8b39000e0d94579430b8e0a0dc420c826d07be0554841880d049e15f44ab907a84db147c2be80e916c104de1e7813710ae3ce4044886f045a31840178365206e2ec209bc11b026d098e705836a820b055480c80171ea20f7c22486e5020a378c2d7830a84030f7c0aa9083101a093c83d411b8aee019c027805708a2046c1d98a330e263994713810d022a0c6401789d90296364c7998392823728cc3898e65147e080451987131cca389c0868371011e013c228814b02350806027826c82371c740c184c102360dc40479171029645f473f80e707820f141798453064227fa09bc57d168d03be077813704c6)) (q (ReplayFast.packedGroup 6 0xe420180d70b36141416e834b014a23e430f8338835300346188bc5184638e441381a91af62f7a0cec0190126006c0c8801f02ae06740ef8203079a23ba101c0470b1230a404f88fd11fd077e2c48be5003e0e2c6a0419d833a16245e282531bee05740a0801f013e1e9435986ab0c361a646b4891917fd06762c48c2082af013c00680f71ece0ecc0ce8d0d13fe34540ef83cd02ad067607b8ddf009e16246854191803200340c8804f06522d220c8c0f703220034584419181ee244a026cd6b0771006600d80190099055e255839a809b1e640278d0f0afa342a00cc01b0126055c0c88203033a006402680e582d208da026c3db178a088200cc01f0032097c05783e50e263994713810d07b600e42018e190a0a01341d78d5d1bed013620185050b3603941d7401984be0f6c01c808f133e00641b08d8305620ddc0d383af009a014c7db83c70b5a0acc12c425f879e4502026c04d1b9109660ff9181026a226423482c0833b024c0ce825902d2080c11bcbc507b600e42018e1919ae13ac27282d1014a007411b828484b32f141ed80930443267c2018e19025e039c07a847b1e5d080e5e283db087a0f1c101905b2311080e7bd893a838b149421e8bc507b600e41b08d8300a60ebc207848b05a218ac239419da36a2dba0c8c157178a0f6c01c80930a5e06441108203112e00642018e19038a13a46fb8429078e14b42d7819d0c5e0ebc42d80e50039071600c8897178a0f6c01c84031c3213a46ae8429075e0f1c0e2852d098a16bc0ce42038406023c1b082470aee084c6fc916b0d65088682d82038aee24920f9c43d091611cc78f8e1881cb38640729100838b225c5e283db0072363c8a28429078e14b42d78fb30bfe105c15880d30be6360c5bd8df680332f141ed8039011e267c85983611b060ac415781e1034e0ebc7db8d5d0031069e2498f34833b3bec7d9847282af024c0628157033a07140d38d4317ca0f943898e651c4e0c641918e6c838b267c401819d07b600e419f419da0b6309482d819c834f069c6a641a98316082c0eb904f1acd069e2be8d46833b15f461041918aee1cea0c0c5e304bd0136026857d095635520abcb5d0afa2d62089c3530aca189c19c40f38a9242040f98cc881c711e460281f3085102be2558c2a809b12ac6a7401b809a006c05780e1801a0b8c55240af8036013402ccaa70afa2a8a026c01b009a016403ac04f001a088464c4059803601344e5804f19360f3c258804f1646007c4e184511f9e37243898e651c4e0bc41058213187a0adc64c404d80360164006804d0e35018677d84f1080e0c6c7ca404d9d1e016403080391f0e44d412a824702aa435400683db178a024c7c58e0b00ea04b40268413035a263425e87af13ca32f2026c8f9075e157c2b1849b094212f40bd84470e5227043cb8f9505f2013203ac07510da02bc00f8e2715661aac07084b1066503868a78b9c815f436c5964095807244d45e284131e2a095486a8e0b07b604b40d6898d015e1214294888680e70f6c01c83611bee180c0a8816b0505018602c800d07b600e45e284510126038c12b82551c1603cc03980e1012a1c4c030812d022602846c78f15035a049647c80ae822700743d5887c81c3114474181170656463c07083270302130432d81a881e7016412a8257001a0f6c01c8bc508a2024c6c1837f02a209cc1d785630172196c25a84c10cb60ad42fa82cc81c7016400683db00722f14049828d06c237dc301816d02a205ac141893511f2377405780610e2602568338094815f0a6406083ff080e3e547208fb304c1018643680751cca1c847138b2915de2cb4253878480b30d9c0ab80f3024a038c4d183db178a11440498b3104da24ec174807510e20fdc1e284310226117c6c2871700c21a240ce81eb098e0f941e78543197e1a1402c406187b6078c5e2893b1f2a09b401c80af003a06447e8806105710676344882f03d60f943fc83cf0a2a32fa089c113013d055e07980e301320d9c6c183db00722f1404982e9092644f41d740e386ce114409280f301260f6c01c8bc501a309ac1ed80391bee038c0b182bb01a2363c20b801d07fe3aec43e412586ce055c0798102823f3cec1ed8039178a096415781c5034d040e092811f0205055e01c83db01e60264246828d0072375c0df825881e7024c07980871ffe0862079ca1301e643bc0ab819d07b62f14049826d05d221c41e285430c4e0e9c394419d8072055c1ed81e3226a2f14049826d12760ba44388f95078a068c0ce81c1862a45120d1c8331c9d055e0d1845107b600e45e2809304d6024c10c812d07b600e45e28df702da405c0a8816b02a6055c6ee8283075e07040528291078e080c2cf861d0c0217cc34783cb0e510a462938cc905fe0a8c14842839b1e23ec20b41a390da1144049807507b600e45e2821904de37dc301816d202e05ac17b81571bba068c1e38493075e0704101859f1f6618042f9868f106a1ca20d1c5270a4a068c7ca8455072d09be1ed8039178a09ae79d826b078e312c7db8283075d09ae293852500a63e541d78ebb1b1e3d1400e421987b600e45e283611b0612340a88fd1227a0abc0d3c3af1b1e070a079c3db00723bb41958dd7037e4362077c00d01db163405c4095996e16340d4401b8036025402780ed001a2afc2c48abc8023) (ReplayFast.packedGroup 6 0xd7600c89ec86a300644c1433f8032293219ec01916010cd600c8af0866700645ab433180322892196c019143d0ca600c8a0a864700644c2431b803234d218cc01915910c5e00c8c6a862b0064681430b803234ba17dc0191a790bc600c8c1885d3006465242e38032329a16ec019193d0b5e00c89c6859b00645a642c38032349a160c0191a490ae600c8d2a856b006469142b380322d3a148c0191a650a1600c8c1485070064562427d803234c2139c019159509be00c8d2884db006469f426b80323282130c01917d1097e00c8bb884b3006460e42458032304a11bc019177508c600c8bbc844300645c5421980322eda101c019176907d600c8bbe83e7006453141f180322eb20efc0191729077600c8ca2838b006456341c1803234b20dcc019182d06a600c8d38834f006450741a3803234120cec01919fd066600c8ab88323006462c418f803234020c0c0191681059600c8cfc82bb00646484157803227ca0a2c0191a0d04f600c8ac2826b00645664133803229e2091c0191539042e00c8c668207006461f4101803231ba078c019151903be00c8bd681db006463240e580322c4a070c01918d9031600c89b081570064592408b80322d42027c019129500ce00c805117d10066045800d0032031405580e10116003465e80190156022c00685930171006600c80ab00a21da404580e5009e0ec4019803d1c0e060420990d121950396045800d003207d4027c0ab009e0384045800d0c323262070c08b001a02ac076801901c2022c05580510ed200cc1d88e070826060401e90d1058a37bc07280ab0032038404583b1001a1c942c489e5000e24b41118fa5048e1acc34c8f3c81cb164400c80e10ea202ac86d40e18b2202ac12240d782760ff204ac3e102ba25cc24c408b809e006404a808b00f2035a04ac04f0116006403c809481af077464d40d1815a130204ac58503e1022e04582310031022e04580ab012a03446ab8cc281a302ac25b809580320ec401983d70752103c04a87690302078c67840ab80f2006204acce30031022e00c8079142500be32d80b8803300bc2c8801880fb0bec0cc402f8032013c03e802f0c8901f600c804f005e00340ee4071810e3e1a017c071005e247400c4071805e003400c85850b2e2b8a017c07d003203140178fff00fa1c3c00c4061880604bc523402f80fa0064062801900fa1c3c03e808b003200bc5e2807100c21d1489f406184da111c030402f82aa01f401c808b0032096c600824707b6116411f8ba703d6212405583af00e23e2c04a802f0b2e0b5a055c5630746126c25e913e81170064521807d80e201f404580ab0032096c00680d700720f6c5e2810301a1035e0438218811701f4006803907b62f14038801904b6022c0b48ebb028a02641ff840701ca332442d818f078e0ebc77380e0811701f4006801901ae022a072c40707fe0034730838d0072375c072408b8b2e022c00381651aa103961ed8bc519920f1c625810081c309bc039407d80fa006406b800d1ffe25c203ec3db03c6003400c807104b6300403e84ef1d76068c01c8bc503823e5203ec019001a01c403e80d701c2165c6a440e18032096c600824701ae00342cb8b6b072a001a03ec01904b601f206bc5850031031612d85990089030e18b874a815b08bc089862702163fe203fc12d01ce0a647e283f1018101d617682112331019e047908280b310ec7e3401b80720f6c6c183ed01a6142c74940198032006c070801900b2006e00c8075015a006c03f8dfb00cd01fe0618093178a37ec1f0807f01e1030e006827d178a00e46fd83e10126030c06285ab027a100c70c83310a0a11ec1ee893511f2187c64e8739003a1744050888b1fde19743fb40c5801a43fa061c00d178a024c21e897b1c7214a41cb8f1f0e1102b603a8019015a013c0628c9b009e270c2bb80c3193103168718bc5018643ba057cfff028901d600c801b018a01d45e283e1001a024c0728b2d003e02bc44b80d7196e23fc25583cd0e2637247328ab31c4e04341fe40af801a039459684591bf202bc7328965196d039604980e5112e035c07740e5801a03b4057c00d015d035e5e2803907c23ea46008ccd0abe11ba062c019003603140b48366818b006c00c80c5009e07c464d40c5818a2f141ed80390126377c2018e1906ce13ac2728eeb08520b44091812f1dde10440dc40c5812602bc03ec03907b6300421e83c700a60ebc2078bc500fa21c466480990c5640fc39e40af80720f6c21e83c71802014c1d784031c320e74266809903e6360a00dc01b003202b4656800d14e102b600c801b058632c203fd03d19e9011e09a8cee8033006c00c80470f32013c55d404d809a13da023c019015a011a03ec3db087a0f1c7bd81c4808f024c00c801b008e01f403f80c501ca02ba062c40307ae02bc5e2893a80ff01f470c8ddf025e02bc1ed8bc51dd501f6099852f1c320e7401c83db133e023c03f807d056235740d383ae815f279c5734047808e0034569858915a1011e7198ad48033006457c804720660062023c0190036022437586ff1d1e031461140198032064400f801b0126055c0338093003600640c8801f02ae00340ce81a9008e0f346154047801a094c6fb81a9015e007c6e483e503fe1c4c7328e2701ae00340238c2281af04348c58881178a)))) (q (q (q (ReplayFast.packedGroup 6 0xdaa001c00300120b7400580870585002e16e826f0afe108a004c0030012002c0118e8f0155008e01180fa804f3a3c0c080e90565008e2bc81310715002e004800300a2002c09180c704e5002e00582e3155e0ef2005c00b0bd201544e282d70046052c8668edf01461d2c17980e707822102011c05505d2014409682130a36007c02b81df0872044402f86b30d561abc22c86990cae36fc32d837502ba02e460084bd048e26340fc80d91c91002e02b805100160c64078812304e60f0c10f80230296408c76f874b05e6114c21883d5047e132412483890eca047c0cc4023926e3b52005c00b01c20b8c0e883bd1c221abc6df86a503461acc34c805700a201148758c0080430f5471d400b803e04b402b805502060ba41118df90d661a6411f90e720e60bac19581df087204443af855905110026001800900d20852004c00300420c04028827305c60024070832d056d00260d586af03a236fc3558d690d661b2c10b801f06ca0f2c1dc8d811cf601f400580090052009c06c80dd032e0a4c14a918f0dc608c434e811101fa0d1c75940218006008401182d7056d008e1aa82b70b060cc2010c003004211544e2806900a2008c0ef90231dbe028c13583c10862053428f80b702ba047c1464023820604b4011806900a210e4088851f0416017c3598e150d32079c748815d048e00e41ed8c01202e05c40f5826b094a1fe2010c00300a200840a780f0804300841028df90d661a644f184610442408c0854021803e25e435986990afe1052001c0210256000c16182dd010f15e413740038062000c09b82e3071e0ef46e98087046202bc054832e826f000c74784050715000e0188051000609cc17183bd1c221ac46c2861506ce0cb408a813704623b7c2188e1b1df904de70886ab1ad21acc34c811500e9000e018811500061154174801f0426017c355857501723e2c17a81de8007014406382050062045400f8df90d561abc35886fb1b7e36142bc800301520c5401586ef2152418c021830b084a3e2c22f8439046d000e018857900ae01441ed8003026e08da095c12b1d1e0e2c202838e825700c4028805707d204ac13982e304de03841de8e11022a074435586af1b7e1a940d180451f16300440e823082570f9c095810305d215d405c8f8b009a077a095c1150af23b5418b4021804204ac58c8215815611941c7412b825610dc137419f80163702095c03100a20454095827305c6007c10d8df90d661aac34c8ebb07ee105c13e83df03c60cb41b38ebb0df635a4028827316323e2c7ca8231033e0bb48a7919909ea091c8078c01034504ae018811500a204ac091821b042a06641c483d31d760fdc28f81b517f20fd210ac05102462c6401883db000607cc09bc6970519000e1248ead000626fa095c031022a04ac75d83f7026e057410781b507560fea09bcebb0062045410d8df90d661aac3588e150d321bec6c288f70b6202fc175902903ce0cac27a828b07ca0ea40cf83df026d04ae00f8115163201441ed8bc520a213bc75d840107ee0ffc66483c7086204ac107805f0d623614746826b18023e2c12389bf03bd04ae08a821b08c637e2010c03100a204ac13982e304de038401080fb9d1e0e3a010c1d1077e1abc6df86b11b0a1aac6b486b30d96045410a8021077239ec6c080d9001600240cb8293231e08c421c80fb07e504ae0958e8f015611962bf808a854f0f6c01c8ffd06c2360c6258493112901f60e880211b7e1b2403e412b8062014423282a702560b7409e816503a2278c36786a48257083c1df86b3009a1a644f190730256077a232c05101da040c078824908c2007c4df810b1f160882153c031054e10de21b82dc854f0f6c01c820f0a3e0efc359804d0d32278c74881df048e3bb205fc1f11dbe028c7c5811708620a9c72f80be88c3081400f83d50866277c75480131da511760978e191bbe0ecc1ed8eea88b70c54228815c80eb01d41974235846a469217ed10505fa0f1a22cc1df0e52044430684b314111156028812288a7014414144518b1e02e2226c12d1f7d08360c5820d1ae1112e44f87cd084e22821ddc2f10547162c0dc409189220242147c3bb078d074e0c781d3032104ee147879881eb100c09d888b01ea0a8c666444389ba08345fa44418a5614a448b409b8a2e2312024c09b009110fe2bf81b8886f15fc160442385820ed40d38cd680ab153402a44179d623a3220ac9e3000d01166da8044820b0dcc08240b7871202da155c2350555104e1e88f56881f043c21b404584b6011204bc47d012d0a3e3958c8e83db0abc0f64041851e0102206c9bf006110266d886510c0211ca202c579015510062758ca887fb1a4c63f869487cf0f9c16e43fb83be3e2c13543f583e63e2c14143e386660f8c4e084c11af10fbe2b981b886131f5c3e583090f910fae2c5831687cf15e416140c78af20c6200cc019018d05c600c817087cb006484e43e380321f7a153c019054d0f6600c85bc87af00644d0428b80320a2a0bbc01902ed0f3e00c90c6879b006472e43cb803228721e1c019123d0ef600c8d3a8773006469b43b5803228321d8c01912410ea600c896c874f006450b439b8032281a018c01900610e5600c8946871f00645aa438b80322d4a1c2c01913e10e0600c89ee86d7006460d43678032286a1b2c0191431) (ReplayFast.packedGroup 6 0xec41e180310c2a0454112851d00aa017435986ab1bb61a646b4853900ea13640f984411f1615b4129809880ab0ec41e180538266013635183df02aa12f47078262808b3a3c099403b826a003418c8587038900a635f86bd0d321ac42da8fbc804f003400040238b5e111c011849d092d008e22381a4804302ec06080a122c1001679786470f75000e10982e88003000c000826f000a00840b28e8f0e0900860028065000a080c0448361048e09bc28f8079027a018c018886f05da0b0c10881fb0da61b2479c80ed08860b02002c39b04de096c049800502ca1c1420c802102960b4c33d811706e2030c0be40218406059420c870500f204f4166801f0736096c04980210586146c00982b507be019c0aa8f871ea207b4123824f002e2104705844d0819008603c82cd0736096c0498f4907fe147c010822f056e0b5416083b301da0ae44e085d880430e6c12d809307fe080c0b282cd00f204f40188019041e0bb401082b507be21c4407402188760d348314013887602da002c00510060912002c24504060b34137825b0126023c82d80291b060d8415a803100320504123843b05da147c1078fcd01f100060018001000a3a3c008400581120d841238d8302821bfc0318e8f05e201940188211013e0f64083400180060014000836b07de0bc2002c0010022000419e800100f204cc5e2800500020dac009810d079e395c01884c3050a08bc08484a500423e8415b81b9020a03bc12c89c105b100868be83c5012e0c8412c4013803e00842618285002612941ea822f02421d8c405851f17f2082c1fb908d01dd008601c90910041004e0188bc507b6096c04984c3050a129421983d5041e062402f87670ec61aac358842f13321c1c6c2840102820f1c2408e8d0c9e3322002c001067a0004008800100f204cc5e2800507be096c0498325002500865e283df04b6024c18e4013800204fc04f801f0a9e00c41b589bf009a0bb4107824701de37dc1158804800b0004261833d00f204cc002801186221c141b540058a9e001412d8093178a0f6c01c80111b0612341f681ed02820ac4069803b1d863fe411e836b013e147c0098e3b07aa0a12009c71f1d123962008c01f04f21aac0088141050a0dac04f851f0041004600f82790d661a6411783db1bee091c1278271002209f4155859d0215004600f83e5094a025c801860b217209641e386910a4e1962002c03102ee04fc00f82790d661aac34c8d69041e00140a0840f013d00162178df71016091c25280448003023c12d809300f2008c00883710002200c0a58f8b0e960bcc169907b065a0e9c1d883290a0e055a000c02300220dc4047825b012601e4014800107160e3c027833f0a3608040134001825a0dc4047825b012601e400083df00ce05547a88a3903da2cfc12784bd058a0cc41968575074d00060a3800104e60ef413e887f034500061f28013063224dc14181990a36084c252840b0712276c0f382890dfa1cb436c800500020e84066847e8027014c28d8013022207c407482188027014c28d801f07ca0154074801303e101560ce83890511004e029851b003e096c25280e906ba0e1410982890e6213f400987610ec61d7c35986ab07f2130411386cb0d3238f471d865b032207e4164814304ba065a029c30b016a0c52014c08f00720f6c4cf8d8306c201fc1d78053054e0f1a008c67b0062023c03c801900220f7c033815520b63d440f68247049e00a41c5838f066a06041e9832e805300c4014801f063209cc0f98213036a0662014c05504b6024c4df823707520b14705857506ee061425e81f4802300c4008838b071e0cd415983d5065d0046018808f00f200a413981f305060f540084029803e00a40a3807d00d20ef4197823080fb0c2c197821880d3147c00880e903e100a61f28361048e01140148055937e08c2022c9bf043100a61ea84a500221b5c11b4023811e10040118371025a0154014804480ab008c0968371011e096c049804f00aa0f7c033815503da2cfc1278d6280ab0e3c11780ad0566044c41083e2808b08bc0968371011e01e402a80ad022601146a284c1026a09cc49b8fc3050501560968371011e096c04983df00ce055482d8f5103c607b459f8247049e36f41628235065a224c0ab80c508620e241e98ee8808b08bc0968371011e096c04980ad0226351426091951f8a267c2f880cb008a044411881f1016a0862022c46d105a0a442058144804719ec0188401011e096c04980190046013c19a82ed008a0acc1ef806702aa3e1c7a881e303da0bf412780170386382c1bb8185097a0ccc31a86530c22234c33588cc808b0cd41768439071e147c03c833f009e023c12d809307aa1294022818120c61c0c36083ad0011011621c803907b6360c1b082a702820f1c07c80530d760ebc396912e804700c403c802304e60ec40f9804d002203c41e4822b13f1008e00c8031011e01e400f802300ce416c123820f137e017c11886b30a3e1a646c68eb50441008e00f80190062083c02f86ab0df60114118827d15da418c01140458062083c02f8e150d560f940f38045043206741ed8aec808b147c018820f00be1ac46c286b30d320f540c48011002602fc66c81f88053052c7c580d103050026107820901c9000e001800880470f6c0d1400b8afe0daa004c261087e)) (q (ReplayFast.packedGroup 6 0x10cc038407b80723c8c1d74071803e297a034c079210e01a401c83b3210e01a401a8039002a112400080951b760e42034c99b04a6000202ec2df0179013628e8012808b137401dc223003e3e946b3819f0d5d0096026803b004a017201dc0250632011401d40599f961132022c04d004a011419f83b107860a0c099808f00d212fc1be807104e6146c1ea807b048e093412783fd04260164173812f23550166099808f0e5607cc1e183b1133e358c0cc81fd07120164018407b8266023c1b0879880e30df4047837f04a61cdc119827f03c2090a034c133011e013403483e101ee381412986a3047214d2034c0690aea09ca037c2a505fd013600a8132808f14a42814025826600ec1e183b108b900561ce80011d1e05fc00a8039008e209c006802511263d9c1ef8003078e14a4020c03b07660e447ca8093072a0e0476483b4804b11141e28827008e005401b80391ece05fc01d802501260b5c40784f10dee172c037804d00ca01f2012c00d008205fc023803b001a005401c8071004a0b0c0b286c3058101c60068f8b03e208dc361825e804b05fc023803b003e005401289790d5e36fc800800d06360f1400a8037007205fc1da880f034e1bdc2c785cb035201bc02640478fda12ec3db843d002a00d401c81551c1a36ec2d180470ea611ca00ac155226a005421e85611b21005641380711ece3e1c0068003226a095486883df1f1601ec6f4807f010a00540bc817b02ea03042f78083047e02340108031003218dc1848313085a2022046c5e30015020e060800310d20a842f1824100150056042807f1bd2055441383df1f1601ec0388f671f0e0034001913504aa43440bf91231c16020c4348173025a00c4120863705de17bc00a4083801a000c11f8082810f16cc0529034810b209c7c3800d080e0ffc1fb8de907be3e2c0bf803b00e23d9c001808d094605e40488f951c7e021c2438393010a159a048c04f07520e6c00f84fc810f0e341ff840700fe01c47b3800d000613a4043823f0bda112a046c3ff080e01fc6f48827226a09540aa90d12246382c7ca808d071a021c2f68362811b0f7c6f483ff080e05548918e3f078e209c7ca817f0726203c04888f8810b13ec1d9407f9bd2209c0aa80711ece0034001913504aa43440bf83df0e8e12f432484452246126c7058fe1048202147ca808700fe0e4a043c38d099e132c06a8806810b3bec041c1eb02e2212c426842b0f8d02066b682f90c7101fe1e280910765008e14d80b11e59000e001802280fb0514199810104d21ca2034c069026901ae0b090b480a301e40284055801a000409c800d000201ac7ae8055072e0e4427284eb0a820ecc01c905101c50156006805480ef0f6c5e28118803b3cec03b83ed0f4e03fc0df801c80f736f453082fe80eb3e8432c83570101019e13382e10399000e102800280ab100c000404b978a055a020c08b0067162c1c5402d84a60f847dc8081152600d40ad86b6804702ac103838a8017002c3e888ab085a228a005c00b0f9e109c453400b8842107c3ea4005800a0004006807900a20bc403c800b0b1600ca005c07900a206e2002c005229600141588397005a06ec80f4005a0ae0e5c8648079005a002c15f8023000a010432d80b90c4a4022020d057072e002c15d86f7005a010412b80a70ad101061c889c100f2001482b802d072e002c011841b00a2102420e804b00f6032412c4005805a0e5c82b800b004601e402880050989008e15d83df21a210f46f98161078e128426680cf1c1a00742d78c9d1d7614b2002c4b9000a002c32d82bf219201e402a40058016415c03c8067004612e420d80b900820d6c15f90c9072e13942758429055a17cc777800480830ab41cb80230972019c03c802d0082322c05c84eb0be6432427282bb1d7607a431290570dee01d403d8349010a020c11d907680eb12e403a838703a60572020c0230972019c1cb82ad00f20d2c1ac80b90c4a13ac154402380ce01a2005c07900ca01e4028802d00d2002c01181a102c5008e82b839721920f7c21e84b91eee008c1e384731bea133431184f30b720294016801d1e0a0634020400b80d2415c1cb800b07be10f437984b91eee008c04683c6801701e40288033037202e4006800a80eb00c42ef842908f201f420588d900ea1a0c3f188df10ba154c28883b880eb23743468353119201d418780b3117901f613581c10afe09f203ac8db0fb210b446b406980f21ca40d489e9001a15fc136406780f2019632d8063876e003402f831b0b1e077202fc5950b0e0ba202accd70171012628e818b033500ee09e803b0002003418c8049067e017c8198054809300040068319042604f401d800100be0a0c252843300c604cc0a08039001a0c641f083b1078605440a9814b03e624dc024836106fe1a8c1238065020e00c2032c0e7025a06b4010818707e20492024c14102de059c0b580eb0b923d5440580490061018e00683191bee094c02a405f801a0c6414184a5086606641c483d11e821cb4209814100be3814099405f801a017618c805588a2048a01dc03b0001014e351805c80770ec41e1813d0076011402a805280bb094c6b2902d09a224b202ac0550c920ec41e1805d0132055425e87451fc2126c22280e701be3fc478a8c0080bb3d9c0994055867e1924006831907be) (ReplayFast.packedGroup 6 0x412d809300f23ad475d846709de225c115803900ee11ac079400b805a002c0078015002209f42b981c08023003c12d8093011e002c00a832906fe0ddc7098035002e1a8c70782530036015c03c828100fa078402c400f8016096c049801b005a01e4012801f0012003c025809f06220a1401c801304a643546b081b90282057c02380ef0392076c16287a50d661aac34c8d69081e0044018401386d60fbc016401186da459a007c009013e0e64008801b005a01e4012801f0f4a00b400d8079004a00ac0058285001e0964191839904b6024c00f86b30d5e1ac46ed86cb0d3236fc6c280431b4203641228b851c3203d4077845709b20124018400f8106094c022892d0a5201e400d839900ae0ecc1eb8ddf0081002e03c8025001600dc026802c8017003c0058310801f002c02e808f006e10ec12d8093003600b403c80251c26381400b81410a3a084c01480310026012c1bf80e70899002e007847d01ee00041ed808f03da00e4859825b0126267c5e2802d0036015c0738061025e100c70c8fb5042646ac0108d891b1e090c005400f805a003c1f7836a801f006c03c802d04a600e46b08141178a0f6c01b843b08fa096c0498025003e00241a881b9008e03bc1eb80290f4a00c435986ab0542089c34c8d6901ae091404284c30a9e01c42e480fd111e003c309809d0595011e00d80791d0a009201bc009013e002401b81f104b6024c016808f01ee267c00082310aea016c0fa4037808e00dc0164047801200b403c802508fa10c4027805303e2418c37e809f0d8e011c1188d95097e15d40fa4047801201e41d4825b01262e1402340538012014c07b809e80a710c400483db078e096c049809f011e267c0f682b1145201ea016c069005a096c049805305e2267c04780690002016e25f805a805b00b417d406980a603dc178405380a60c2c00a82f080a7014c21d801b00f2009412d805d01260e9c18a90630dfa0bc435d86d1011e383c70286a302820c7c20784a30062382c8ca405d9462000202dc12f1f89014e00482368053043c176802901f1013e1f282b50876080a023c00900f20094110805b046d00de03c81270049006e01b80470e8202240048053003602243f2801100a6020c044825b0126002403c82530a1a33e4351804f006a0b144de8d970501006e3f2801a80a7014c04486eb0001016e221825e80a702241ef81ed0106096c04982530452016c0188053001201e4012906f03fe017417d83cd020206a40c581490885017604483df03da020c12d809300d63d4416282530452016c67c801700a640cc2868079069e0f7c23a8081101e1bdc1ee856b18ae38fc2e2829f080e0174132405b811201e4116906e808f0cf4023818100f2009400a82b320c61bf41e88009066a10ec1c480371e820e2a023c047011e0cf2027c2b11e05011e1ed80370716013c12d8093205a360c1b081ed071e0cf46ee801506ee0004023857506660ff41738da4808f12fc2ba8332806f00340008047078201e4012805500b606040048335006e0054159843b00d21dcc199404780aa016c0c08009066a00dc00a82b30876023c0068079004a01a4199837d232201d4323804680d30acc006850f071d016e12d8055006e024c4cf8377001a00541ed80392166011c8c88333071e15ec04540478cb217fc493403780aa0cf2004c009029638143958000801301e409d802700120bc412c8587037100b68b483bd0af60c6a004c097000200b40368037012200c40068079004a06e4004805a808b0f843a4402d806e00c40348091012e021412d80930002094c21a83e1011a0034261802d007237dc0e481f70bae0da48cf91570372011416d85eb03ca18e42fb852b0ad90116129827b058e06542a68079004a096c34a86930c8635b4238863906be219c2dd829d07461f9c0e7809b052e1b8c36d804504960d141a088ca808b06f445a402d812e0004129843504b6024c016803700d2024404283e1011a130c20d803104a610d42a6825b012601e402383b3233e22cc43288ed0bb601141bc8d5f04ee0d8c16d85f30b8a06c2022c1b300f2009412d915711aa233c1a082cf050e0c1c18186dd1052230c06d80b30fb900de12d8093012e0004129843507c202341b980951bee00dc8b38047233d00de04b800104a602546b080371bee01b404880690089025603c80250122025c03681b902b6000412d809304a610d41f0808d001a02548ba919f0cda016a04ac079004a07fc113805b80b60cf2042c245094a0a1202dc01f00b61acc36580ef08860bc2036c25b0126025c0008253086a0f84046809100d2130c03c808919f240cc28686a300da3c840ad80950109025e03c813a812b127c172848e8123023c0a5837d1c0a000408e84bf030501b601b806d22f5023615882bd02b22672022c04704a600341f0808304b6024c03c8025010a0de404681ff012a024403c8025008a37e435586fb012e042c076819119f600ac1e8839f0a32075204bc1d7037102561c5831b062a1d5c18b408d84a6003403c802504f6072c1788045030200ac046404580f200941098df90d5e36fc352818f008a0642046c08d01230604045820d01c902366f68e7922b502162eb899c808f0aec3a7804704a1020e0258705129e0cb203fc04b0e0a0cb203ec28104fe467c1214071894a))) (q (q (ReplayFast.packedGroup 5 0x140258073008e0d846fb816d126a054c0b58ddd00420a64008400d8026414401c8035000e00041f080090006014400a8005009600c4015800d00e6011c1b08df7202e05b430183af003205ac17b830d0f8a202c00f89351bba008c007401fa0a2005413a829b1bb9003601880350012000c00a8007001a1a5c00c801f009e012200fc051004a0054160831b0382185403840178026414401a8007000200240018015000a012c4ac8383202a00f41d280731b1e064c12b85630c760124015865b060a113a009c009002a00140264011880e0ffc71f806f051e0cda006c035011600440198009804e001e0028007003e024c01a804b1e56003422e8041001100360038037000a007c79580251c32136401a8011009600b401780430076004a004c00d06c2360c1ed8005009638646ef840320a23bac08d8008800f00a400b8007000a012c01f8051005e010a01fc017000e06e40ec8f2b004900a600b8f2b002e001c0b48042802f001402d8310800f00d4002804b000e005c00a8051035e100c22e802f00ae2c3c0228048802f081419e4007800a012c00b8f2b20a200a40dc800708ba00ba014d0511e56005c002804b005211741f5802f87b6100c097847b20a2386401c889701ae244427484bf0c66038a014c0ef02d200ba00bcf2b004a065401f9051002e00d4002804b00521df40298041002a11740244029800a012c0058cd7005100d601a8dfb00a900d60138e8f005a3a3c1dd402f8b160bc2002c005002a0144012805d00023a3c02f8061005e04a415a402f801a01440128015005e00d443f8036805f00346fc86ab0df6418c185858f005e0a42030c00d0005017e747805d000200340288025002a0e2402f82b306760e2a02fce8f059901761cc805b9bbe01441d9400580aa0cf40028025005a081476481b8800b06e4002840300020034178858b0059015602a805985e20a8c016401d836e006a004c0090039015e004821c80a70024032404f8012017a001c00900050136004845a805f00240174049801202e2023c009051901160048062808700240b840418012026201bc00905d100d6004826a805b0024130402b80120902014c0090475007e004815c803700240f74017801207aa009c0090205004600480aa801f00240f5800f08561094435400f801200945bf84a51675002e11f800980160034004801500fe0f7c000825b01260dec03c811b1e9100260088bc500160034000825b012601e422e800b001a00040088bc500720f6c007825b0126002470c84030802139421482d11dde021c20882af057609345c8401180f20ecc005800d1bbe0002007c00b001a) (ReplayFast.packedGroup 2 0x2144427885300a6210c06e81c70df20d0a008c0050096004c8288035000e0004007825504ae382c006812d00420ffc2038e411c7e0f84028801500120cac147860f0c0200441ba836f035a3514260801b0bd20124021806680230ce419b82a10015003e006812d0026414401c8035000e00041f08051002a)) (q (ReplayFast.packedGroup 1 0x94002804b0026414400b800d060204b4007825704aa382c0108407071a0044037814b0146422c866918f089a007427d804300160b6c19387c7108e) (ReplayFast.packedGroup 0 0x900b200d4003800107c21534004800300a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28621 : (runProg 6 (evenMask 217) (s28621,get4 s28621 0) p28621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h56 h71 h74 h85 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5086,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1096 21),Z6596,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u98 Z2160 98),(R Z7441 u16 16),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z5409,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R Z1252 u120 120),(R Z6790 u16 16),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2404,Z7634,Z2404,Z2404⟩,Z3293⟩,⟨⟨Z648,Z5822,Z648,Z648⟩,⟨Z1500,(R (R Z6938 u16 16) u104 104),Z1500,Z1500⟩,⟨(R Z2642 u116 116),(R (R Z7772 u104 104) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3647⟩,⟨⟨Z826,(R (R Z6318 u16 16) u104 104),Z826,Z826⟩,⟨Z1654,(R Z7302 u16 16),Z1654,Z1654⟩,(R u56 Z2867 56),(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5135,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,(R Z6626 u104 104),Z1112,Z1112⟩,⟨(R u44 Z2227 44),(R (R Z7475 u16 16) u116 116),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3195⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5470 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1350 74),Z6824,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2434,(R Z7662 u104 104),Z2434,Z2434⟩,Z3352⟩,⟨⟨(R u74 Z703 74),(R Z6000 u104 104),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1518,Z6971,Z1518,Z1518⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7795,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3743⟩,⟨⟨Z918,(R Z6343 u16 16),Z918,Z918⟩,⟨Z1791,Z7344,Z1791,Z1791⟩,(R u121 Z2932 121),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5192,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1145 u85 85),Z6704,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z2310 101),Z7506,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3236⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5606,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1390 91),Z6854,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7684 u116 116),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3449⟩,⟨⟨Z724,Z6066,Z724,Z724⟩,⟨(R u27 Z1558 27),(R Z7001 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2797,(R Z7833 u116 116),Z2797,Z2797⟩,Z3817⟩,⟨⟨(R u91 Z977 91),Z6458,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),(R Z7384 u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2955 57),(R Z4888 u8 8)⟩⟩,⟨⟨⟨Z287,Z5370,Z287,Z287⟩,⟨(R u56 Z1210 56),Z6768,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2353 u38 38),Z7536,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3268⟩,⟨⟨(R u74 Z593 74),Z5735,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1427 91),(R Z6878 u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2559,(R Z7719 u116 116),Z2559,Z2559⟩,Z3550⟩,⟨⟨(R u71 Z770 71),Z6098,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1629 u16 16),(R Z7027 u116 116),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2847,Z4147⟩,⟨⟨Z1026,(R Z6504 u104 104),Z1026,Z1026⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z7409 u16 16),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u121 (R u91 Z3040 91) 121),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5093,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1100 21),(R Z6610 u104 104),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2170,(R Z7455 u16 16),Z2170,Z2170⟩,Z3155⟩,⟨⟨(R u71 Z382 71),Z5431,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6795,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2412,(R Z7639 u116 116),Z2412,Z2412⟩,Z3306⟩,⟨⟨(R Z669 u69 69),Z5854,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1504,(R Z6943 u16 16),Z1504,Z1504⟩,⟨(R u56 Z2648 56),Z7782,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3665⟩,⟨⟨Z830,(R Z6328 u16 16),Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7308,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 Z2871 56),(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5150 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,(R Z6660 u116 116),Z1133,Z1133⟩,⟨(R u44 Z2235 44),(R (R Z7479 u16 16) u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3200⟩,⟨⟨(R u65 Z450 65),Z5481,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z6828,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2438,(R Z7666 u104 104),Z2438,Z2438⟩,Z3359⟩,⟨⟨Z707,Z6018,Z707,Z707⟩,⟨Z1533,Z6977,Z1533,Z1533⟩,⟨(R u101 Z2738 101),(R Z7806 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3749⟩,⟨⟨Z931,Z6368,Z931,Z931⟩,⟨(R Z1813 u97 97),Z7351,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u121 Z2936 121),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5317 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1152 21),Z6719,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z2317 101),Z7510,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3245⟩,⟨⟨(R u91 Z546 91),Z5655,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),(R Z6860 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2490 57),(R Z7697 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3491⟩,⟨⟨Z751,(R Z6071 u104 104),Z751,Z751⟩,⟨(R u91 Z1584 91),Z7006,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2804 u102 102),(R Z7838 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3854⟩,⟨⟨Z985,Z6471,Z985,Z985⟩,⟨Z1958,Z7390,Z1958,Z1958⟩,(R u121 Z2976 121),Z4954⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z5379 u36 36),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1228,(R Z6775 u116 116),Z1228,Z1228⟩,⟨Z2358,(R (R Z7542 u104 104) u116 116),Z2358,Z2358⟩,(R u56 Z3272 56)⟩,⟨⟨(R u74 Z605 74),Z5751,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1446,Z6882,Z1446,Z1446⟩,⟨(R u98 Z2577 98),(R Z7723 u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3574⟩,⟨⟨Z807,(R Z6236 u16 16),Z807,Z807⟩,⟨Z1641,(R Z7031 u116 116),Z1641,Z1641⟩,(R Z2854 u120 120),(R Z4739 u8 8)⟩,⟨⟨(R Z1037 u116 116),Z6530,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2086,(R (R Z7426 u16 16) u104 104),Z2086,Z2086⟩,Z3074,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5101,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1104 21),(R Z6617 u104 104),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2211,(R Z7459 u16 16),Z2211,Z2211⟩,Z3174⟩,⟨⟨Z390,Z5441,Z390,Z390⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6801,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2420,(R Z7652 u104 104),Z2420,Z2420⟩,(R Z3314 u120 120)⟩,⟨⟨Z680,Z5966,Z680,Z680⟩,⟨Z1508,Z6950,Z1508,Z1508⟩,⟨(R u56 Z2654 56),Z7786,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3689⟩,⟨⟨(R u65 Z872 65),(R (R Z6333 u16 16) u116 116),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z7332,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,(R u56 Z2875 56),(R Z4805 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5173,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,Z6684,Z1137,Z1137⟩,⟨Z2276,(R (R Z7483 u16 16) u116 116),Z2276,Z2276⟩,Z3204⟩,⟨⟨(R u74 Z495 74),Z5507,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1381 91),(R Z6835 u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2446 44),Z7676,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3376⟩,⟨⟨Z711,Z6038,Z711,Z711⟩,⟨Z1544,Z6981,Z1544,Z1544⟩,⟨(R u56 Z2755 56),(R Z7810 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3756⟩,⟨⟨(R Z935 u66 66),(R Z6372 u104 104),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u98 Z1848 98),Z7367,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2941 121),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5322,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1183,Z6726,Z1183,Z1183⟩,⟨Z2329,(R Z7518 u116 116),Z2329,Z2329⟩,Z3258⟩,⟨⟨(R u91 Z555 91),Z5691,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R Z6870 u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2525 121),Z7703,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3519⟩,⟨⟨(R u71 Z755 71),(R Z6085 u116 116),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1591 91),(R (R Z7012 u104 104) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2808 56),(R Z7844 u116 116),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3868⟩,⟨⟨Z1001,Z6484,Z1001,Z1001⟩,⟨(R u37 Z1969 37),(R Z7399 u16 16),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2981 121),Z4958⟩⟩,⟨⟨⟨(R u71 Z333 71),Z5388,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z6779 u16 16),Z1235,Z1235⟩,⟨Z2374,(R Z7553 u116 116),Z2374,Z2374⟩,Z3277⟩,⟨⟨Z628,(R Z5765 u36 36),Z628,Z628⟩,⟨(R u21 Z1467 21),(R Z6924 u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u98 Z2587 98),(R Z7727 u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3603⟩,⟨⟨Z813,(R Z6294 u16 16),Z813,Z813⟩,⟨Z1646,Z7035,Z1646,Z1646⟩,Z2858,(R Z4757 u8 8)⟩,⟨⟨(R Z1041 u116 116),(R Z6571 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2106 121),(R Z7431 u16 16),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3101 u108 108),Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z6621 u104 104),Z1108,Z1108⟩,⟨(R Z2220 u108 108),(R (R Z7465 u16 16) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3187⟩,⟨⟨(R Z405 u104 104),Z5452,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u74 Z1345 74),Z6818,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2430,Z7657,Z2430,Z2430⟩,Z3326⟩,⟨⟨Z699,Z5974,Z699,Z699⟩,⟨Z1513,(R Z6955 u116 116),Z1513,Z1513⟩,⟨Z2700,(R Z7791 u116 116),Z2700,Z2700⟩,Z3694⟩,⟨⟨Z906,(R Z6338 u16 16),Z906,Z906⟩,⟨Z1765,Z7338,Z1765,Z1765⟩,(R u56 Z2879 56),(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5180,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1141,(R Z6696 u116 116),Z1141,Z1141⟩,⟨(R u37 Z2285 37),(R Z7487 u16 16),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3209⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5591,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1385 91),(R Z6848 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2464,Z7680,Z2464,Z2464⟩,Z3441⟩,⟨⟨(R u74 Z715 74),Z6048,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1550,(R Z6988 u116 116),Z1550,Z1550⟩,⟨(R Z2778 u38 38),(R (R Z7814 u104 104) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3787⟩,⟨⟨(R u91 Z967 91),Z6394,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1882 37),(R (R Z7373 u104 104) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2945 121),(R Z4880 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5352,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1196 u85 85),Z6730,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2345,(R Z7531 u104 104),Z2345,Z2345⟩,Z3263⟩,⟨⟨Z565,Z5727,Z565,Z565⟩,⟨(R u91 Z1423 91),(R Z6874 u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2541,(R (R Z7708 u104 104) u116 116),Z2541,Z2541⟩,Z3525⟩,⟨⟨(R u71 Z761 71),Z6090,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1598 91),(R Z7023 u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2816 56),(R Z7850 u116 116),(R u56 Z2816 56),(R u56 Z2816 56)⟩,(R Z3979 u8 8)⟩,⟨⟨Z1008,Z6500,Z1008,Z1008⟩,⟨(R u101 Z1996 101),(R Z7405 u16 16),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3014 27) 57),Z5004⟩⟩,⟨⟨⟨(R u71 Z346 71),Z5401,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1248,(R (R Z6785 u16 16) u104 104),Z1248,Z1248⟩,⟨(R Z2380 u102 102),Z7559,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u56 Z3282 56)⟩,⟨⟨(R Z642 u5 5),Z5793,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1495 u85 85),(R Z6932 u16 16),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2616,Z7731,Z2616,Z2616⟩,Z3616⟩,⟨⟨Z821,(R Z6306 u16 16),Z821,Z821⟩,⟨Z1650,(R Z7296 u16 16),Z1650,Z1650⟩,(R u56 Z2863 56),(R Z4762 u8 8)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6586 u116 116),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2129 44),(R (R Z7436 u16 16) u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z3136 121),Z5081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5089,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1097 21),Z6600,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u98 (R u74 Z2161 74) 98),(R Z7442 u16 16),(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z5415,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R Z1253 u120 120),(R Z6791 u16 16),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2406,(R Z7635 u104 104),Z2406,Z2406⟩,Z3296⟩,⟨⟨(R Z665 u69 69),Z5850,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1501,(R Z6940 u16 16),Z1501,Z1501⟩,⟨(R Z2644 u116 116),(R Z7773 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3651⟩,⟨⟨Z827,(R (R Z6319 u16 16) u104 104),Z827,Z827⟩,⟨Z1655,(R (R Z7303 u16 16) u116 116),Z1655,Z1655⟩,(R u56 Z2868 56),(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5136,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z6627 u104 104),Z1114,Z1114⟩,⟨(R u44 Z2229 44),(R Z7476 u16 16),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3196⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5473,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1352 74),(R Z6825 u116 116),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2435,(R (R Z7663 u104 104) u116 116),Z2435,Z2435⟩,Z3353⟩,⟨⟨(R u74 Z704 74),Z6008,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1524,Z6973,Z1524,Z1524⟩,⟨(R u101 Z2729 101),(R Z7803 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3745⟩,⟨⟨Z922,(R Z6344 u16 16),Z922,Z922⟩,⟨Z1799,(R Z7345 u104 104),Z1799,Z1799⟩,(R u121 Z2933 121),(R Z4841 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5193,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1146 u85 85),Z6706,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z2311 101),Z7507,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3239⟩,⟨⟨(R u27 Z518 27),(R Z5610 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),(R Z6857 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7685,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3465⟩,⟨⟨Z737,Z6068,Z737,Z737⟩,⟨(R u27 Z1559 27),Z7003,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7835,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3823⟩,⟨⟨(R u91 Z979 91),Z6460,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),Z7385,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2973 121),(R Z4902 u8 8)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5371,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u56 Z1214 56),(R Z6771 u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2354 u38 38),Z7537,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u56 Z3269 56)⟩,⟨⟨Z596,Z5736,Z596,Z596⟩,⟨(R u91 Z1428 91),(R Z6879 u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2562 u34 34),Z7720,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3563⟩,⟨⟨Z773,(R Z6233 u16 16),Z773,Z773⟩,⟨(R Z1631 u16 16),Z7028,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2850,Z4163⟩,⟨⟨Z1027,Z6522,Z1027,Z1027⟩,⟨(R u56 Z2019 56),(R Z7410 u16 16),(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R u121 (R u91 Z3041 91) 121),Z5022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5095,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1101 21),(R Z6612 u104 104),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2175 44),(R Z7456 u16 16),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3158⟩,⟨⟨(R u71 Z384 71),Z5432,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6797,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2415,Z7640,Z2415,Z2415⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z670 u69 69),Z5872,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1505,(R Z6944 u16 16),Z1505,Z1505⟩,⟨Z2649,(R Z7783 u116 116),Z2649,Z2649⟩,Z3666⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6329 u16 16),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7312 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u56 Z2872 56),(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5163,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,Z6664,Z1134,Z1134⟩,⟨(R u44 Z2236 44),(R Z7480 u16 16),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3201⟩,⟨⟨(R u74 Z488 74),Z5485,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1378 91),(R Z6831 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2440 44),Z7673,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3372⟩,⟨⟨(R u74 Z708 74),Z6020,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1537,(R Z6978 u116 116),Z1537,Z1537⟩,⟨(R u101 Z2740 101),(R Z7807 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3750⟩,⟨⟨(R Z932 u66 66),(R Z6369 u104 104),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1814 u97 97),Z7352,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u121 Z2938 121),(R Z4851 u8 8)⟩⟩,⟨⟨⟨Z185,Z5318,Z185,Z185⟩,⟨(R Z1173 u7 7),Z6722,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z2320 101),Z7511,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3246⟩,⟨⟨(R u91 Z548 91),Z5656,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),(R Z6861 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2516 121),Z7699,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3495⟩,⟨⟨(R u71 Z752 71),(R Z6072 u104 104),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1585 91),Z7007,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7839 u116 116),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3860⟩,⟨⟨Z989,(R Z6478 u116 116),Z989,Z989⟩,⟨(R u37 Z1959 37),(R Z7392 u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2977 121),Z4955⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z5382,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨Z1230,Z6776,Z1230,Z1230⟩,⟨Z2361,(R Z7543 u104 104),Z2361,Z2361⟩,(R u56 Z3273 56)⟩,⟨⟨Z608,Z5752,Z608,Z608⟩,⟨Z1447,Z6883,Z1447,Z1447⟩,⟨(R u98 Z2584 98),Z7724,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3575⟩,⟨⟨Z808,(R Z6262 u104 104),Z808,Z808⟩,⟨Z1642,(R Z7032 u116 116),Z1642,Z1642⟩,(R Z2855 u120 120),(R Z4752 u8 8)⟩,⟨⟨(R Z1038 u116 116),Z6532,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2093 121),(R Z7428 u16 16),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3091,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5104,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1105 21),(R Z6618 u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2214,(R (R Z7462 u16 16) u104 104),Z2214,Z2214⟩,Z3175⟩,⟨⟨Z391,Z5443,Z391,Z391⟩,⟨Z1307,(R Z6802 u116 116),Z1307,Z1307⟩,⟨Z2421,Z7654,Z2421,Z2421⟩,(R Z3315 u120 120)⟩,⟨⟨Z681,Z5968,Z681,Z681⟩,⟨Z1509,(R Z6951 u104 104),Z1509,Z1509⟩,⟨(R u56 Z2658 56),(R Z7787 u116 116),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3690⟩,⟨⟨(R Z878 u85 85),(R (R Z6334 u16 16) u116 116),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z7334,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,(R u56 Z2876 56),(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5175,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,(R Z6690 u116 116),Z1138,Z1138⟩,⟨(R u37 Z2278 37),(R (R Z7484 u16 16) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3206⟩,⟨⟨(R u74 Z497 74),(R Z5544 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1382 91),Z6836,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2447 44),Z7677,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3378⟩,⟨⟨Z712,(R Z6042 u16 16),Z712,Z712⟩,⟨Z1546,Z6983,Z1546,Z1546⟩,⟨Z2758,(R Z7811 u104 104),Z2758,Z2758⟩,Z3763⟩,⟨⟨(R u27 Z941 27),(R Z6386 u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z7368,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u121 Z2942 121),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5324,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u71 Z1184 71),(R Z6727 u116 116),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2333,Z7519,Z2333,Z2333⟩,Z3259⟩,⟨⟨(R u91 Z557 91),Z5707,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),Z6871,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2529 121),Z7704,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3521⟩,⟨⟨(R u71 Z758 71),(R Z6086 u116 116),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1592 91),(R Z7013 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2811 56),(R Z7845 u116 116),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3875⟩,⟨⟨Z1002,Z6488,Z1002,Z1002⟩,⟨(R u37 Z1970 37),(R Z7400 u16 16),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2982 121),Z4959⟩⟩,⟨⟨⟨(R u71 Z334 71),Z5390,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1238,(R Z6781 u16 16),Z1238,Z1238⟩,⟨(R Z2376 u102 102),Z7555,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u56 Z3278 56)⟩,⟨⟨Z637,(R Z5771 u36 36),Z637,Z637⟩,⟨Z1476,(R Z6928 u116 116),Z1476,Z1476⟩,⟨(R Z2589 u116 116),(R Z7728 u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3613⟩,⟨⟨Z817,(R Z6296 u16 16),Z817,Z817⟩,⟨Z1647,Z7036,Z1647,Z1647⟩,(R u56 Z2860 56),(R Z4759 u8 8)⟩,⟨⟨(R u21 Z1051 21),(R Z6572 u104 104),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2109 121),(R Z7432 u16 16),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3102 u108 108) u116 116),Z5076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5125,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R Z6622 u104 104),Z1109,Z1109⟩,⟨(R Z2221 u108 108),(R (R Z7466 u16 16) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3192⟩,⟨⟨Z406,Z5456,Z406,Z406⟩,⟨(R u74 Z1347 74),Z6820,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2431,Z7658,Z2431,Z2431⟩,Z3327⟩,⟨⟨Z700,Z5982,Z700,Z700⟩,⟨Z1514,Z6956,Z1514,Z1514⟩,⟨(R u37 Z2703 37),(R Z7792 u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3696⟩,⟨⟨Z908,(R Z6340 u16 16),Z908,Z908⟩,⟨(R Z1786 u36 36),(R Z7339 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u57 Z2929 57),(R Z4826 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5184,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1142 u85 85),(R Z6698 u116 116),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z2291 37),Z7501,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3210⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5596,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1387 91),Z6850,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2465,Z7681,Z2465,Z2465⟩,Z3443⟩,⟨⟨(R u74 Z716 74),Z6054,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1551,Z6989,Z1551,Z1551⟩,⟨Z2784,(R Z7815 u104 104),Z2784,Z2784⟩,Z3810⟩,⟨⟨(R u91 Z970 91),Z6396,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1883 37),(R Z7374 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2946,(R Z4882 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5364,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1201,(R Z6764 u16 16),Z1201,Z1201⟩,⟨Z2348,Z7533,Z2348,Z2348⟩,Z3264⟩,⟨⟨(R u44 Z574 44),Z5729,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1424 91),Z6875,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2545,(R Z7709 u104 104),Z2545,Z2545⟩,Z3536⟩,⟨⟨(R u71 Z764 71),Z6092,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1606,Z7024,Z1606,Z1606⟩,Z2817,(R Z3991 u8 8)⟩,⟨⟨Z1016,(R Z6501 u104 104),Z1016,Z1016⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z7406 u16 16),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u57 (R u27 Z3015 27) 57),(R Z5013 u36 36)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z5402,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R Z1249 u120 120),(R Z6787 u16 16),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2381 u102 102),(R Z7561 u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3283⟩,⟨⟨(R Z643 u5 5),Z5799,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1496,(R Z6934 u16 16),Z1496,Z1496⟩,⟨Z2632,Z7732,Z2632,Z2632⟩,Z3642⟩,⟨⟨Z823,(R Z6308 u16 16),Z823,Z823⟩,⟨Z1651,(R Z7298 u16 16),Z1651,Z1651⟩,(R u56 Z2864 56),(R Z4766 u8 8)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z6588 u116 116),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u98 Z2148 98),(R Z7438 u16 16),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z3137 121),Z5082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5090,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1098 21),(R Z6606 u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u74 Z2162 74),(R Z7443 u16 16),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z380 71),Z5417,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6792 u16 16),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2409,Z7637,Z2409,Z2409⟩,Z3302⟩,⟨⟨(R Z666 u69 69),Z5851,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1502,(R Z6941 u16 16),Z1502,Z1502⟩,⟨(R Z2645 u116 116),(R Z7774 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3661⟩,⟨⟨Z828,(R (R Z6320 u16 16) u104 104),Z828,Z828⟩,⟨Z1656,(R Z7304 u16 16),Z1656,Z1656⟩,(R u56 Z2869 56),(R (R Z4789 u8 8) u36 36)⟩⟩,⟨⟨⟨Z88,Z5141,Z88,Z88⟩,⟨Z1115,(R Z6628 u104 104),Z1115,Z1115⟩,⟨(R u44 Z2230 44),(R Z7477 u16 16),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3198⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5474,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1355,Z6826,Z1355,Z1355⟩,⟨(R u44 Z2436 44),(R Z7664 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3355⟩,⟨⟨Z705,(R Z6014 u116 116),Z705,Z705⟩,⟨Z1526,(R Z6974 u104 104),Z1526,Z1526⟩,⟨(R u101 Z2732 101),(R (R Z7804 u104 104) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3746⟩,⟨⟨Z924,Z6354,Z924,Z924⟩,⟨Z1811,(R Z7349 u116 116),Z1811,Z1811⟩,(R u121 Z2934 121),(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5315,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1147,Z6712,Z1147,Z1147⟩,⟨(R u101 Z2313 101),(R Z7508 u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3240⟩,⟨⟨(R u27 Z522 27),Z5635,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),(R Z6858 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7686,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3488⟩,⟨⟨Z740,(R Z6069 u104 104),Z740,Z740⟩,⟨(R u27 Z1564 27),Z7004,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7836,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3830⟩,⟨⟨(R u91 Z980 91),(R Z6462 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),Z7386,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2974 121),Z4906⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R Z5375 u36 36),(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨(R u56 Z1219 56),Z6773,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2355 u38 38),(R Z7540 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3270⟩,⟨⟨(R u74 Z602 74),Z5737,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1429 91),(R Z6880 u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z2573 98),Z7721,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3564⟩,⟨⟨Z804,(R Z6234 u16 16),Z804,Z804⟩,⟨Z1635,Z7029,Z1635,Z1635⟩,Z2852,Z4315⟩,⟨⟨Z1029,Z6524,Z1029,Z1029⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7423 u16 16),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3052,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5099,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1102 21),(R (R Z6614 u104 104) u116 116),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2179 44),(R (R Z7457 u16 16) u116 116),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3172⟩,⟨⟨(R u71 Z385 71),Z5435,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6798 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2416,Z7641,Z2416,Z2416⟩,(R Z3312 u120 120)⟩,⟨⟨Z671,Z5954,Z671,Z671⟩,⟨Z1506,Z6947,Z1506,Z1506⟩,⟨Z2651,Z7784,Z2651,Z2651⟩,Z3668⟩,⟨⟨(R u65 Z859 65),(R Z6330 u16 16),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 Z1752 98),(R Z7316 u116 116),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u56 Z2873 56),(R Z4801 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5165,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1135,Z6668,Z1135,Z1135⟩,⟨(R u44 Z2239 44),(R Z7481 u16 16),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3202⟩,⟨⟨(R u74 Z491 74),Z5491,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1379 91),Z6833,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2441 44),(R Z7674 u116 116),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3373⟩,⟨⟨(R u74 Z709 74),Z6022,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1542,Z6979,Z1542,Z1542⟩,⟨(R Z2748 u85 85),(R (R Z7808 u104 104) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3752⟩,⟨⟨(R Z933 u66 66),(R Z6370 u104 104),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1815 u97 97),(R Z7362 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2939 121),(R Z4852 u8 8)⟩⟩,⟨⟨⟨Z186,Z5320,Z186,Z186⟩,⟨(R u71 Z1180 71),(R Z6723 u104 104),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z2322 101),Z7513,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3247⟩,⟨⟨(R u91 Z550 91),Z5661,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),(R Z6862 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2519 121),Z7700,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3496⟩,⟨⟨Z753,Z6078,Z753,Z753⟩,⟨(R u91 Z1586 91),(R Z7010 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2806,Z7840,Z2806,Z2806⟩,Z3861⟩,⟨⟨Z992,(R Z6480 u116 116),Z992,Z992⟩,⟨(R u37 Z1960 37),(R Z7393 u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2978 121),(R Z4956 u36 36)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5383,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,Z6777,Z1232,Z1232⟩,⟨Z2362,(R Z7544 u104 104),Z2362,Z2362⟩,Z3274⟩,⟨⟨(R Z616 u108 108),(R Z5761 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u21 Z1455 21),(R Z6917 u16 16),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2585,Z7725,Z2585,Z2585⟩,Z3577⟩,⟨⟨Z811,(R Z6264 u104 104),Z811,Z811⟩,⟨Z1643,(R Z7033 u116 116),Z1643,Z1643⟩,(R Z2856 u120 120),(R Z4753 u8 8)⟩,⟨⟨(R Z1039 u116 116),(R Z6569 u104 104),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u121 Z2096 121),(R Z7429 u16 16),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z3099 u108 108) u116 116),Z5058⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5108,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1106,(R Z6619 u104 104),Z1106,Z1106⟩,⟨(R Z2217 u108 108),(R (R Z7463 u16 16) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3178⟩,⟨⟨Z393,Z5446,Z393,Z393⟩,⟨(R Z1330 u10 10),Z6803,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2424,Z7655,Z2424,Z2424⟩,(R Z3316 u120 120)⟩,⟨⟨Z691,(R Z5970 u16 16),Z691,Z691⟩,⟨Z1511,Z6953,Z1511,Z1511⟩,⟨(R u56 Z2660 56),Z7788,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3691⟩,⟨⟨Z883,(R (R Z6335 u16 16) u116 116),Z883,Z883⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z7335 u104 104),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,(R u56 Z2877 56),(R Z4808 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5176,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1139,(R Z6692 u116 116),Z1139,Z1139⟩,⟨(R u37 Z2281 37),(R (R Z7485 u16 16) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3207⟩,⟨⟨(R u74 Z501 74),Z5566,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1383 91),Z6837,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2449,(R Z7678 u116 116),Z2449,Z2449⟩,Z3380⟩,⟨⟨Z713,(R Z6044 u16 16),Z713,Z713⟩,⟨Z1547,(R Z6984 u104 104),Z1547,Z1547⟩,⟨Z2762,(R (R Z7812 u104 104) u116 116),Z2762,Z2762⟩,Z3780⟩,⟨⟨(R u27 Z945 27),(R Z6388 u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R Z7371 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2943 121),(R Z4876 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5333,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u71 Z1193 71),Z6728,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2341,Z7520,Z2341,Z2341⟩,Z3260⟩,⟨⟨(R u91 Z558 91),(R Z5710 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),Z6872,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2532 121),(R Z7706 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3522⟩,⟨⟨(R u71 Z759 71),(R Z6087 u116 116),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1596 91),(R Z7014 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2813 56),Z7846,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3881⟩,⟨⟨Z1003,Z6490,Z1003,Z1003⟩,⟨(R u37 Z1972 37),(R Z7402 u16 16),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4963⟩⟩,⟨⟨⟨(R u71 Z335 71),Z5394,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1239,(R Z6782 u16 16),Z1239,Z1239⟩,⟨(R Z2377 u102 102),(R Z7557 u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u56 Z3279 56)⟩,⟨⟨(R Z639 u5 5),(R Z5776 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1483,Z6929,Z1483,Z1483⟩,⟨Z2594,(R Z7729 u116 116),Z2594,Z2594⟩,Z3614⟩,⟨⟨Z818,(R Z6302 u16 16),Z818,Z818⟩,⟨Z1648,(R Z7293 u16 16),Z1648,Z1648⟩,(R u56 Z2861 56),(R Z4760 u8 8)⟩,⟨⟨(R u21 Z1057 21),Z6580,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z2112 u97 97),(R Z7433 u16 16),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R (R Z3103 u108 108) u116 116),Z5077⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z5127,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1110,(R Z6623 u104 104),Z1110,Z1110⟩,⟨(R u44 Z2224 44),(R (R Z7467 u16 16) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3193⟩,⟨⟨(R u1 Z417 1),Z5462,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1348,(R Z6821 u104 104),Z1348,Z1348⟩,⟨Z2432,Z7659,Z2432,Z2432⟩,Z3341⟩,⟨⟨Z701,Z5994,Z701,Z701⟩,⟨Z1515,Z6957,Z1515,Z1515⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7793 u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3697⟩,⟨⟨Z910,(R Z6341 u16 16),Z910,Z910⟩,⟨(R Z1787 u36 36),Z7340,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2930 121),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5190,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u85 85),(R Z6700 u116 116),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z2304 101),Z7503,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3211⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5600,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1388 91),(R Z6852 u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2471,(R Z7682 u116 116),Z2471,Z2471⟩,Z3446⟩,⟨⟨Z717,Z6056,Z717,Z717⟩,⟨Z1552,Z6990,Z1552,Z1552⟩,⟨Z2786,(R Z7816 u104 104),Z2786,Z2786⟩,Z3811⟩,⟨⟨(R u91 Z971 91),Z6450,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R Z7375 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2948 57),(R Z4886 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5365,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z6765,Z1206,Z1206⟩,⟨(R Z2350 u38 38),Z7534,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3265⟩,⟨⟨(R u44 Z585 44),Z5730,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1425 91),Z6876,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2554,(R Z7710 u104 104),Z2554,Z2554⟩,Z3539⟩,⟨⟨(R u71 Z765 71),Z6094,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1621,Z7025,Z1621,Z1621⟩,Z2824,(R (R Z4011 u8 8) u36 36)⟩,⟨⟨Z1018,(R Z6502 u104 104),Z1018,Z1018⟩,⟨(R u101 Z1998 101),(R (R Z7407 u16 16) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),Z5403,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R Z1250 u120 120),(R Z6788 u16 16),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2382,(R Z7562 u116 116),Z2382,Z2382⟩,(R u56 Z3284 56)⟩,⟨⟨(R Z644 u5 5),Z5818,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1498 u85 85),(R Z6935 u16 16),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2639,(R Z7770 u104 104),Z2639,Z2639⟩,Z3644⟩,⟨⟨Z824,(R Z6314 u16 16),Z824,Z824⟩,⟨Z1652,(R (R Z7299 u16 16) u104 104),Z1652,Z1652⟩,(R u56 Z2865 56),(R Z4784 u8 8)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6590,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u74 Z2150 74),(R Z7439 u16 16),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z3138 121),Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5091,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1099 21),(R Z6608 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u98 (R u74 Z2163 74) 98),(R (R Z7453 u16 16) u104 104),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z381 71),Z5419,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6794,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2411,Z7638,Z2411,Z2411⟩,Z3303⟩,⟨⟨(R Z668 u69 69),Z5852,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1503,(R (R Z6942 u16 16) u116 116),Z1503,Z1503⟩,⟨Z2646,(R Z7775 u104 104),Z2646,Z2646⟩,Z3663⟩,⟨⟨Z829,(R Z6326 u16 16),Z829,Z829⟩,⟨Z1658,(R Z7305 u16 16),Z1658,Z1658⟩,(R u56 Z2870 56),(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5146,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1132,Z6656,Z1132,Z1132⟩,⟨(R u44 Z2233 44),(R Z7478 u16 16),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3199⟩,⟨⟨(R u65 Z443 65),Z5478,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1364 27),Z6827,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2437,(R Z7665 u104 104),Z2437,Z2437⟩,Z3357⟩,⟨⟨Z706,(R Z6016 u116 116),Z706,Z706⟩,⟨Z1527,Z6976,Z1527,Z1527⟩,⟨(R u101 Z2734 101),(R Z7805 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3747⟩,⟨⟨(R Z930 u66 66),Z6366,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1812 u97 97),Z7350,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u121 Z2935 121),(R Z4846 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5316,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1148,(R Z6716 u16 16),Z1148,Z1148⟩,⟨(R u101 Z2316 101),Z7509,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3241⟩,⟨⟨(R u91 Z544 91),Z5636,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,(R (R Z6859 u104 104) u116 116),Z1394,Z1394⟩,⟨(R (R Z2487 u104 104) u108 108),Z7687,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3489⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z6070 u104 104),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u27 Z1565 27),(R Z7005 u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7837 u116 116),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3835⟩,⟨⟨(R u91 Z982 91),(R Z6464 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R Z7388 u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u121 Z2975 121),Z4937⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R Z5376 u36 36),(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨(R Z1222 u8 8),Z6774,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2356,(R Z7541 u104 104),Z2356,Z2356⟩,Z3271⟩,⟨⟨(R u74 Z603 74),Z5750,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1430 91),Z6881,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2574,Z7722,Z2574,Z2574⟩,Z3572⟩,⟨⟨Z805,(R Z6235 u16 16),Z805,Z805⟩,⟨Z1640,Z7030,Z1640,Z1640⟩,(R Z2853 u120 120),Z4343⟩,⟨⟨Z1032,Z6528,Z1032,Z1032⟩,⟨(R u57 Z2083 57),(R Z7425 u16 16),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u44 Z3069 44),Z5029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5100,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1103 21),(R (R Z6616 u104 104) u116 116),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2207,(R Z7458 u16 16),Z2207,Z2207⟩,Z3173⟩,⟨⟨(R u71 Z387 71),Z5436,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6800,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2418,Z7642,Z2418,Z2418⟩,Z3313⟩,⟨⟨Z679,Z5956,Z679,Z679⟩,⟨Z1507,Z6948,Z1507,Z1507⟩,⟨(R u56 Z2652 56),Z7785,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3670⟩,⟨⟨(R u65 Z866 65),(R Z6331 u16 16),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7318,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u56 Z2874 56),(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5172,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R Z6676 u116 116),Z1136,Z1136⟩,⟨(R u44 Z2242 44),(R Z7482 u16 16),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3203⟩,⟨⟨(R u74 Z492 74),Z5493,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1380 91),Z6834,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2443,Z7675,Z2443,Z2443⟩,Z3375⟩,⟨⟨(R u74 Z710 74),Z6024,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1543,Z6980,Z1543,Z1543⟩,⟨Z2753,(R Z7809 u104 104),Z2753,Z2753⟩,Z3754⟩,⟨⟨(R Z934 u66 66),(R Z6371 u104 104),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1817 u97 97),(R Z7366 u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u121 Z2940 121),(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5321,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u71 Z1182 71),Z6725,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2325,(R Z7514 u104 104),Z2325,Z2325⟩,Z3251⟩,⟨⟨(R u91 Z554 91),(R Z5665 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),Z6869,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2523 121),Z7702,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3517⟩,⟨⟨Z754,Z6082,Z754,Z754⟩,⟨(R u91 Z1590 91),(R Z7011 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2807 56),(R Z7843 u116 116),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3866⟩,⟨⟨Z999,Z6482,Z999,Z999⟩,⟨(R u37 Z1961 37),Z7395,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2980 121),Z4957⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5387,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1233,Z6778,Z1233,Z1233⟩,⟨Z2368,(R Z7545 u104 104),Z2368,Z2368⟩,(R u56 Z3275 56)⟩,⟨⟨Z624,(R Z5763 u36 36),Z624,Z624⟩,⟨(R u21 Z1461 21),Z6920,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u98 Z2586 98),Z7726,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3598⟩,⟨⟨Z812,Z6288,Z812,Z812⟩,⟨Z1644,Z7034,Z1644,Z1644⟩,(R Z2857 u120 120),(R Z4756 u8 8)⟩,⟨⟨(R Z1040 u116 116),(R Z6570 u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2102 121),(R (R Z7430 u16 16) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3100 u116 116),Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5115,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R Z6620 u104 104),Z1107,Z1107⟩,⟨(R Z2219 u108 108),(R (R (R Z7464 u16 16) u104 104) u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3186⟩,⟨⟨Z396,Z5447,Z396,Z396⟩,⟨(R Z1331 u10 10),Z6804,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2429,(R Z7656 u116 116),Z2429,Z2429⟩,Z3317⟩,⟨⟨(R u74 Z698 74),(R Z5972 u16 16),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1512,Z6954,Z1512,Z1512⟩,⟨(R u56 Z2665 56),Z7789,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3692⟩,⟨⟨Z904,(R (R Z6336 u16 16) u116 116),Z904,Z904⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z7337,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,(R u56 Z2878 56),(R Z4810 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5177,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1140,(R Z6694 u116 116),Z1140,Z1140⟩,⟨(R u37 Z2284 37),(R Z7486 u16 16),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3208⟩,⟨⟨(R u74 Z504 74),Z5587,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1384 91),Z6838,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2452 44),Z7679,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3403⟩,⟨⟨(R u74 Z714 74),Z6046,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1549,Z6987,Z1549,Z1549⟩,⟨(R u56 Z2768 56),(R (R Z7813 u104 104) u116 116),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3786⟩,⟨⟨(R u91 Z964 91),Z6390,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),(R Z7372 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2944 121),(R Z4878 u8 8)⟩⟩,⟨⟨⟨Z247,Z5341,Z247,Z247⟩,⟨(R u71 Z1194 71),Z6729,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2342,Z7521,Z2342,Z2342⟩,Z3262⟩,⟨⟨Z560,Z5717,Z560,Z560⟩,⟨(R u91 Z1422 91),Z6873,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2537 u97 97),(R Z7707 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3524⟩,⟨⟨Z760,(R Z6088 u116 116),Z760,Z760⟩,⟨(R u91 Z1597 91),(R Z7015 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2815 56),(R Z7849 u116 116),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3885⟩,⟨⟨Z1005,Z6492,Z1005,Z1005⟩,⟨(R u101 Z1995 101),(R (R Z7403 u16 16) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4964⟩⟩,⟨⟨⟨(R u71 Z343 71),Z5400,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1241,(R Z6784 u16 16),Z1241,Z1241⟩,⟨(R Z2379 u102 102),Z7558,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u56 Z3281 56)⟩,⟨⟨(R Z640 u5 5),Z5789,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1494 u85 85),Z6930,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2600,Z7730,Z2600,Z2600⟩,Z3615⟩,⟨⟨Z820,(R Z6304 u16 16),Z820,Z820⟩,⟨Z1649,(R Z7295 u16 16),Z1649,Z1649⟩,(R u56 Z2862 56),(R Z4761 u8 8)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6584,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2117,(R Z7435 u16 16),Z2117,Z2117⟩,(R u121 Z3132 121),Z5079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5129,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R Z6624 u104 104),Z1111,Z1111⟩,⟨(R u44 Z2226 44),(R Z7474 u16 16),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3194⟩,⟨⟨(R Z429 u10 10),(R Z5465 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u74 Z1349 74),Z6823,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2433,(R Z7661 u104 104),Z2433,Z2433⟩,Z3351⟩,⟨⟨(R u74 Z702 74),(R Z5998 u104 104),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1517,Z6958,Z1517,Z1517⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7794,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3742⟩,⟨⟨Z916,(R Z6342 u16 16),Z916,Z916⟩,⟨(R Z1788 u36 36),Z7342,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2931 121),(R Z4836 u8 8)⟩⟩,⟨⟨⟨Z141,Z5191,Z141,Z141⟩,⟨(R Z1144 u85 85),Z6702,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z2307 101),(R Z7504 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3219⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5601,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1389 91),Z6853,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2477,(R Z7683 u116 116),Z2477,Z2477⟩,Z3447⟩,⟨⟨Z721,Z6058,Z721,Z721⟩,⟨(R u27 Z1554 27),Z6991,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2788,(R Z7817 u104 104),Z2788,Z2788⟩,Z3816⟩,⟨⟨(R u91 Z973 91),Z6452,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7376 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2950 57),(R Z4887 u8 8)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5366,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u56 Z1208 56),Z6767,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2351 u38 38),(R Z7535 u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u74 Z592 74),Z5731,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1426 91),Z6877,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2556,(R Z7711 u104 104),Z2556,Z2556⟩,Z3547⟩,⟨⟨(R u71 Z768 71),Z6096,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1628,Z7026,Z1628,Z1628⟩,Z2845,Z4131⟩,⟨⟨Z1021,(R Z6503 u104 104),Z1021,Z1021⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z7408 u16 16),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u121 (R u91 Z3038 91) 121),(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z5405,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R Z1251 u120 120),(R (R Z6789 u16 16) u116 116),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2403,(R Z7563 u116 116),Z2403,Z2403⟩,Z3291⟩,⟨⟨Z645,Z5820,Z645,Z645⟩,⟨(R Z1499 u85 85),(R Z6937 u16 16),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2641 u116 116),(R Z7771 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3645⟩,⟨⟨Z825,(R Z6316 u16 16),Z825,Z825⟩,⟨Z1653,(R Z7301 u16 16),Z1653,Z1653⟩,(R u56 Z2866 56),(R Z4786 u8 8)⟩,⟨⟨Z1095,Z6592,Z1095,Z1095⟩,⟨(R u98 (R u74 Z2152 74) 98),(R (R Z7440 u16 16) u116 116),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R u121 Z3142 121),Z5085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28621 ok28621)
