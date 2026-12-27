import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s39093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 17180917820) (lf 57349)) (node (lf 15369412781) (lf 963880284506996808) (lf 15369412781) (lf 15369412781)) (node (lf 1646665) (lf 1135039059036438572) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590572) (lf 8191075019440519381000) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206980094170578948) (lf 3277151) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702695) (lf 131951999713310) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 1117024664016584800) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 8781370831999322030092) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 16107307075) (lf 3825475609) (lf 3825475609)) (node (lf 1564851) (lf 7379400274593406222360) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861148) (lf 107764152565774) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419804) (lf 129749620326414) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 34636831121423) (lf 1026927928699289640) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592303) (lf 1117024659453181980) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 2023504) (lf 17248821469) (lf 17248821469)) (node (lf 141304224555201) (lf 96767761055776) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1089541) (lf 3522871) (lf 9445723865418042146884) (lf 1089541)) (node (lf 11745419399) (lf 1008923977362178134) (lf 11745419399) (lf 11745419399)) (node (lf 1925325) (lf 1080989266974900276) (lf 1925325) (lf 1925325)) (node (lf 8855504637150434525356) (lf 8117450172732132589576) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593097067773902854) (lf 3342701) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1369129474381414440) (lf 131952939237420) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711868629) (lf 806221308240166920) (lf 16711868629) (lf 16711868629)) (node (lf 16712114405) (lf 8191237151226128269324) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957988797898440714) (lf 1026927927625547800) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825541145) (lf 6862900449926877265948) (lf 3825541145) (lf 3825541145)) (node (lf 9298154428528259072156) (lf 12013748250) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1139548161054703836) (lf 129749620490254) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999903581619609750) (lf 1116999921515298860) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819226783) (lf 9150539910550412492830) (lf 12819226783) (lf 12819226783)) (node (lf 15906676963) (lf 120958292295760) (lf 15906676963) (lf 15906676963)) (node (lf 3514795) (lf 129753110380576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 130857722298476) (lf 2617368583)) (node (lf 101716705222793) (lf 1117018065000661092) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 9150593972437638709312) (lf 6376005711) (lf 6376005711)) (node (lf 132507191861423) (lf 8781641045777941495816) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607913) (lf 900825488254632000) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950489) (lf 990890333439754248) (lf 16711950489) (lf 16711950489)) (node (lf 2023639) (lf 8707854071681992327180) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521691) (lf 1008913529384468508) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 9297933718055750565916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 1062947929088426016) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106302) (lf 7231916395095520575514) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357631641) (lf 900827139937992756) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228421268288241696) (lf 9371846801737359360040) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6913040457) (lf 76974940848136) (lf 6913040457) (lf 6913040457)) (node (lf 3260687) (lf 1062946276330930224) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110510650499205) (lf 3342673) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906250925) (lf 711654512695427100) (lf 15906250925) (lf 15906250925)) (node (lf 6107603027) (lf 8486529204579442917448) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837104) (lf 6493947545257412608012) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2080579607) (lf 107212853870620) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 1135023663994601556) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 882803942651101196) (lf 16846135515) (lf 16846135515)) (node (lf 16980598971) (lf 10737680398) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 1008913529518686238) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 9298023790048298139676) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332689952801) (lf 2023484) (lf 53332689952801) (lf 53332689952801)) (node (lf 14167680481138641207360) (lf 8781532969282489057306) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 123705863905425) (lf 1035935129162006586) (lf 123705863905425) (lf 123705863905425)) (node (lf 1614019) (lf 7084387488397454164012) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 1071931485486956552) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 1071953475720052784) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3326257) (lf 122058944790596) (lf 90119)) (node (lf 125356406571176) (lf 131954818703432) (lf 125356406571176) (lf 125356406571176)) (node (lf 5436416009) (lf 9372080991117006307372) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639781) (lf 7231916385199915925512) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 95117487743109) (lf 3408225) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458762415) (lf 783718703803252776) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443416773) (lf 9372063005305799114848) (lf 16443416773) (lf 16443416773)) (node (lf 1728691) (lf 792710505600253964) (lf 1728691) (lf 1728691))) (node (node (lf 10268893321) (lf 139651064135806) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 1080959578281459736) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 12013142030) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792886373586534460) (lf 990899676335603726) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614550798358) (lf 1135014319756378152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 7822176178857304195102) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564941984) (lf 14898937907) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303419248833) (lf 882793492458733600) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 106501) (lf 3473723) (lf 14764703824) (lf 106501)) (node (lf 1384489) (lf 1117010368419266646) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 9150539925943575281722) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3342703) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318524493969) (lf 837768496401563700) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101255833) (lf 1112473779482869768) (lf 15101255833) (lf 15101255833)) (node (lf 16980549845) (lf 9395896332) (lf 16980549845) (lf 16980549845))) (node (node (lf 102814874558611) (lf 1135014318682636312) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622761) (lf 7379454319987958022172) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 990890334647713818) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747998) (lf 1062970465587003406) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 53328528793629) (lf 878307492130979886) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356260913) (lf 1135039058096914462) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906676933) (lf 129750358917200) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 999887084515360800) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1062970465587003472) (lf 1122313)) (node (lf 15704899756) (lf 1117019164512288870) (lf 15704899756) (lf 15704899756)) (node (lf 6375989263) (lf 1135039060378615872) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017742) (lf 9445804897225986129928) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704491027) (lf 3416479) (lf 5704491027) (lf 5704491027)) (node (lf 8855301943827497320616) (lf 1135012668878323776) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867253227672) (lf 1152996279987888136) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114361) (lf 8781650055176219508748) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537051025421) (lf 1116999920441557020) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004372998078618) (lf 6862999529118679597084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 11811577904) (lf 140202699579551) (lf 140202699579551)) (node (lf 2105473) (lf 8707655920994969059354) (lf 2105473) (lf 2105473))) (node (node (lf 88521357598865) (lf 1026927929504596020) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691323553) (lf 1080989266169593896) (lf 106115691323553) (lf 106115691323553)) (node (lf 6912811049) (lf 8707493781512778776584) (lf 6912811049) (lf 6912811049)) (node (lf 3195157) (lf 8191237171017337569328) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110512261177481) (lf 3408215) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686285) (lf 1008892088102420508) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 1080990367828721736) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 693631313797922828) (lf 958515) (lf 958515))) (node (node (lf 10671562903) (lf 107214061830190) (lf 10671562903) (lf 10671562903)) (node (lf 134152768102578) (lf 1144037460319125600) (lf 134152768102578) (lf 134152768102578)) (node (lf 14967070875) (lf 16577036300) (lf 14967070875) (lf 14967070875)) (node (lf 16846119099) (lf 1062937480237678606) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 131954482855966) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 1080973872201269276) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313249) (lf 13153894451) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002305) (lf 129752707727386) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8264866511433774596240) (lf 900827140743299136) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 55531042054213) (lf 9371810775139363586092) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943843) (lf 84671522357256) (lf 16040943843) (lf 16040943843)) (node (lf 3178785) (lf 8707863098672456384560) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 990899676335702084) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 963886881576763476) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 7084387492795500675124) (lf 745551) (lf 745551)) (node (lf 139104396091597) (lf 8781442887394336833544) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1116985076229275688) (lf 1450033) (lf 1450033)) (node (lf 1540295949585891350) (lf 1117024664285020260) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8121131109) (lf 8781442889593360089100) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393353) (lf 878297595049787416) (lf 12416393353) (lf 12416393353)) (node (lf 2023575) (lf 7822284261949826400280) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 130853897093134) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719085) (lf 655374) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606352326811) (lf 878307491996762156) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341855) (lf 9297933719155262193694) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 16577822828) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506746634698944) (lf 107762877497376) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1122437) (lf 3309885) (lf 17180917840) (lf 1122437)) (node (lf 3825541129) (lf 131956428505099) (lf 3825541129) (lf 3825541129)) (node (lf 14832738501) (lf 9150485886046581620800) (lf 14832738501) (lf 14832738501)) (node (lf 13503516619794991923246) (lf 140746616209416) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 87970662154376) (lf 3539315) (lf 87970662154376) (lf 87970662154376)) (node (lf 132503030849681) (lf 1135006071808557108) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101239497) (lf 882803942382665736) (lf 15101239497) (lf 15101239497)) (node (lf 16443416757) (lf 130851279847436) (lf 16443416757) (lf 16443416757))) (node (node (lf 981871590655615122) (lf 878296495806578716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526425) (lf 9150341751067296202780) (lf 12953526425) (lf 12953526425)) (node (lf 52232909938719) (lf 10737836064) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358985951) (lf 1153043558988234766) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 35736342732825) (lf 1026927929101942830) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221944865) (lf 7822257249148155150376) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449927779) (lf 1112511168515915868) (lf 7449927779) (lf 7449927779)) (node (lf 3195149) (lf 8191345248612301635616) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152083657170950) (lf 3260747) (lf 1071978764487606352) (lf 9740205152083657170950)) (node (lf 1417261) (lf 138554572824700) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 9372081002112122585152) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762097385646) (lf 882782497342078988) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704687641) (lf 3383707) (lf 5704687641) (lf 5704687641)) (node (lf 8855301943827363070096) (lf 1026930675867746376) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1794139) (lf 806229005090111500) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 882790193923571726) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093911069) (lf 878296495940796446) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311931) (lf 9297969746852769595420) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161129118) (lf 135801497845808) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808609) (lf 84667764539418) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123708011454623) (lf 1135014320561684532) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 1117024660258488360) (lf 141300197630113) (lf 141300197630113)) (node (lf 8120770601) (lf 720650709317566472) (lf 8120770601) (lf 8120770601)) (node (lf 3375385) (lf 120958090969136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7379454313395251101828) (lf 3178845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 1134992877669023772) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1135039060915486792) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007267) (lf 6493974566855176880140) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 109964250185800) (lf 14429642899) (lf 14429642899)) (node (lf 974887) (lf 131956831551590) (lf 974887) (lf 974887)) (node (lf 68725987057755) (lf 999897532962947084) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019293) (lf 11811553294) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120957017759898) (lf 878296496611885096) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723570745373) (lf 9298113862040845713436) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450596896) (lf 107764152664132) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304358904033) (lf 999883785980477466) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8265006124671490523280) (lf 1026927930309902400) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 97926681115941660810297348) (lf 8265105209906579554348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056427) (lf 8707556831907562078216) (lf 2056427) (lf 2056427)) (node (lf 3359011) (lf 1062957271447273532) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1153029265336959044) (lf 1204359)) (node (lf 6912598055) (lf 131955624009812) (lf 6912598055) (lf 6912598055)) (node (lf 12175328519692063621130) (lf 9371810779537410097204) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127590573) (lf 1062924286098374664) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828892453732493) (lf 3195245) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35737416605737) (lf 837764098355052588) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631447) (lf 1135043461646352504) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566549) (lf 1071933684510588940) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738740763) (lf 900827138058944536) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639541) (lf 1080987066072563736) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344076) (lf 98416625942554) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872513900345131228) (lf 15972810766) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 855771900802187414) (lf 1026927928967725100) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17114341567) (lf 1080966175753977886) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 17180917811) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 8781532972581023940640) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3440961) (lf 140752253354076) (lf 1613957)) (node (lf 97318121824393) (lf 1135030264486920288) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 9150539929242110165056) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735783) (lf 1071931485487497224) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 792721505079361672) (lf 3424633) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751766673) (lf 131953878761530) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295834777) (lf 16577003528) (lf 14295834777) (lf 14295834777)) (node (lf 974935) (lf 1062926485121794060) (lf 974935) (lf 974935))) (node (node (lf 1286173) (lf 878307490923020316) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 7379472334386467536924) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 98417028759584) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358756543) (lf 87971265249306) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625612834976808796184) (lf 1135014320159031342) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862534689) (lf 8412616109902717845544) (lf 70922862534689) (lf 70922862534689)) (node (lf 135255434215590) (lf 5682227753418909384712) (lf 135255434215590) (lf 135255434215590)) (node (lf 3326221) (lf 9445732852826087604256) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499207) (lf 3211601) (lf 9445732885811436437596) (lf 110510650499207)) (node (lf 59927477723149) (lf 1144052856904466556) (lf 59927477723149) (lf 59927477723149)) (node (lf 184724396580942) (lf 1080987069293789256) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363505) (lf 999876089398542348) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182981059645553180690) (lf 3539327) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 417827) (lf 1135017066924834888) (lf 417827) (lf 417827)) (node (lf 6376087635) (lf 76969840893964) (lf 6376087635) (lf 6376087635)) (node (lf 8523833403) (lf 1071941381091704846) (lf 8523833403) (lf 8523833403))) (node (node (lf 51131384602653) (lf 878307491057238046) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064438813) (lf 9297996768450533867548) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690051153) (lf 107764152565820) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590849) (lf 882790194729222170) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 106113677893777) (lf 954870335869190202) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231053472) (lf 6862999537914772619308) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7449976939) (lf 74772159512584) (lf 7449976939) (lf 7449976939)) (node (lf 3162395) (lf 140749300564016) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106507) (lf 3293533) (lf 106507) (lf 106507)) (node (lf 61026049777679) (lf 864777999537930270) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852499029) (lf 1080987070099095636) (lf 7852499029) (lf 7852499029)) (node (lf 2023651) (lf 720652911562194956) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 123158389719136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 1135043455203901560) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 135800021008398) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 1071953475719790606) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1302559) (lf 900827139132686376) (lf 1302559) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 1080989265364287516) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123710025212065) (lf 1112511166905303108) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224751841) (lf 8191345245313766752282) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15369347241) (lf 1116999922857476160) (lf 15369347241) (lf 15369347241)) (node (lf 7822338331541218279556) (lf 9371954890327439704108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792429613) (lf 7231844327605877866504) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440941) (lf 14764703804) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 1062970465587003452) (lf 90117)) (node (lf 15369347205) (lf 1008916280780783688) (lf 15369347205) (lf 15369347205)) (node (lf 5436416069) (lf 1144046258291195948) (lf 5436416069) (lf 5436416069)) (node (lf 1639378441399468076) (lf 8707583853505326350344) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1206988890263601156) (lf 3318163) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12819243183) (lf 1116979578671136798) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785989) (lf 1135039062526099552) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 792710504258076684) (lf 2056371) (lf 2056371))) (node (node (lf 10330428900450345598984) (lf 16107724944) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466535) (lf 1080949682676662296) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 417806) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419772) (lf 130849266171918) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52229017165839) (lf 1035935127954047016) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592287) (lf 1135039057962696732) (lf 4362592287) (lf 4362592287)) (node (lf 15101304993) (lf 14764703795) (lf 15101304993) (lf 15101304993)) (node (lf 141303956250849) (lf 792721500716531744) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 872488965) (lf 3359035) (lf 8707863109667572662340) (lf 872488965)) (node (lf 15503581351) (lf 1026938375871692886) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 1080969476167958586) (lf 1695939) (lf 1695939)) (node (lf 9298240007368015970476) (lf 8191237149027105013768) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593105863866925062) (lf 3162479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751783085) (lf 900815592649981998) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150809) (lf 1112466082901360648) (lf 14430150809) (lf 14430150809)) (node (lf 16712114389) (lf 8707745985290935238668) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421711769747) (lf 1035935126880305176) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 1080950782456741916) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976408625308) (lf 16577151002) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153060609204256988) (lf 130849266335758) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 999903581552459926) (lf 1135014320024813612) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 1080987066475216926) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 135804450734160) (lf 15369789637) (lf 15369789637)) (node (lf 3547567) (lf 130852622024736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 140753327095916) (lf 10134560903)) (node (lf 828759099802173576) (lf 1135032463510175844) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449747535) (lf 9298167925027583557696) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452495) (lf 8707863076682223829000) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 132503030800529) (lf 1008911879311720512) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711753881) (lf 999897532694511624) (lf 16711753881) (lf 16711753881)) (node (lf 2039929) (lf 8781641047976964751372) (lf 2039929) (lf 2039929))) (node (node (lf 1946378253) (lf 1026927927893983260) (lf 1946378253) (lf 1946378253)) (node (lf 12819325083) (lf 7379481341585722294300) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862863) (lf 882802288551682096) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099733975230) (lf 96767358402586) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88521357631633) (lf 954870335466537012) (lf 88521357631633) (lf 88521357631633)) (node (lf 96718788228421268288176160) (lf 1080987067146305576) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6913040425) (lf 630578719991365640) (lf 6913040425) (lf 6913040425)) (node (lf 3293455) (lf 107763951239216) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001325701) (lf 3490133) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417357) (lf 756690508969213980) (lf 1417357) (lf 1417357)) (node (lf 14430150867) (lf 1080989268317077576) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541424) (lf 693631312455745548) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5838675991) (lf 107212988088350) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 131956428898400) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 882782500765073420) (lf 14832853147) (lf 14832853147)) (node (lf 17114816747) (lf 87966299193358) (lf 17114816747) (lf 17114816747))) (node (node (lf 85837127663781805736280076) (lf 1026927928028200990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311925) (lf 9371810766343270563868) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329633) (lf 135804450734140) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304359002361) (lf 10335420442) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 123708011454617) (lf 131954483085370) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 1080969475228434476) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 1152996279987585032) (lf 15906726115) (lf 15906726115)) (node (lf 3359007) (lf 8191345257408394657840) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 129755526299716) (lf 155655)) (node (lf 125355869667460) (lf 1117002671837872200) (lf 125355869667460) (lf 125355869667460)) (node (lf 13490495625) (lf 1080966176827719726) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 96766150443016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293082253) (lf 3440993) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 837761899331797032) (lf 16040452263) (lf 16040452263)) (node (lf 134705007206597) (lf 9372081019704308629600) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056518695862450) (lf 8117360102938608271372) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715631349897) (lf 878287699444989976) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023615) (lf 7084360455804573614104) (lf 2023615) (lf 2023615)) (node (lf 121510733455517) (lf 120958292295694) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224768237) (lf 999906875724562446) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86441664369572614550765582) (lf 1144021519011135528) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 7895981169550786134046) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 14899634270) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171700960) (lf 10737909792) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 14898937936) (lf 4630618117)) (node (lf 2751782921) (lf 1144031966183538774) (lf 2751782921) (lf 2751782921)) (node (lf 1925315) (lf 1080987068354265146) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 122054918258696) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 97316510998665) (lf 3482023) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849705) (lf 864790094165835828) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868617) (lf 74770817638408) (lf 16711868617) (lf 16711868617)) (node (lf 16980549813) (lf 120955675049996) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073885339) (lf 1144021517937393688) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 8412471988117571960860) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 1062947928685772826) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634747966) (lf 1071977664975962126) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 35736342749209) (lf 900827139535339566) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862583841) (lf 1144046257351671838) (lf 70922862583841) (lf 70922862583841)) (node (lf 16443547845) (lf 130853897093200) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 1062937480238071840) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098481635332) (lf 3342661) (lf 1071977664975962192) (lf 9740061028098481635332)) (node (lf 128655344124076) (lf 1135033563021803622) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449731087) (lf 1144046259633373248) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017710) (lf 720652908340822028) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3557007385) (lf 3441021) (lf 3557007385) (lf 3557007385)) (node (lf 8855234388183685070992) (lf 1144019868133081152) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117010369560772760) (lf 1152996279988445192) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17249018041) (lf 9445732841830971326476) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237069837) (lf 1135014318951071772) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 7084360458003596869660) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194702) (lf 12013928496) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 8781442897289941483546) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677910169) (lf 1035935128759353396) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 9150611973642008690728) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121000009) (lf 8781280757807751200776) (lf 8121000009) (lf 8121000009)) (node (lf 3227925) (lf 8707746005082144538672) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906250925) (lf 1026906486611935260) (lf 15906250925) (lf 15906250925)) (node (lf 14430134419) (lf 9150620998433449492552) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 8117261023746805940236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893319) (lf 107214464483380) (lf 10268893319) (lf 10268893319)) (node (lf 516153) (lf 131956697333860) (lf 516153) (lf 516153)) (node (lf 14698569883) (lf 98415686582284) (lf 14698569883) (lf 14698569883)) (node (lf 9372081034554964132026) (lf 1071944679626637326) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506840682637) (lf 1116999920575774750) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 9150485866255372320796) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010214945) (lf 13154803780) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358969585) (lf 130852219371546) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8265006124671624773784) (lf 954870336271843392) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11953940565910847266882) (lf 1080973873275011116) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16846282987) (lf 693629114774667272) (lf 16846282987) (lf 16846282987)) (node (lf 3211553) (lf 8781650074967428808752) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 999906875724660804) (lf 1106053)) (node (lf 3154452519) (lf 1008922877850550356) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 7822284277342989189172) (lf 876623) (lf 876623)) (node (lf 139104396091565) (lf 882780298319200264) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774704907479523460) (lf 3211625) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189365801) (lf 1134999474738790440) (lf 26941189365801) (lf 26941189365801)) (node (lf 1540295950055694358) (lf 1135039062794535012) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 8121131093) (lf 882782497342455820) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635278472) (lf 878300893584719896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361316282518) (lf 1080969473886257176) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218701) (lf 140749501890574) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719069) (lf 14764703758) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606352326807) (lf 900827139401121836) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575611) (lf 9371720695450234617886) (lf 12953575611) (lf 12953575611)) (node (lf 1053968771944571074) (lf 15972810803) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 9482770504547611443392) (lf 882793493264105504) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 122060555403356) (lf 13221568645)) (node (lf 10920724719606218145800) (lf 131956428505155) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906480325) (lf 9298059838636526469184) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538449985582) (lf 990866690986868744) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 96766755176584) (lf 3252619) (lf 96766755176584) (lf 96766755176584)) (node (lf 106114751766697) (lf 864793392700719162) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950549) (lf 9127223304) (lf 16711950549) (lf 16711950549)) (node (lf 991351) (lf 140746884644876) (lf 991351) (lf 991351))) (node (node (lf 981886983952629915) (lf 878297595318222876) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711688377) (lf 6641602571436743295004) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 12013797408) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358985919) (lf 1071986461069115406) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 53328528777241) (lf 1035935128356700206) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862567473) (lf 8265006128515753967656) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143526567) (lf 1062970470351863900) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244301) (lf 8781641058972081029152) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083657170948) (lf 3293515) (lf 1153043558988234832) (lf 9740205152083657170948)) (node (lf 33538393350157) (lf 139654084452478) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513262256791076936) (lf 1080980472223924296) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372022478413690945710) (lf 9395355660) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704687645) (lf 3408255) (lf 5704687645) (lf 5704687645)) (node (lf 1466419) (lf 1035937875122503752) (lf 1466419) (lf 1466419)) (node (lf 6376104027) (lf 1112473779751305228) (lf 6376104027) (lf 6376104027)) (node (lf 8389615675) (lf 10334978062) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241394717) (lf 878297595452440606) (lf 6241394717) (lf 6241394717)) (node (lf 33539064504365) (lf 7084387479601361141788) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918370892693662) (lf 999895880608145456) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808577) (lf 990876586591354906) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88521223381137) (lf 1144021519816441908) (lf 88521223381137) (lf 88521223381137)) (node (lf 869299194036617376) (lf 1135039058768003112) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1621351947657871400) (lf 74770817335304) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3408153) (lf 122057602613296) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7379454317793297612932) (lf 3195229) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 1144000076923781148) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241820755) (lf 1144046260170244168) (lf 6241820755) (lf 6241820755)) (node (lf 2007251) (lf 720652910220017676) (lf 2007251) (lf 2007251))) (node (node (lf 10671546503) (lf 116557896908867) (lf 10671546503) (lf 10671546503)) (node (lf 974871) (lf 136355549151352) (lf 974871) (lf 974871)) (node (lf 51133398294557) (lf 1112511163147206668) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558125) (lf 96762392346638) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 990879889489084556) (lf 878297596123529256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 95507501207548606221221916) (lf 1080981568782778396) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12987084341976316379168) (lf 135802840023108) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304358904001) (lf 1062934181703188506) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1306097771362959395) (lf 1035935129564659776) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 11953940565910645915652) (lf 1080981569856520236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 8781343808202534502408) (lf 1941613) (lf 1941613)) (node (lf 3457315) (lf 1071964470836232252) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 8191345268403510935620) (lf 1597575)) (node (lf 11745435815) (lf 1117009268907638868) (lf 11745435815) (lf 11745435815)) (node (lf 1695949) (lf 1080973873811882036) (lf 1695949) (lf 1695949)) (node (lf 130307497500845) (lf 1071931485487333384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828892453707908) (lf 3244397) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369121227842879528) (lf 864785696119324716) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553951382) (lf 1144050660901109880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566517) (lf 107761535320076) (lf 8389566517) (lf 8389566517))) (node (node (lf 85231410240267290920763402) (lf 954870333587488792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 1080990364607496216) (lf 4362543145) (lf 4362543145)) (node (lf 8265136760400524181660) (lf 135800021286938) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153060609606975724) (lf 17180917774) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 999887088878043286) (lf 1035935128222482476) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12819325103) (lf 8265006123018195828766) (lf 12819325103) (lf 12819325103)) (node (lf 7852564549) (lf 17181335680) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 10738073632) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3506497) (lf 129757271130206) (lf 1105927)) (node (lf 12416589993) (lf 1144037463741677664) (lf 12416589993) (lf 12416589993)) (node (lf 15906480269) (lf 9371900858127027437632) (lf 15906480269) (lf 15906480269)) (node (lf 132507192058031) (lf 1152996279988125704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 1116994971833925690) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711852185) (lf 74772159815688) (lf 16711852185) (lf 16711852185)) (node (lf 2040055) (lf 1071933684510752780) (lf 2040055) (lf 2040055))) (node (node (lf 2214830107) (lf 900827138327379996) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405299277976) (lf 7822194192156302082076) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 135800424103968) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824415) (lf 720660608143589402) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10625756950164884652056) (lf 1144021519413788718) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862469153) (lf 8486403086197690269736) (lf 70922862469153) (lf 70922862469153)) (node (lf 135255904018598) (lf 5903588682303826657288) (lf 135255904018598) (lf 135255904018598)) (node (lf 3162383) (lf 9445804910420125663264) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92919001325703) (lf 3244369) (lf 9445804944504986124382) (lf 92919001325703)) (node (lf 1351139265865973805) (lf 702645114417414168) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 184724396580936) (lf 9150593976835685220424) (lf 184724396580936) (lf 184724396580936)) (node (lf 141303419347121) (lf 1062926485121253388) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645553131524) (lf 3211649) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 417811) (lf 1144024266179592264) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 98415686418444) (lf 6376087579) (lf 6376087579)) (node (lf 17114833147) (lf 792721498568917006) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878285) (lf 900827138461597726) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860077) (lf 7379562406379015110684) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329693) (lf 135802839924796) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889394241) (lf 8117450182627737239578) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123705863938193) (lf 963877535123947578) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933327044768) (lf 7084360466799689891884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315742819) (lf 990866690986328072) (lf 7315742819) (lf 7315742819)) (node (lf 3195163) (lf 990888681219424304) (lf 3195163) (lf 3195163)))) (node (node (node (lf 122891) (lf 3342685) (lf 122891) (lf 122891)) (node (lf 61027123585039) (lf 900806796556959774) (lf 61027123585039) (lf 61027123585039)) (node (lf 7852433477) (lf 1080987070233313366) (lf 7852433477) (lf 7852433477)) (node (lf 2023635) (lf 8117288045344570212364) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 125357412974692) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 1144050654458658936) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 98418102239246) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 107756703416334) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022454287) (lf 954870334661230632) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 9150611967044938924060) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17248821471) (lf 655411) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751809) (lf 9445723842328297963546) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15369412777) (lf 1135014321366990912) (lf 15369412777) (lf 15369412777)) (node (lf 8412634141899923931268) (lf 1080989266438029356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399517284) (lf 87970057289736) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359023) (lf 14898937916) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 13153992772) (lf 155653)) (node (lf 15369412741) (lf 1026930679290298440) (lf 15369412741) (lf 15369412741)) (node (lf 44535120437257) (lf 9298276000423524368428) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873125) (lf 8781370829800298774536) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1206988891270258698) (lf 3342687) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040468655) (lf 1144001176435408926) (lf 16040468655) (lf 16040468655)) (node (lf 14832804037) (lf 1144046261780856928) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 7231916387398939181068) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 136352529252472) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 1080956279746527256) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 1466382) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658288700) (lf 13153894414) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044242358287) (lf 131954482937896) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523358271) (lf 1144046257217454108) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474209) (lf 14765416540) (lf 141302345474209) (lf 141302345474209)) (node (lf 141303956250817) (lf 8707655924293503942688) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 73733) (lf 3391803) (lf 8781650085962545086532) (lf 73733)) (node (lf 15503515783) (lf 1035945575126450262) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 9371846811632964010042) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 8781532959386884407304) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105864873598986) (lf 3285391) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524526737) (lf 1026916382216585262) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101255881) (lf 98415417606152) (lf 15101255881) (lf 15101255881)) (node (lf 16712114357) (lf 8781532961585907662860) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008792731) (lf 131954482806808) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 9297870667660967264284) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 98416626106394) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 140746078945294) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 878300895061114926) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 122057803939920) (lf 134706081079493) (lf 134706081079493)) (node (lf 3383707) (lf 140748226822176) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 140753461313646) (lf 11208302727)) (node (lf 12550791341) (lf 1144039662764933220) (lf 12550791341) (lf 12550791341)) (node (lf 5436465167) (lf 9371954901322555981888) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452463) (lf 8781650052977196253192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 945853788618670227) (lf 3375485) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132504104607889) (lf 131954281414720) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253227720) (lf 1062947927477813256) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 13872528070710259515448) (lf 9445723834631716569100) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4093878299) (lf 1035935127148740636) (lf 4093878299) (lf 4093878299)) (node (lf 138001528610971) (lf 7895990175650529263644) (lf 138001528610971) (lf 138001528610971)) (node (lf 123710025097375) (lf 882803945067020336) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445881518900173848766) (lf 792718202181648410) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 106113677910173) (lf 963877534721294388) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 9298167911833444024360) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121016393) (lf 8117197971152999383048) (lf 8121016393) (lf 8121016393)) (node (lf 3326223) (lf 882802289357127728) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92919001391241) (lf 3539285) (lf 92919001391241) (lf 92919001391241)) (node (lf 1941677) (lf 864776900026302492) (lf 1941677) (lf 1941677)) (node (lf 14698586323) (lf 9150611991234194735176) (lf 14698586323) (lf 14698586323)) (node (lf 140753663525040) (lf 7231817308207136849932) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5838725143) (lf 107213659177000) (lf 5838725143) (lf 5838725143)) (node (lf 4094107701) (lf 1117015862554853472) (lf 4094107701) (lf 4094107701)) (node (lf 14967070931) (lf 9395658764) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 990879885126008846) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521223397517) (lf 1035935127282958366) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221912093) (lf 8412616103305648078876) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313297) (lf 129754385449020) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002353) (lf 120956614574106) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 123708011454609) (lf 1116999922454822970) (lf 123708011454609) (lf 123708011454609)) (node (lf 1859779) (lf 9150449846254446313516) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 693629113432489992) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 8707854091473201627184) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 130855037943876) (lf 548871)) (node (lf 125356406538372) (lf 1135017070347386952) (lf 125356406538372) (lf 125356406538372)) (node (lf 13490487432) (lf 9150422825756193669166) (lf 13490487432) (lf 13490487432)) (node (lf 132507057823949) (lf 792708306576998408) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112710479126669) (lf 3490145) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 900812294115098664) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364932) (lf 1080990369707769956) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 8191147079233580695564) (lf 2007157) (lf 2007157))) (node (node (lf 10805780617) (lf 878288798956634136) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 7379508360984463310872) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 122057803939854) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768221) (lf 1062957271447273486) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357615255) (lf 878300894926897196) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228243487) (lf 8264916051025648255006) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 16577708126) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700928) (lf 990879885126238240) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 565253) (lf 3522875) (lf 15838576720) (lf 565253)) (node (lf 3825606697) (lf 1026943873429831776) (lf 3825606697) (lf 3825606697)) (node (lf 1925339) (lf 1080989267377553466) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 129751499767816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97317584773261) (lf 3391859) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783057) (lf 900818891184865332) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430052505) (lf 98415417982984) (lf 14430052505) (lf 14430052505)) (node (lf 16443547861) (lf 122055186694156) (lf 16443547861) (lf 16443547861))) (node (node (lf 120409073868947) (lf 878288799225069596) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 8486258964412544385052) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 1112518860668239898) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634616894) (lf 1062971565098647566) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53328528793625) (lf 954870335063883822) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222010417) (lf 1080958479843557416) (lf 35738222010417) (lf 35738222010417)) (node (lf 1099008066820260036) (lf 135805658841168) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326217) (lf 1071944679627030560) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205143286557491204) (lf 3162443) (lf 1153042459476590672) (lf 9740205143286557491204)) (node (lf 15704998060) (lf 1144040762276560998) (lf 15704998060) (lf 15704998060)) (node (lf 16040845519) (lf 9298276011418640646208) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 792710503452491788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704491033) (lf 3539325) (lf 5704491033) (lf 5704491033)) (node (lf 8855301943827497320592) (lf 963880281084444744) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867253129368) (lf 98415686041612) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1153058410315284664) (lf 792718200033984526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569883) (lf 1144021518205829148) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 7379508363183486566428) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265145767599913156766) (lf 11812134960) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841377) (lf 882790193923850266) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 106113677910161) (lf 131954483036212) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115288670369) (lf 1080990365681238056) (lf 106115288670369) (lf 106115288670369)) (node (lf 8120999977) (lf 9445363544462503018504) (lf 8120999977) (lf 8120999977)) (node (lf 3277077) (lf 8781532981377116962864) (lf 3277077) (lf 3277077)))) (node (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 131951865495580) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 9371981927318366765128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 8191048000041778364428) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 107214867136570) (lf 14429659287) (lf 14429659287)) (node (lf 516119) (lf 1117018061578109028) (lf 516119) (lf 516119)) (node (lf 16846119067) (lf 135799081926668) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 1153009474127265806) (lf 2072701) (lf 2072701))) (node (node (lf 87971467575436) (lf 1135014319085289502) (lf 87971467575436) (lf 87971467575436)) (node (lf 68723570810925) (lf 9298059818845317169180) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738600452128) (lf 13154312260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304358969569) (lf 140747824168986) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8265006124671624773776) (lf 963877535526600768) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953868501719538221060) (lf 9371846803936382615596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1958123) (lf 8117261021547782684680) (lf 1958123) (lf 1958123)) (node (lf 3277089) (lf 13153894460) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1062957271447371844) (lf 1204357)) (node (lf 6912548903) (lf 1026937276360065108) (lf 6912548903) (lf 6912548903)) (node (lf 647179) (lf 1080969475765305396) (lf 647179) (lf 647179)) (node (lf 132507057627309) (lf 9127297032) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918820095555379332) (lf 3309929) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35737416622125) (lf 1144006673993547816) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038163) (lf 1117024664419237990) (lf 14967038163) (lf 14967038163)) (node (lf 8121131061) (lf 9395732492) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 878304192119652376) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 1080973871932833816) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 806241100657721370) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 14898937870) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122608365609119) (lf 954870334929666092) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575599) (lf 1080959578684112926) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 15973376110) (lf 1876069) (lf 1876069)) (node (lf 9482761497348356702400) (lf 8117450185926272122912) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1155205) (lf 3375425) (lf 129757136912476) (lf 1155205)) (node (lf 11879653543) (lf 131956429316192) (lf 11879653543) (lf 11879653543)) (node (lf 13758931085) (lf 9371846814931498893376) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538181550126) (lf 999873890375827464) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 96767761850508) (lf 3375481) (lf 96767761850508) (lf 96767761850508)) (node (lf 97318390276241) (lf 900822189719748666) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101239449) (lf 12013600776) (lf 15101239449) (lf 15101239449)) (node (lf 1040503) (lf 990868890010124300) (lf 1040503) (lf 1040503))) (node (node (lf 981886983818403986) (lf 878300893853155356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416524441) (lf 6862963500321660567580) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 10738393120) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 1153052355081388046) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53330676293661) (lf 131954482987054) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862567457) (lf 9150449844055423057960) (lf 70922862567457) (lf 70922862567457)) (node (lf 135255904018658) (lf 1062971569863491678) (lf 135255904018658) (lf 135255904018658)) (node (lf 3260685) (lf 9445723845626832846880) (lf 3260685) (lf 3260685)))) (node (node (node (lf 84122371432583) (lf 3342667) (lf 1071986461069115472) (lf 84122371432583)) (node (lf 59927477755949) (lf 1135043458626453624) (lf 59927477755949) (lf 59927477755949)) (node (lf 1513262256791076936) (lf 9371900862525073948744) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419363565) (lf 76971182768140) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182836931263069306884) (lf 3441023) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 434227) (lf 131954818285640) (lf 434227) (lf 434227)) (node (lf 6241869907) (lf 1112477078286237708) (lf 6241869907) (lf 6241869907)) (node (lf 8523833451) (lf 84667764260878) (lf 8523833451) (lf 8523833451))) (node (node (lf 33537319477261) (lf 878300893987373086) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 7379535384781250838556) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371950412022486253726) (lf 999897535378866224) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023611969) (lf 1071941381091983386) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677893785) (lf 878307492936286266) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231119024) (lf 9298275998224501112872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621361843396739112) (lf 882780298318823432) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3424537) (lf 129754184122416) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7379454317793767399558) (lf 3244381) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637904994319) (lf 756691608480841758) (lf 34637904994319) (lf 34637904994319)) (node (lf 5704933445) (lf 9372062992111659581512) (lf 5704933445) (lf 5704933445)) (node (lf 2007219) (lf 7231844329804901122060) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 116561319952468) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 138554572406908) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 1062947927746248716) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 990888681219162126) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120956816408716) (lf 878300894658461736) (lf 120956816408716) (lf 120956816408716)) (node (lf 95509714830349899919687708) (lf 1080987066340999196) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15101321437) (lf 990899682174271556) (lf 15101321437) (lf 15101321437)) (node (lf 141304358772929) (lf 1071941381092147226) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12148121769) (lf 131954280783936) (lf 12148121769) (lf 12148121769)) (node (lf 125908377215173) (lf 9371909854331165917228) (lf 125908377215173) (lf 125908377215173)) (node (lf 68726792478821) (lf 9445426594857286320136) (lf 68726792478821) (lf 68726792478821)) (node (lf 3457321) (lf 1153029265336860732) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597587) (lf 3473719) (lf 8707854102468317904964) (lf 1597587)) (node (lf 11342766215) (lf 1135023667417153620) (lf 11342766215) (lf 11342766215)) (node (lf 1679555) (lf 9371846808334429126708) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 107761266884616) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43433863667727) (lf 3260781) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369129474381430828) (lf 900814493138354220) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255893) (lf 1144052859924365436) (lf 15101255893) (lf 15101255893)) (node (lf 7852564533) (lf 882782498147827724) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590831888008332066826) (lf 963877532842246168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 1144046256949018648) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344028) (lf 882803943590625306) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153060609606975708) (lf 120952453726222) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8191210140627843104918) (lf 131952938606636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 1080969474288910366) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418382426180) (lf 17180917879) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3252619) (lf 120957017227296) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 130856782774366) (lf 1006706695)) (node (lf 11879653513) (lf 1035953271707844708) (lf 11879653513) (lf 11879653513)) (node (lf 1062970472097415308) (lf 1080981571198697536) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735759) (lf 8191345235418162102280) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 221203) (lf 3506553) (lf 221203) (lf 221203)) (node (lf 132503030833297) (lf 1135009370343440442) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950537) (lf 98415418146824) (lf 16711950537) (lf 16711950537)) (node (lf 2089207) (lf 1152998479011381260) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236557) (lf 954870333855924252) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8264916049926136627228) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 1112510064977739808) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140203773386943) (lf 8117288053041151606810) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625756967207516225564) (lf 878304193998700596) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96716463925156082222497824) (lf 1080973873006575656) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1108016365720846502) (lf 630578718649188360) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 882802288551755824) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110511187370119) (lf 3260753) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450157) (lf 711652313672171544) (lf 1450157) (lf 1450157)) (node (lf 1728595) (lf 9298167929425630068808) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 1071933684510212108) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182981059645553180676) (lf 3309953) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1482931) (lf 1008922874427998292) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 135799081762828) (lf 14967087323) (lf 14967087323)) (node (lf 16980599019) (lf 87964957016078) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361933) (lf 954870333990141982) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860061) (lf 7822284264148849655836) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051105) (lf 491571) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926620958785) (lf 8191237158922709663770) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123708011454621) (lf 1008913531397734458) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027619828400288) (lf 1080962878158569516) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8255283307) (lf 999873890375286792) (lf 8255283307) (lf 8255283307)) (node (lf 3277083) (lf 999895880608383024) (lf 3277083) (lf 3277083)))) (node (node (node (lf 221195) (lf 3162463) (lf 221195) (lf 221195)) (node (lf 11142112670088899641358) (lf 963857191340261406) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12544308438262509879364) (lf 9150621006130030886998) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023603) (lf 8191075021639542636556) (lf 2023603) (lf 2023603))) (node (node (lf 1677910025) (lf 126456924602470) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 1144052853481914492) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 135801497583630) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366077) (lf 491534) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52229017165851) (lf 963877533915988008) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564735) (lf 1080990364875931676) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 1466448) (lf 15101321377) (lf 15101321377)) (node (lf 141304224686305) (lf 8781650062872800903194) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15369314437) (lf 1144021520621748288) (lf 15369314437) (lf 15369314437)) (node (lf 8412670170696942895236) (lf 1080990365949673516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1639370194860933164) (lf 720650712538939400) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3408175) (lf 15838576700) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 120959433146436) (lf 548869)) (node (lf 98967590600836) (lf 1035937878545055816) (lf 98967590600836) (lf 98967590600836)) (node (lf 4899512329) (lf 9372062976718496792620) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091627) (lf 9445453616455050592264) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652997285959254020) (lf 3375457) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403519221927) (lf 774711504548495400) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482325) (lf 9298276029010826690656) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 96766418878476) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 138551552508028) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 1080958478769815576) (lf 1564839) (lf 1564839)) (node (lf 139103322218715) (lf 2023438) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 107757508788238) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915343) (lf 1116999921246863400) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 9372062967922403770396) (lf 4228341807) (lf 4228341807)) (node (lf 17248821409) (lf 16577691740) (lf 17248821409) (lf 17248821409)) (node (lf 141303956119745) (lf 8781442900588476366880) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 9445732872617296904260) (lf 4630585349)) (node (lf 1035923583082487942) (lf 131955758227542) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1925327) (lf 8412670162993851039802) (lf 1925327) (lf 1925327)) (node (lf 9298240007367613317292) (lf 9127460872) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81605370723245044522893318) (lf 3309935) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106114751783081) (lf 131953073455150) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950551) (lf 806229004821676040) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 9445615748240659480588) (lf 16980549861) (lf 16980549861))) (node (node (lf 120407194837147) (lf 1116999920173121560) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 9371657643955939688476) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 135800021450778) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023726687) (lf 999920069864292366) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 18144022470681) (lf 878304193596047406) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 1080989265498505246) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 135804584968272) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 990879885126402080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 91269532549255) (lf 3260741) (lf 999920069864292432) (lf 91269532549255)) (node (lf 12483674284) (lf 131956831969382) (lf 12483674284) (lf 12483674284)) (node (lf 7449862223) (lf 1117024661869101120) (lf 7449862223) (lf 7449862223)) (node (lf 140203773255855) (lf 9445732839631948070920) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5704458259) (lf 3391869) (lf 5704458259) (lf 5704458259)) (node (lf 7084346957107568115856) (lf 1116998270368809024) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1008923978503880856) (lf 1071955126732570632) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249018101) (lf 8707863078881247084556) (lf 17249018101) (lf 17249018101))) (node (node (lf 6241361947) (lf 131954482839580) (lf 6241361947) (lf 6241361947)) (node (lf 16845856923) (lf 1080959578549895196) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862815) (lf 882802291974373424) (lf 140202833862815) (lf 140202833862815)) (node (lf 9408965512754617893054) (lf 8117360110635189665818) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954589) (lf 1008913530995081268) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228420168508112928) (lf 8486529186987256873000) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8121016361) (lf 8190984947447971807240) (lf 8121016361) (lf 8121016361)) (node (lf 3178773) (lf 8117450194722365145136) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218125) (lf 954848892573876252) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 9371972920119112007752) (lf 14295916691) (lf 14295916691)) (node (lf 1007733) (lf 84671790792716) (lf 1007733) (lf 1007733))) (node (node (lf 10268893331) (lf 107213927612460) (lf 10268893331) (lf 10268893331)) (node (lf 11363716799950966136882) (lf 1135030261064368224) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846151899) (lf 12013633548) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 999887084514967566) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506840682651) (lf 131951999082526) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311917) (lf 8486403079600620503068) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555735073) (lf 135805524607036) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304359002337) (lf 122056126218266) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7084274890716363292816) (lf 1144021520219095098) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (node (lf 1941739) (lf 7231817306008113594376) (lf 1941739) (lf 1941739)) (node (lf 3490079) (lf 8781641067768174051376) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 140750642741316) (lf 548883)) (node (lf 125356406571140) (lf 1144024269602144328) (lf 125356406571140) (lf 125356406571140)) (node (lf 647235) (lf 9371846805035894243374) (lf 647235) (lf 647235)) (node (lf 132507057823917) (lf 8117360100739585015816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552868493) (lf 3514795) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176731410598) (lf 131952670801960) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12618104422856248672278) (lf 9150621013826612281444) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389599349) (lf 8707655913298387664908) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 878294296514854936) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 9150395792063801491480) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 129754385448974) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180253) (lf 1071964470836232206) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014166282395) (lf 878304193461829676) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341871) (lf 1080958479172468766) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 15839158380) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171569856) (lf 1071944679626866720) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 15972810832) (lf 9463472261)) (node (lf 3288670217) (lf 1035951072684589152) (lf 3288670217) (lf 3288670217)) (node (lf 1053962173398220994) (lf 1080973874617188416) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503584176538450182222) (lf 130851011411976) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 97317584773257) (lf 3424627) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607919) (lf 131953476108340) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868569) (lf 74774777135112) (lf 16711868569) (lf 16711868569)) (node (lf 16443547829) (lf 129751768203276) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402579759250) (lf 878294296783290396) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526441) (lf 1080956280014962716) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451415) (lf 135800423940128) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358985967) (lf 1071978764487606286) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53330676293663) (lf 1008913530592428078) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222010401) (lf 7084360464600666636328) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892455) (lf 140749501890640) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 1153009474127659040) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152082650513412) (lf 3195211) (lf 1062971565098647632) (lf 9740205152082650513412)) (node (lf 15704998062) (lf 136355549569144) (lf 15704998062) (lf 15704998062)) (node (lf 15973728463) (lf 9372062987713613070400) (lf 15973728463) (lf 15973728463)) (node (lf 9372026984762365821102) (lf 76969840590860) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3556974597) (lf 3359103) (lf 3556974597) (lf 3556974597)) (node (lf 8855301943827497287824) (lf 1008916277358231624) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1117015867118911640) (lf 135799081385996) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056315) (lf 84666422083598) (lf 2056315) (lf 2056315))) (node (node (lf 2214830093) (lf 878294296917508126) (lf 2214830093) (lf 2214830093)) (node (lf 35738222026781) (lf 1080962877084827676) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194654) (lf 16577331248) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841345) (lf 10335256602) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863954577) (lf 1116999922052169780) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197695649) (lf 9150620980841263448104) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778593321) (lf 693629111150690312) (lf 6778593321) (lf 6778593321)) (node (lf 3326229) (lf 11811815472) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7379382255801213173892) (lf 3539287) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218125) (lf 1116978479159509020) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 1117024662405972040) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 9445426597056309575692) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 107215269789760) (lf 10671546515) (lf 10671546515)) (node (lf 974911) (lf 1135032460087623780) (lf 974911) (lf 974911)) (node (lf 1810525) (lf 1112510063635562508) (lf 1810525) (lf 1810525)) (node (lf 70926889607277) (lf 882802288551657486) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 990879889489084556) (lf 1144021518340046878) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810909) (lf 9371846795140289593372) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695200) (lf 16577495108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304358969537) (lf 990876586591518746) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8265006124671624741008) (lf 1008913531800387648) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953940559313576148996) (lf 1080980470344876076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925347) (lf 8191047997842755108872) (lf 1925347) (lf 1925347)) (node (lf 3326241) (lf 990899676335603772) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1071964470836330564) (lf 1597573)) (node (lf 3154436131) (lf 1035944475614822484) (lf 3154436131) (lf 3154436131)) (node (lf 876635) (lf 9298023803242437673012) (lf 876635) (lf 876635)) (node (lf 139104127590605) (lf 990866690986704904) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401540) (lf 3178861) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622121) (lf 810742500590780460) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038103) (lf 1135039062928752742) (lf 14967038103) (lf 14967038103)) (node (lf 8389566565) (lf 990868890009960460) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 878307490654584856) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 9371846792941266337816) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 1112485875318915098) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527069) (lf 15838576654) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365592731) (lf 1008913530458210348) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575583) (lf 1080962877219045406) (lf 12953575583) (lf 12953575583)) (node (lf 6778806341) (lf 16577839214) (lf 6778806341) (lf 6778806341)) (node (lf 3162371) (lf 8191237162221244547104) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 130856648556636) (lf 13221601413)) (node (lf 11342766217) (lf 1117015865977405536) (lf 11342766217) (lf 11342766217)) (node (lf 15906611405) (lf 1080980471687053376) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735787) (lf 1062924286098538504) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96767761850504) (lf 3408249) (lf 96767761850504) (lf 96767761850504)) (node (lf 132503030833321) (lf 1008908580776837178) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711852233) (lf 9127780360) (lf 16711852233) (lf 16711852233)) (node (lf 974951) (lf 999876089399083020) (lf 974951) (lf 974951))) (node (node (lf 981886983952621714) (lf 878304192388087836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622825) (lf 7084324429206577840156) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 16577200160) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358887615) (lf 720660606801412122) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 53330676293657) (lf 1116999921649516590) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953509409) (lf 9371810772940340330536) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365720846502) (lf 630578715562180616) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293453) (lf 8781650066171335786528) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92918464454791) (lf 3178833) (lf 8781650099156684619868) (lf 92918464454791)) (node (lf 59926672416781) (lf 1144050657881211000) (lf 59926672416781) (lf 59926672416781)) (node (lf 184723389923400) (lf 9371909869724328706120) (lf 184723389923400) (lf 184723389923400)) (node (lf 132507192107185) (lf 990868890009583628) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981046451145162756) (lf 3506559) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 483379) (lf 1117002668415320136) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 1112485874379390988) (lf 6241869851) (lf 6241869851)) (node (lf 8523833435) (lf 1062934181702746126) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129505521677) (lf 878304192522305566) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860085) (lf 1080966175619760156) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1112511165563125808) (lf 1843297) (lf 1843297)) (node (lf 70926889590881) (lf 107762474844186) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123705863938201) (lf 900827140340645946) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231119008) (lf 9372080988917983051816) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 9126920200) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 130853695766576) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379454317793767399556) (lf 3277149) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026184060943) (lf 837756401773658142) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820741) (lf 9372081006510169096264) (lf 6241820741) (lf 6241820741)) (node (lf 2056439) (lf 87970325725196) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 117660831580246) (lf 14429642887) (lf 14429642887)) (node (lf 1515699) (lf 139654084034686) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 1071955127001006092) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 1062946276330831886) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 120957017759884) (lf 878307491728326696) (lf 120957017759884) (lf 120957017759884)) (node (lf 95509714830349899919622172) (lf 8486529180390187106332) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490653) (lf 999906881429028932) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224751857) (lf 1153006175592775706) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11611218053) (lf 131954483134528) (lf 11611218053) (lf 11611218053)) (node (lf 8412670172896167502018) (lf 1080987067414741036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792478765) (lf 720650711196762120) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375405) (lf 655420) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 106662426886276) (lf 3506487) (lf 8781641078763290329156) (lf 106662426886276)) (node (lf 15503532199) (lf 1144030866671910996) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 1080987067951611956) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167084) (lf 882780299124572168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879698046982) (lf 3309933) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369129474381430824) (lf 1035922481959714860) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430150857) (lf 2023475) (lf 14430150857) (lf 14430150857)) (node (lf 16980582645) (lf 8117450174931155845132) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957989897477251082) (lf 1008913529116033048) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 6641539521041959993372) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811278492) (lf 10335182874) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153060609606910172) (lf 122052099571726) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 999903581619609754) (lf 131954482970668) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325179) (lf 9371846796239801221150) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681093) (lf 17181892736) (lf 130307497681093) (lf 130307497681093)) (node (lf 3318163) (lf 122056528871456) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 140752387571806) (lf 1543626759)) (node (lf 12416524425) (lf 131956697751652) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 1080987068756918336) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 8707854069482969071624) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 106114751733905) (lf 1144016569598197818) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101141145) (lf 135798813491208) (lf 15101141145) (lf 15101141145)) (node (lf 2023655) (lf 8191345237617185357836) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477275) (lf 963877533110681628) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751533025091634) (lf 1080958479038251036) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862875) (lf 1112511164489383968) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106334) (lf 792718200839471130) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756967207516209176) (lf 878307492533633076) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268288241712) (lf 9150485872852442087464) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121016421) (lf 7231754255613330292744) (lf 8121016421) (lf 8121016421)) (node (lf 3244303) (lf 11811651632) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111943) (lf 3293521) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686285) (lf 131951597060120) (lf 11879686285) (lf 11879686285)) (node (lf 5839167571) (lf 9371954905720602493000) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990128) (lf 5903651734897633214476) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1237015) (lf 107212585435160) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 131955623592020) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 882782497342382092) (lf 14832853203) (lf 14832853203)) (node (lf 16980599003) (lf 882793492458504206) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241624093) (lf 963877533244899358) (lf 6241624093) (lf 6241624093)) (node (lf 35738221977645) (lf 1080969474154692636) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329681) (lf 1466428) (lf 70925010329681) (lf 70925010329681)) (node (lf 14167680482238421270592) (lf 8707745992987516633114) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 106113677861009) (lf 1026927929907249210) (lf 106113677861009) (lf 106113677861009)) (node (lf 565315) (lf 9297969755648862617644) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 1062924286097997832) (lf 8255299691) (lf 8255299691)) (node (lf 3326235) (lf 1062946276331094064) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002214) (lf 1008893187614048286) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832804051) (lf 1080989269927690336) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 8707583855704349605900) (lf 2056419) (lf 2056419))) (node (node (lf 2214797321) (lf 16107307019) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 7084252369413516525592) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 12012978190) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 120952453562382) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18144022421519) (lf 1008913530189774888) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592315) (lf 9150620974244193681436) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490593) (lf 974928) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224686273) (lf 7231916398394055458848) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 12148121733) (lf 954873085252239432) (lf 12148121733) (lf 12148121733)) (node (lf 8412670172895966150788) (lf 1117024660526923820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1639378441399517228) (lf 8117288043145546956808) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3457327) (lf 15972810812) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p39093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd42ff8f131132226c44e88c3116622944028893108a21dc8df8ee10afe15442a78429083e10b42748ed3029a1404281845108de125c6838d05087e105420991811ca6174c6eb802f015204340f783a722fa0a84022822900d9174e85582710ca616bc854822f1e0a174c01b859507fd46fe20891bea38308bc02751bf8ace46ea8dec5ed085d46e61318206a36315ec2a851ad89ba1cd42bb8550a33f3c5c12a8efc91b717b41244761882646b42ff87490882110c2228291087e46c478c8f151dfa0ecc3b08dd711b63b84054919f1e261c7c8dc519f8af246fa46dc44508823c5444e88a510ee226446188db087e10442b5875f0e4a467c8dd8f12a33f13748cf4761888a110478a84431e32227445288771132230c46d88590e9210fc2088049237a15f48df8f130e3e159427e845b0ec22b9c621846f08021b0c0ef84cea37f10e40b584dd0aa2146c28f873b0d521c6a8dec7491dc20f6405b856b15922b0c2ba871ea377056428051b98afa159457351b78ad646d6204845aa3670ecc11782a0a36346b42228e53005246728d7c023233946b62228f16a3570cf48d4c5ed049d469e0aa8084a34b13a409851a38046020a8d0d16f10bd467e2ba8550a33b104c8c2519b883e106c8ccc6c10d7a152a8cbc3030d0e16da44ac89507dd465604187af11821f640a19132a327008c0275173a2e6111420a841322e210d421891911e2e3c4c8c08e52a323111477e518b827a462c8b347dd914a1f728c7c7350aa146360198072a3171ebc8c4c8c10fb244ca8c3c285049144be44b889f1182220c3ec87b7225d46168bc8082a30711042228f14a3031bfc12c816122ff17fc83d808490f3458443c517d87960f3c189517b85c2007a8bcd07b0bfd42ce011822f216545de11482a0a2eb1e5431f878ea2e710cc8b8c4451e0945be4418806a2db218443d8455082213fa894c02b225145ae00a91698876026a84ec4372139459e03c8029029e02028b2c56708b5458e014808720f617f28b0c883113d457e21a809a8aa700e41fe454f8aa610942a7463d884e10b42a646378c7a18dc21748178d7a0e7c40b47438d7a1d0a8aec6e10e35456e019840b07f9456619b8242a2af0b7419582e8a2ab01348a9c7bb11821e9a8a8c5790a3d215642a8418a29f210c42c514d8056020c8a5c45522931ee44198860a2070e641ea47ab91661eaa467d103119d451e4618898a28b1334263876b22871a8c366514187321dcc1ed434185ae045c1a0513f85ae0d0289ec2fd05f2066289dc8d1119d1b3635d83370d9944e626d8187023944de0ee83d8a26b07641ec5133817a0472898d127010544be04080050239210e4618842a25b430c1f7512ba0fe1eba894c08107da449e3dc88331095449643e88c110ad20f641e883f1199203e45d880e904723444115123858602d2890c21f0b71447e41b83bca23b0c24089511b81ca117c24851198d7a15043a183090935445e35d86cca22b043403750e18d764382889c10d03d5444623f868aa21f1a9c3058718a21b1aec19b90e0a2170e8c3265109865e0e6416083d490cf440c433481582be39aa3d1c7a31029441e35e86db0e7d441616e83270d560ba2874c6bf21d1440e46888b48feb22ac3fa51018c261c7a87fc839117322ec45c50fd8d4e1c7287dc1030f4222f287cc6db0e35067e16e832705d1066e0cd8309033d43de15e8664a1eb1ec4879c8c30fd543c6355871ca1df1e8c41e50e3a1c6040a3eac8bb0fa943b635d86a121d20bec36650eb8d761a9419686cca1d316342dc50e7906e2036464880c902f1b9c3a147a58f4a205c17a50e5844618ec2dd50e38faa22ec41c50e18d3e1b3286fc6830625437636d868aa1b720d41de47d781f20c4a3d0c7a10fad436616f86bd0dce1a2a86bc38721ab1b4c19fc2d7067d434e4688866a1131b6c3a04bb78bce09223e6c8a50f991c8e27181308e3f1c8c337871e975f0c7c18c8bae976b1aa439043dd87020f1417a908910690f661ee82f907b12ece5db8bb30ea22ed2868cc4719321d3c64d50cf82d6433601b8094a1971ab42d650c9866a090a863d0a90b32225642485d30f3f1e7c44a50c584de10ec01a8096a187226c860c8b3108942fe1978243217b0c1c1ea44938d72124a836c03720d942ee01b8435012d42e613480968fff22ac3ff50b7843e16ea85ac2230b1a16da859c08321630a6c857c7b111862012856c2850c9942ae117829aa1530f7c2cc802707dd1e7604187b30f3a21141f750a78b3217f2852c32707ad428e28090a18f6a427e4528876a13b179c217509b84ce188284cc4770a05425e272868aa12b09dc051509389d210ba041c0790105028e03d80a2a1230cc41ed508f8cd621a4846c8c91159422e17a880b2113234440b508781fe06ea83ac3a50db641d2842c7af210723043dd5081820a0c4a83fc8c10fb141f63ed88c30f7941ee44f88830f6d41e627a86990e092236447888ca0ef0dfc16b834d067d123e22f848ea0eb1af42a387670e8541ce35f821f062541c61cf86e7069141be0fe801ea0db10d41fd506b870606bc1e245bd844616f2834cc950b862f42833c5c118dd419624d80ed099d418e04581d302ed418618a82d506be0b9a63ec6b70d7231f2606c37f0702303282fc31506960efa82ec1f7003d2c3e18a831d161d) (ReplayFast.packedGroup 6 0x48262b48500a40f0b7c1a4520585fa0f4a901c3b1053948062f8868aa3ff09c48d451fd821a07ba8fdc263217547e61d98376a3ef09c48ea51f584c609328f9c5ed049547c60ad815f1d6920264198808a3df07b40f491ed86620f527bbc1671eed47ae231868aa3d3022c54048ad915a19aa3f3c88f0fcd474601585990f39464627f8899a15621623e4c899118621622a9c3e10aa5023e04791911fed014e46187c880a3014c0008050a36303ec0f7517f86120f4a896d0a70b3244b284cc48b090617a23e5c0db11661f2a44ec029005a3a6a435c8b911151f663ec88c1108120be45d886a881f17c42f7868a811f023c376840f105e40b48bf86f721322272897c7d911821fa284cd031087213742bb85190a3e05ac0b4857709ba10fc788844b205e46b439a90990a9520be0478445225e20ba8a8c735236144be2208445081e023c3768439225e05ac78a84dd22a144be8979182a393160428f51c7837e470643087ef90661fba897c40f0872110c222808f0dda10fc26e8f171e321bdc78d8577235a1cd428f85190a9605a484cc0f503320e5c84c45e98bd617a4345440f811e103c897917ea34f10248e0517fa05a1bfc814512f811e103c222882f9e2e1bfc7894415876206f2207c08f081e20bc8bf889d0ba610542208ead20761bdc81f8585225e10b427191c91ece02143db87af1106230440387d9082a104405e8121067a0d4414e8271049d44be37684150822147c28c813902ce11bc042912f1ecd45fe2e986ed082a104426e85790a3e146409c816708de469c754917f1ec5469e26e85d3087e105422284431e2e394c78c8ed30dee021478d87af231e23040bc91d0a2ff0214897c029017a1ebc3d988c111661f643e5812106ae036a417c5d3086244bc417902d22fe3aa2417c5d308261104756903b105e4022897c431081e174c209912f205a3aa4802882f805620ba8bfd0050056104c417c82f010544be2228f1708861114218841f0ba6023c21f84150826104437b8e531e323c6c782918f02f206447698149225e429a84cc4a10f1d103e207889fa306227681584491e21226e1178e2688a30f84019840b07f5103e44e85d3087e104c26e840f205a3aa47cd91a70f6e220c44f8f11089640bc2f6842f07c2429c802440f888a3c5c222889b0886137444e85d3011e1bb421f8415081e1bdc7708e531e323c6c1d891a70aee46b43d8851902f2230c23787eb037a121422891291e0922762e9841308622274222902d1d523e6c802882f234d227644d8f170862174c20a84131ca63c14042882f8f6e220c44f90a68f77033c81784472055033e22184412079023e067808f1fed1ee60c891a4811f033c8e3917f0f72033c2098411205a3c442ff844b0892226444e902f2056230c45287a910ee023c3dd9029105e057c281846f08ee40141f0803707f2102c2008e27007a00948e0482fa05210fc208841f086a40144178f63029a4262417d029032205948c7871f02be29c23ddc43902d6027601a8094811f104c067902d0bfe2274452882f1132230c402889711821f6478884492056112c817917f0f7210fc04787bb205217b404e8f63032205942748131003a10ba04ec44b205e17b40a691e90536027489951e984522114171826306f2478e19e824c972313a409947bb811e033c78887b922fe02a4713803d082640b42ff88991186201444b88c10f761124815844b205e05ac2bc84dd0a3e146c3548b9120621c6c1d985eb053a09c48f14b918d523c44224902b09ba15e4225902f1afa360421f84150e1a1cd48d6854b02f206540c88463013e0d2434582710bd2093a047c0cf1e221ee48bf80a91c4e00f4209902d0bfe22644618805112e23043ec87bb089240ac225902f087e107c2108439011e40a48f4918f20621c7c1d98b91013a0a728c7c57f231d47a678884492056105420881790322027c7b18271029a047c19e824aa2ff033c8bf51e78e7a15428f2c6710cfe1c828f1c4dd0a3e146c354871b23c31b8412751df8e6a193a8eec92d039a24e28edc69f0e4145fe754815b22fd476601a9188a3af0f9434551d58bda474e1318248a3a31f6489951cf86620f4a8e6c55b0a01472e19783d4a3933ab40a48f66a33f10b4127517f882a104c816917f1d511ee63dc8151233d1ee606787b91fed46e62378502908b00d48dc47b9819e21148e3919f07621ee28e3c25520591ee606787b8a38b13a409b47b988261ee444c889d11862294402882f053a0ddc138833d237f098c123519f819e3e6a422c84511363e2c0a78e949137056c0a88e76908b105420988451ffa3a5412b917e908b033c75485d3019e105420980850f6e220c44f87b98bfe40b23b0c8a5105d174e12a82531d5d0dee41987b8819f104c222919f0ba63c5c77e85ff112e23043ec844508823c540678ee103223b4c0a2844508823c540c88ed302f244ca067c151088a22744528877237e3c4c44f88830f6e469c729843908823c5426e83b1105e226c45988451132230c3f58179081e06e40de837b0aae114406880cf0ec20fb47698f0502d2470e242851aa34f10548d35133882a1044899518984c6026a3f6c8a50fd91d8620a84110ec142ae4618872912717b43274761a312225a2e9c4450886467c220843f082610443b08f191e2e3c5478d8efd235a)) (q (ReplayFast.packedGroup 6 0x1882971c6570c4149ee225927a88331f7420c52e18b2a188296fc22f080e013c92c83eca5bb08f496dc10d00d94b6626d88550fbe0472966c0390b52179c966820f04164b5e19482e8a3a31204244868a859f00c432b80af047a0b2c16782d1050e042c8e8508189a613fa085c10b21014b561bd8080a22b100488a52d384e24972968c39b240d4b3e095824ca59b10cc2d286250d520ffa965c6a90e394aae95592c2a59300d494152c788ce0312962c7350a954b0e05e814702394b063748348a57f03bc079801ea57b10d48ec52bba106028295cc7dd256f1f0405052b58b06147a959c43923b14ac6356848ca55f1bd430152ad8bea140a955c7d924d94aa61318096a54f097c8c351e384c6478a952c13923b1424e2269092a547028c950c7c322de0a6a94fc0a923f54a7620583f8a53741f405352998dea17fa8f1c24904e2028c3de87db23c6499a94bc439252b05ac8ec529382d610e401b9188813b10e404e5291a4b20fba947c7bd0fb64a3605e811ca517043403a4093806a024a944c87109fd4a1e0569280a50b48bc036409384c6024a941c25f0125433621a90cca503097c85d527f806a024a93ec035013549ee01e9094a4f302bc0f7527784e2496a93ac5ff24e7105c28052718b4616ac345526f89d222ba936c47707e549ae0ae8084a4d31fcc46a526789ae499605e8120a4c700c411e806ca3fb02bc8fe523f879248fa930c0230101479e01e80a0a3a348fc03651af84ae468a8d6c28b22fa444a8cac03d0145463e41e8704a3171ec48b1c029010544e604191298002028a5b9cb750a562dca88dc1871146431e00580a0a0cf176413b8632a0cb08e41208312a0bf00f43d79083014523768388550912b0f7c44a45eb8cee17aa468c0792251232603e918a918f01e48b1479d80561e72461c6c120c92306014919491770f7c8e848b384ae46ba458c407218d22be226918e915b11348f348ab8d72446a451c07d22710fb61ef83ec87e30f7c1f843f387be0fca1f5c3df07d50fbe1ef83ee891f1ae424746c58d661b12248c6b909211cb635a872c8e531ad4394472b8d6a1caa08dc07d0235048603e8120823f01f408f488f8b7e419a08ec07d0239029603d80a485cf0b54173409f80f6027a053c07b014d028603d80a0909b0dfc82f408180f20202042c0790109021e03c8086907f11348d6482d907e20b2419c8bb10991fce45d87f28fbf20cc3ef47cf90661f3a3e2c8330f89207e461881e8023230c008486d911e21b2431c88f10c51f8644787e083e722ac0f94883919222b243ec8c9118d209646488248f3323443cc47fb91a21fea3f1c8d10fc5214e44188dc9063220c418479b91661e6a40dc8c110351e5e460879690a32304451484f918221f2335c8b10cd52136457866a8833214420c481f909e106240ec8530831206e426841885eb207c17a4819903a0bd23f9c81b05e91fc640c82f483e71fcc0f947998fe207ca008c79900211e6e3cd80108f2f1e5c008522987be101c2cc80272451494e01983faa2b70f848ad51218d7e4482844c6bd2111439635f90e4a2131dcc8844baf86462eba85ac6bf216942de35f90b6a153101c854473f8d7a1cfa587c31f161d1d1e35e87468e831af43a0446d87c611b21fcc3e107f11d1635e8744818b0b8406242e985ba0ba22dcc6bf0b7116f635f85bc8b6b1afc2da50618d3a41822dbc6bf0b6d16ee35f85ba8b270f942c943f787c20fda1ffc3e107fd0ff61f083fc87f70f841fd449b8d82126a8cbc3e124a519f633e9196a4bf1ddc886525d84ca2eda63ec6b318f941b61f0906c914b11bc28d4881914a22028cac0792329496e12e8248a4b3210c3d4525784ba082a92ac2070d5e067a929c0390862122c2d583fea4a3160c8e1521789c2485a927c59504154936018801ea38710c48e1524b8836109428d48a79106229a924c25d0411491e218924587c212141ff52438e4e18ca911c0af24454906019843107c2121420583f8a46f02b421c9236a4471004911523f879a48ba91ec6e1049948ee03d87a90f7a013405080fb02f207a2917c043245d0b3e1e48289059d48e6056843902d648de12f8098a46b00c4919c23d041548c60579222a44f02a4913522f808a0c4a916c6ed2457165430150cf886202b4867522987de430c2fe5227887205ac912c02f0129488e086823d00e91eb641987aca443059c39140778abe116203ac075002601da90fc6a70e3548761f08431090a00e41fc51878bda461a90dc6ff0a01423617a866b211a206290cc6a70e41485e26f868a90430bd441f8820a3b71e448ed87928fb7230c3ed4f3ba42e05340ac8f3aa42f3e9c09f8f6ea1e717bc1274873a1e621ca79bcf371ce6398c0a08e969e6f3cdc09e81571ea53cde7c6814b1e6d48563d487b191861ec2909c3e3085d48461f0803907f53fd67f786f51fe9483e127907185be41c2906c9ef13fa1d444fc487790ee22944234f798c7e46a2736cf791d7e05347364f79829205847bc520b8dca1d0a5ebc6ff0bfd2f56011822f010642bc1504bc597aa2f143a88bd6a40b42bc14e4f3d872e48140d04e6b866245fc0894807910609c4403829c86930b7c1ce83489cbf397c0aa813f02b239aa72fcf3d02c2053472f4f3d9cf6052479e45eb8cfe17ac2dc865295872b2c5618751158d) (q (ReplayFast.packedGroup 6 0x20aa30c6c109c6137407a81a325820c041d090f3242d517e2379458a8bb1764221881aa8b700f495dd2bb0f5d516622d85fd080216541fe545784ae17faa2ad0c70239514e0a584d7023951460ae931b2143428427f544f90b2210c978544d89a6110440f452387a2043405781f08a3b147420f8522a72304ec9c8544b827a095c042544986860d1c3a0544781e603a403754458dc20d22a21c02b27d1510684f8504a73700bc9cd543f8e4e14eaa1ec015012945e68bc8086a87713a40c8854c81b7499c06d83570a0550e637f8502a587135c96154378bce0932a1ac8770a0550ce3ef887aa8630fb4a17c87709fd50b68a48458a8571edc3e180830002028298dc029263550a68a783eca84f052c9aec02b01011f1e07f813b017a035c3e3908320fe4d729cdc43b2735189e87582068c3f187c21086268b7b18ec2de46df81c206b408146dd8dba1b7c217542583920682a11c38f0e55508621c816b0a351d9e36d87670e31507e1c99206a83b07741eb541b8da21caa892c765074618fc8444c6b8dc2481c1cd925c98cb1d3c630c38507812efe31c874497770e0c1e04349824a0d225dccc61177e2eec2df8bb898c331942e685c718c1319663585c318c914de2208453224a14daa0cc383282f1d6418f86c5282b43fc1e0541390b6115aa08c44508ae4f5c051540f8bc2188aa06c6db0e85473626991cca76301ec0c384db27620282a05c0ad0131502626e93c5889a10ba98ece15081a10047fb8fbf278a3fe498e8e9504be42ec0568f8b1dfa111401e93d110b61eac9a3531d84ba008c8c38fff0886115c98e8858a78b10342009409278a3a52a04c03704be433c8af8f8b027205a47a793911df94f1612e93c4a80f104c2fe53c58046103420093c4a803110c22b53c59fee00e48cb93ff248e461c2d48fff2802110c09c93c4a80b156422954038b06059c28c9071084a194aa00c4850a42470c2c0871b0be248f29ffc25d085a138c2708249049a0a0c90353fd8aca114a9e5c58127954fee3768518a7cb05949f253f99036225c2ff50b9806a42e29fbc42d0c414fd60b393f389c6146a9f8c42d0a354fbe2bb92c4a68f00949a353ed88fe121c99853eba7d645249e853eb80464fa60ab8080a7cf4f3c22a410f821e041c18953e5832207a2962c44d25894f8e95d87a6a65f189c31086dd265d4f863cd87b2a7bf06440f653dd82f220fa245c5e50bc6122c241868aa7b70f4416853d9a576215a9ebc7c510c14f5640d8856a7a705ec05053d18ace11529e7c7ad10c14f3639a854ea603008c98053cb8e2a14629e4c5a904d60ffc9e3d3230c414f1622b93c3a29202029e0c85f08ad41ee01185fd20f6020a9dfd14901054ef626b881ea5b302f496c53bba106200a9dcc44903060292896c3df22594ede00c8072a76b13a40d053b381564b229d8c7c510a94ebe2ca86ed0c494eb62ca906ca5ef10ec97b53ab8f5a013a9cac4e7272917d62fa881ea75309dc0525387805e4e1a84ac44b21294e9e21c816901294e9623b92f110ee42029d1c02f25514e8606b800b00994dce05e9372a73f1b9c1cf8740a73b101c02652f1805a4bc29cdc0ab04da025a9ccc1830aba4d8a2d2c59f0b4a1a2a9cbd08126b61f1443d53958be210ba9c9c25f016d4d7601e935ca723009401e93470f521e9c3ed908326b94e3e0bd91e6a71b05a401b84352717097c04d5389806e10d49c3c0ab21714e162ba8518a70710dc31053818bb217f29bfc11102120c4a9bec7b122cd4a2626b93730aba41fc944537b87d227c29bcc9790b9a282a9bbc5750a3542062ae9080a6eb1ea43d89260a6e705f426d811ca6e31764463536f8b021462980c14f26024d1a97fc3df25fd4d4e2199352a6db00e420f84ed09d649c41ff536ba25e06ea9b4d27124a54ae626b817b257204729b3c5e921254d960bc80a0a6c74d6c0dd93618fda1f029afc03100de01cc11e80b4a6b711249ad535d82f644ce89980a0a6b7060c0505359892a11b29abc0a1210a02029aac5e121254d4e2d492e2a6a300f4026534f805616649a6d33301014d2e2f69092a69316541ff534781fe01329a2c249049a086c1cd828ea68310ec9a05343805e02a404a527d887609bc93e534184ce026a99fc43b015a09b404c533da24e49b299dc0810f9a1ed2460c18711814ce61408248a66f11240c380a4a66b161428f5333a24e0fba998c5e5265f178c3455317886e4c5a996c14301014cae05e814311454ca6103820b0b4e0ba2993c65b0e2a188a992c10d0b0607c41e483cd245e498a919c0330b5209ac91953238bca178c8e85321a42e1a2c2f2842ea63f172c598531d8f624c6e0ae8080a6330f84219842ea62f188431287150cc54c56874864ca62713b41a38134a62309843105211886616a4908530f84ca082a986c4e109c6481a985d1a3242a464a984c271260f179c1308248a60710dc2d385a126054c16275868aa4271c5c387921724261a2a981d2170a3e146c3879110a51b050c9465301a42a0202971c5e104d64b8a97fc15d08ee234297ec2650c414bee01c85a9248d4be621d802f01524bde1338096a59b099496652f58f62021a979c7110d154bc623b83ec859f09ac16752ef8f7a1ec404252ed815a09b485d52eb8b0e1e52974c0390b520ffa973c39f0dce1d1a972c41b084e) (ReplayFast.packedGroup 6 0x138c44a829d1aaa4cac68a479d816607bc3c284dd09c6225404387af21061e744b3cb9912ce112499b9195194d259e68484031a011e7627184dd016607bc1d388950f3a334c695479d8f3a259c6a2489599a233c45908ccc8a130a14145842d0a12485c17b82428a130a14145859322b2142202fce832352018428685d500be1e7e018820c8bab067c174832d22e9017e11f82290852107c21684e300c205ac0188e83049a094428583ff23520a34142828b04e2143409c84dd00be1a1c2c98313245e16bc322863b0a12007c3c886c3017603c41d384c7080217543cf8e5b1ca2166444a479f8f3e5186a368e66912b00b444a479f9d6e3d4474645d58052021c3db879f0ba9017e26f84dd0852485c182917b0936017c2634e83884a10b427184e100c205ac286850b09be137416f834920e2481ca0f879106120c2c17c828d03de196490b82e90ca602cc2c6849b1d06131a95fc4e309ba10a4a4392bf034503ce01e809e8113121c90b406189ba138c030842d085251cc28e871325825184a4381a301e603bc8d48285003e0934264877b011207c2a44c529091d51de89d888681130224a3b5487874246a2a39c06109c61374a3994858346520e1d0839d235151ce030947303e210a407980ef003e51e40189481816651fe12e9186a8fb0a5c10983dca8f711140525479883e4762a3bc031016551d62018c20a8e7121c03084e309ba10a41e59461034603cc077801f00720734018840d099a1e1456a947187e2389ca37c40720090fc620184091c390186030851d090e0fc2a34d013030e3c1aa33c44508ad518e8a78456a687115c0169428a5bf51a4a314e83806201a41064d57885a107c32a861c87e3018420f83f11a5b1954132940e9a2f1e8c4664b7d8b8e2df267ec8231189333e2228ef0972f30842018f0520123d5c5cb8fec98433d8c754902b11823c4258fc42d084a17d635f86bd0c910fc60f583d107960f3c21684250bea2c941f887730ca609c40f584e309c2507c1d381e9083e2c7c6108ccf19f347640594cf3807a382a66dc03d009d333e20f9343199d334e6698cdb266e1ef43ed932a99b74b7c77b4cd3a5be3fa2667c4df09c2138c26e84d1085a32a46679217245e164c126859524e200c40fc8073080230b414e8f51100a3fdc3d88cd71d51333e669829d100a200c3d8908322c6333c99b8cf299af05240424cd39aae33f44608cd6995310b4128824c9843137c27084e309ba10b420f8c21242e164c12691d904a21654059922f24e200c40fc8073080230b47a88f591f8239a2610cd171a3634b4610825526860a74669918b100930866548cf91a4e2e9e204803d28212c7e0f484df09ba107c21491d9163d2e666d2840919852c7e18280b3006245ec24d805909990fc60f585f5164a018427184e1283e0f441e781e909ba1344216841f084a1e2c32686bd05163084126825123ea0fc42c99217163e0b745cc8039041a0fec034824297331334200879d1aee340467088c11a391e7616e83df0b321e745cc8cda92cf2e9c68e43f183d62c9421684250c9a09c41e783cb0f161af4128851d09c2137c2ca820128ce0c4c938851d08de07ac27184e1283e0f441d384dd099a1004616896700020fc47a88ff728de3d621f8ce8307e1259e0f583d112cd3a0e7418848974f02f496f8e931ca22e9c75052dfa40a458a741d16f0539359601392de985b30b47a480bd1ac930b6a389473017a3a0c6168fc187be1e72616c14318593a0e7468ba71d05259e20081eb09c61384a0f83a703d21374059805901f202ec4b38d6528e23f04a39cf4111763982a38ce4d11763bba7e0d41128de3fda6b2cf491fd23f045d38ef692cf147423784e309ba259c7b4829d1aca20145b9c84307d5259e7a889671eb222ec73449679fee023c14e89671006420c0518f1f028a2dcaa33c4cd0d0e0fd48654b1f963e34aa9e0c429060a011c8bd4f51853a023c8b793c09acb3fc48118ba71e1930b67e4946d1ddd3086592878b0d7a138c270941f09be1374216842909360c1407b80f1242e09342c98203003d2c9621684250ede1e1432445f580c214740f584e309c2507c8d48509094207ac1d383cf07a2138c270941f00c210b48d4824d04a217d414585b8964302f4a364b1f85ba343c6b28db5030e051458f45f5a352142431d82710a3a138c26e858d090a12dc17485f528ce1f0c8b7829d1fa92c7e5928b1f06ae2c825d4c0bd174f0514a364b97830e259a2fac4e309ba10b45d385f517522e5c7824ba99fee3c1c2cc8b98974f2e9c7a88b971e992e9e4b38b990b323d748fa8b7302b639925cccc93185a0d5c61045f5a8de17d25cbc40328e1259e5d48b9706ae2e622fac07b09ba13447fb84451ff64cdc0c387bd17522e9c4b385f4a8e31664631546f828a2e0c5a7835716ad51b699b907d11451426322863b0f1501860f584e309c2507c1e881e9085a109438a85090ef61da43bf86490c9e09c403084c8a8d7362c9958d20a8d351a45e885cf192151a62e885cb179151969178072a8c72ef463185cd18dd22c600a801301f101862d784df09c613742168429093603dc078824d003e230c128802101120184200803928c63a1c6e08eaf045e22c474d5463a8c6420ca3288bb28cf40ec7b493371e2d519683f8f5720124cac78254638f5e)))) (q (q (ReplayFast.packedGroup 6 0x5fc05054c98d4a455a9f1d3e30099531e01e9346a98b4df442c4c318eaa30c2a61c013041518ce3e188a70c6553060189256a97f16342da54b5a96a2162a5ec0fb0aae07baa5dc409279f111401e8457279e013a8c9c40908ae4f3c8c954b989ae05ec08f54b784ee42c404254b58f624c6a04fc17b037a1fac3f487db2106029404f8411001604720c6c0bf031a04c2a59c251049145462269150a96308dc10354af82960472a56c23d015e0b42a55c5a70b421a2aa54d42d2635529e2ac94a5888211628b9d17308ad4fde20f93f6a94700cc1fe54a18dfe17648bc549f88864ff6978914f27f9527609c8b24a937110c22c5499a18a076c93e5497a92e0e6c2845497a0ca0a3aa4ac8d50e59524e2019463172d52461d882a0a91f135c0a0811ca53b00bc21a929ca91b05642ae84d32435522e0aa8086a90f1f242fe5479804e10141f6547580560fb2a39c437085a181c290546f84ae020a452c1391149467612b919ca8d70fb443b84fca8c321248b085faa5ab140496a887aa1434284042541389ba4f2e21b93ca891f039424754038da21ca29f9c3190d894f9e05f948303414f060118c12a69f10d41fc534d82d24fca97ac065066a4afc960c30d04854afe032833502254a4666987aea49b00f4222804d0f56504a8aac2bf2395452e0a48cd2a23b00dc1ff4c13807a11149f3804c96bb230c262445590ba1152585c2ad04912bfe5ae8aff019a2c2a588d14b01012c2e0658c1295ff2bfc58580d3162142362c5908ca23704f49ae4e8382a206fa198c33107ad29ae154824694c729bc53585cd14c5355e20284549aab0cc488e83d69a5b10c41ff4d15888a304267cc2b907b132a61a68aaa98431ec442c8c118806115a5aecaff169603445ae4be1888a11525ecc18723cd2cd60ad8080966700d495448958d261b1233cc50f0d521c622d9c547074a1d12286c6b3064a03843f94359885200c4022801e86ab49c40e04203955e2b141a58ab8838300e41ff410786ca0dac1ac8c1080c301840828b3306962cda082c061069e0d545ed40eb84d6503a030cb3517b20d845f0405f9fda09547e14055820e1c4c61080eb0406070402f842d084a01543b4877f163e192432792170b66163403090c9081a4b7a02ac05f020e041461088950a1a137c27181ed00aa02ca082c4e309ba4b04a43867880ab041402a80c51a293086271842d084a0a1432c8b99a35241c43274acd893610342624895820e1434a3c467981d2068a285c027252233e2083c41f1d06142c8ec841f1a5a070427184e118422e648d4828b00be355c74180eb0406043408384b9219245f433c90cb2352138c26e84d1112a32a456640eb890a3a0c20f850d23b23552073c0eb01ce007a6aac2030a1a355426f84e109c6137420f803907fe4ffc938831106162c7c3bf80b3034607b2741c1c100be1384271851d184207546abd17523513556086805e8407017c0868203060600e49e042038cea0b7c216824d0d0e03c41014d4587de453c22a4cf9880a009c0264cc38056020a101c2df23520a14181805f040604348644a7b888a028a101c42d05be093412891a904e20b7402f80fb09c6137426891f50f3e0834010820307ee32f42038d70840729ec6618ff71a1236946928ceb0292080a661caa5199a3434041844119a12a962228a89807a45540514a7b9942330c65288c1194d22565dc863b25bd0fde20184091961070635d86c700be0ce4271842d084a041c26184af0976225490b82e912ce43cc124907104a2193c3bb805f021a138c27090f3240e0c1c216842520e2193c32c90c9083e137426881a50e9214740e9816b03820754a01858d07ee2a245668aa514f52b36a3a83f128de387a552ca8d15822ab4566831b04260a5c16a86b901ca0f72544caa31512173c552496785160a3418948958d8e1a1c21682df049a017c08684c30976487407884dd020e138c18091a903460a14138841f112a14743bd8cf903d9225612884e309ba04e4286816b112a355c04287af210641fc6c7896728d64d3c68040f184ca16b2030c28b051a042a02fc05f09c61384030850d0a16465c33a866d0d8e13242678c2123520a2c8ba917d01ee03c42068d158852493267dc85708ad33c642b845899a741fc8418449223533463d88c2d90b2115a610d071283e1e3a5ccc3d10cb21e5256fcaaf14be034456f4b978b32100c1f74b218caa503a3cec349283e07ba02fc42d00c2142c74180bb00be1426132824c84074cdca3687bd000a4bd205dc6c10d76132202fce8323520a14030816b085a093402f81f904061654128828d04e210a4270850d0a1604e426f84dd0a12076405991750f3a49c436584e309ba13442149465245e100400f8c2d01762c8404780850f62216422b8c20964b00ac9a64b2189c6137472994611d591e76182917b093601642634509885a13840308e83049a46a402f8203257e07bc0fc828d0516142c26f84dd0a1249c492093c08a130f3c2d686870b1a2c9494285088bab03c400f4509881a230c266405f9d0646a4142806102d610b412682510a1a1754146805f0a12083401080390f3a164c322863b0f2207640e2840d09c613742688b9715a91e76138816b0a1a04e427184dd242e0c140d1879d22ea0e9c44a80870f6e1ebc8b7907f16420a7467d4b2189ba) (q (ReplayFast.packedGroup 6 0x56d61da81bcab67081400f55b1802a082aad7c2dd041d56b62068a08ab57103447855a9883e10b43115473886e187ca3986249f1b05740ad8f8ca85f11dca1792f0a24f021c89383ecab4f4bc43ec92c2ab4b110c71755a380564efe9df8456a623179c98855a1a5e23e72acfc4431f4556762a3854909913eee7dd855f1f6d3ee62ac85651f714c8621b9320a103055c840559b886e187421685188f97106c3e555998886114aacbd33b2a6956561148050ab27101c71a5591888640daac7c4d709a63dc2ac6c2e105be04d2ac5c5610ad64162681c5e70c390b4e1698d02a60b1abc8ab44ed89da4c12ac4c70f2b0f09349688248ab0b31ac31254a58ac252928a7d14f08b5560e20f842d0c49560642c94a6aaff55a4abec8590f62522aabdd42d010155e600b8206aaa3106c2138624aa5b15aca6955218d8203d41895519864e53faa8ac1490235490e0a1811a888f111c92155058b2a48d2a57c3ef229e5012a50c259294151f618d947ca76311249d852b982824ae2967c42d259d4aae01692aaa273111489c50e38356438a9f3c14b295d20f63ac883c820f4f9c0cd4105820e0412285c4050a15230626d88c0a8331a3ca0c528982824a228c0c079230153ce34b9520a9730504a5c54b18afe53caa45c02d16695096011948a8f8f00943e34cd784b2335a02ac58500a95076193941c85b30e84a1241f385b207ca3ccc2d90f3149b6016926ca92f0e5ca965475863254629acc03129614d3e1c29514a4df0e2ca82526789ca4d6288ec19124dd364e0a392668a13179c2844d1f806e4d3a64fc43522392bf635591568f97109c311479ba29e519a268c5952add0dd657d8acb0eb22bf216dd33b08ad0b4e16984d100560f7c03d82db05b232cc6a4803d080e08bc3cb87a7009d0b4e132925d0062179c3cd84d11aba0dd401583df00f60b6c16982d91a3e327c6a484e304a6020c3db87af10621e5caa8803b1a621f2c0b3820f04160634194823712ce525a65dc2e904111e6ea3a8d8289a34974a3f82711b2655e42258d5d00560f7c3cd803d19761344ab4557984c20dd4015823d00620f7c92e947f04e2082c6c9844b0f3600ec3e5533ba29e0fba93cc2ff26511f2e2f3850905a6347c64f834729560f8c061801e8f3701ec16d82d90f361efc05144d190b21ec459a437582864d743d78cd300f60f7c9f0803d2af251d46ae8d831966362421b857905b60b5c9ae87af20fe0484268811b02f21edc41882d50f964cec23780fb0a321bb41bc837504a60e9c93c8d48aaf30b6c16b814326ba1ebc83f811b02f634c2abbc2510b2a1892abac4e302ce147a3e5c02b05b60b543e5935caae70e541475571888a524aab7c40307de55b68a79400aad7179c31155698806500229cc4d30a7155461299550aacf1abc2d653e185b60b6401593e126b9442e8858648a8eb00ac16d82d5263611dca3a533d80564cf498d55658aca1162ab1c6ed0c0555863d89544a8eb05743e5c7cb0f652296a3a88a526b9557e1ef88d0aabb100490e555b84ae458aaacc42123a5555e2028456a2bf00dc8af555581fe0352aa8c2d705aa0554aa8555389c21692aa8c3b106e54cee16d82d500524ceaaa7d44f27a14e1626e9384a74b054c9d2554da0ca01d2aa5c4d328a1552643d837b2635551ea6c914929d5551642c9466aa87518c978523b807a48eaaa0c507085d50162209404a707179c9c1553f807a4d6aa9ec42f23af0f8c8eb553b84ae22ea425c407045e212c85453a1807a101c9a3537382764dca8b6c0d316191f3e13786248f5b159c202802708ee03fc0a9916d0f5a1f3c9d055398a8e1d0aa9bc4e302ce4942a9ac56108b554ce269850288ab13fc220909f08a94ba621992e8a69b10e49a65531806e12149a7552f888a4f429d5c449014145ae0b4916b0e45212e9d5884aa6c7060c9b1552d83960cc2328c44d0b69192e32884270c9554ae05690c4aa5305740ad8e16aa4f125c2a6551f8da61c1279bc6972a3d397e72f8f36aa4b14ac24755238d62455aa90c36d05cd547e2fc86d306b61c0aa8ec3251129546e07a81a2a1c7038418e90e3177520f618f868f06a21b4c1e0883d0e05546634a82e6a7e71a549f9551787461d12a8ac74f2a271b443965511888a516ea2d9260813f050404f550f8d8a1c1443e88b68c67112c319550da7ae4cdaa0bc68f282d542e2bc81eaaa13100403954af89ae52bc8958084aa0f14842ca846f07e5541636c872ca6eb008c01e9375009d03ae32b80eaaa0716545925501807e01043f954ff872e0f5aa7ec32d05d11d863b087b4a9f71ac40cf533ba6760352a7cc8f9003d440e199876f220542be14e90af010d53de15090af010953d6111828ea9e71ce40ca8550a9e31a8436648858f8a2212a77d1f7277702949dd829ca9db05e496154eb82ae0212a74c27111b5539e0bd813d014a1ef43d887db0102001408d54e585360c6c14e4ff19fe2094c75154e382d2026aa70c445007a08bc8c952a1a4f609dc9504cfba10633ea5ecc44917b1537e22294daa9bb1a2c2f483e52811536e2048456a9b3159c22c54d78856194a843c153210d535622d885b0f5603fc02854d3a98a116aa68d4c508b118ce31980a2a51702bc94554cf8686091a44cc8990a0107b60f384bf03d95336215801ea7ab4f5422954cb807e) (ReplayFast.packedGroup 6 0x4e048b0967aac6311bc68f56278656589aad3c14f26b9491e01c9246a007400c3d955058cb65412ab0c65b2ac1566e0619266a7f710c48cb80391a5a16542d185fb242e4feaac5c6ed0a0955862c08715086e566c9f6861caaa712142c0865b0e2a4f2cacd84df2aa5541638a861e90ff05f49b984db10fd48262b394a88283135c0a09208a8e72bdc2d98a80a7c31bd4b3652698dfe14121d7c3af24d14dd61f0803322f54d462b58458a64f2164a005255884e106c9935243880640b286fc0312d2d21fe3ed887f0a7542b620b853aa00743041f94f5382863d4a780c02b0f62210c04083ef07da04e4a394e19817a490a6d4c5672b15359e2b49046977b19dc86f4aa5a85a020a468cc6f18d2171c5de479982b6050c6f240119e020044b378799205920669da81348f3300acb2c4217847a00c492a94c083e716bc85640c7850608ea008c0111e0207cc063966f04a2053ca828faa83e7004412880af03e62c942ca810d2d6507ce008813902b64bfc05782512cde00c411e96972006359c99240c9a60a081a063d69b16490046780966f0022031cab08e36818f00ac00880810f6221643d987ab0f5e420c592859707be2344b378079007a4dd49a893e1046208aca3380c701fa36a4a3f81f320aa2064225827b23290046b37801102b63862008d66b2cde00ac03c829102b61e6c1ef83ef07da165c01e80c9019a2a949a887a90022085c12d87990fed3c06b37802b2b4e59bc0ad8f00847708ec11a8312a99f0a0ca6750c782f6431ca4755a781021ec4a3f88591e6655a479054bda5e2211c84f87cd08ee569c05e963102f252f406b56b3847a530c93154738b2a11bca3956b1803e088418956af819a0fb2b56d23d2b0d5aae1b18b4cad53098431151cd8df2473276ac17d1da95a9e6828d070d155a962168520ad470adc1558248ad431be428253e388924f8ab4fc17b291d453e8a783eead3b420c8ca543f8896136c0c3943ead371654a604197832e22b2b4cc3990c9d5a5e16e8206a15b17b48565561805655840405695aa5e4524a21569382aa055c70b563f85ba58fab48c28523515a3e2bd92c491271cd44494be181061ec442c87af2106111490a91e7035a2f82449c28511255a3689d872cad171654a615689888a216442b885b0f62420c3d5926123ce069c9a8568781d2044a572c72515861d4c3aa8ae4ad0b112c54455bb880656eab41c4031af95a062038e30acff0b7c127567d82c205247b7567b90be500288fc80d223d59e6224881aacef43ac1065675acde1004918966f2b7659ce201966eabef57dc3db5671821e07c2b37d66f1175530611e94c0abf357e41f7566face20964b37567184b23fdc01582590b3251fcab78f02acdf00ac2cc83ef2182216ca338ff6acdb17642fd566b82b63fda9f1c03d27c5572eae59400acd3105c27e56678dee2bd2b32c25d049959862ec9660acc7125c0c9854eacc31bdc0ad9178acbf5034327565d82b6021a90ad1a3242a4d42b2dc6bb0d7a1e4aa82c02b28ce2164421950507dd596622293bea45317649145571805655c2b2bc4ed026d59562379429a852115aa50c1612941594e93b9194aca31ec442188a4a223121c888564f82ae4822ae6c13d02fa5732904c6f5241118be35a86b70c5d480623b8e40a1e7093c8799200ac9b110c9df55c382ce570aa1cc47709a650e2b25c5d9214d031e063804cac930f9400f53cd8af64f325bcc5cd16f1591e11185ba9163125c458564588c6126aa3bc72d28ee15ba858d0b128dd58ce2219632ac874bfc7f2564186a20a722f8c5f1049158fe1938312ac7b00aca49563b8ad6116ab1cc2df235130866108082a557135c95556378af2137445650c38bb24bc48618bd6ac6b58c4a1992c2ac671764318487990f2180ab18c4d708ee051c27f562f8d821af42a7561d84aa5872b16c56508b558ae37f814d0a0158a63b49088ac4f548c17486ab0a3958963e48602ac470e541ea56218d761332b0fc5590882513ab0ec6ff0c0544b62ec912cac370ecc7d756198dda1472897d12f2bb9048619e8120ac2f0e643a256158886553aa27d44f08a5584e42c9164a9bb1c3438994dca8834bc423b81532882211ab02c5952c09524612a9490ac2303fcb028050ac1f1254962556daada4bc2afdc07d2bf55836016912cac17095437f96098bb217fab03c5952c0558161149603806a098c10552758bae474a3cbc2550dfe056493a40c7818e1e5ab00c027292557fe0138443292557f622195e2abf7135ca2e55f9909257de8b08602a5b301f496c40bf817e007aafac2dd041957ce2208fd2a343115c8d0829aa55310e495455f18b9a2bcaaf7caf32bdb171c57855eb85ba19d434385ad041957a611f82370625579e0748312a407095490155e580ce1322aeec17d2bb9578e0169492abc3054420a55df8a921e3aaeec13f0829576e42b94a4abb30e8c1ca878eabaf100c6c04bd784aa2f5aaeac4031d51574e2aa84a90aa14fe62ec93f8aba310e4ae7c16923b1538e21c94e2ab9b0eec2b181bcab97517442b55c98bb2106603e84db08324dcaae3d14710091fc641287f0ab8b1c9c62555c389c604caae0c581011156fe2d686af040d56f61cb83d2ab77101c7135487a90e5292439c1590aba523443984148113147c044851cab7305540de55b78ad2))) (q (ReplayFast.packedGroup 6 0x5bd62d191d0a753112c9d450b58c7642d2b79c033081601bab78c44529260004a0854bd8dea1bfc800526b805a52f2851c15d214649aab77c19102e95bb631f83a30e814ec62ec93b0add711dc53356e9872a0e840f756e5a1a23274b7256e787420a3a64ec75319395b963a58c48993b1d6464e56e187425482b6fc74d1881310e3a5875118855b5e153832f2c45400e0159003010d5b561c99154a733054c9cc528da6fa1ef2840d08102ae4e5c43d800106f64fa2895c029251a44ac99656c982d209b401b809aa66b1c5499a51c98e2a4722b63c55909a613fc84f885d294d5ad624d84c8ac9f165464f543982be50e2463c25902b6231a9bbc4dd090a4ddaa29c2770539431e3ed9083218d4b1e05e9452a533029483e811aa4e706449104893889a224a84cd0992cfd1e5e2b394d910b242ac8a3879696a7095ca7587b70f6a458484f9299082e593a300c0850f6e1ed48b0909f24e618025a5c0a921992d263c29116820b06ac5dd406180c204145a98b49069a2d2a5a9c35f06a62d4a731ce97028e398a564c74b15912ba65728ae88bc7178c2c9412381de048c963567f87c210c4a04445ba12a4f5c22d46d98db20cfa2a1c5430a7e10baaa5c03104160ca4af4922f017d4eae21b871516414e2e0a48253010d48de01a938aa1bf05a491b4d11807a4eaa652c951194a102465a4cb188de154a652c40124621eb24a8cd8f2d2232c468896cf194a2544b5a4cb1a8ce215c84184450f5a363cb3a954b04ba553c86f8271232a32c2aa5d54b2c7309c4aa7c2df16b1552e01c83e128ce215c841844505c25b1c051533b888a46528efd33b1aad365627482df05c23652298c44d23bd14be297853115095446202940127ae49eaa1bc1672d85345604187b110b23452a18c5e1086e50226c7d1931b1d34861288d20a68f00e41f08303060a0b8400f96cf008d47ee18182f72dae47ec1358242a3f70b742d4820ca31715942824d95832204da6c5c2712c7135062e796589a670a3cb3f4d138ab2552a687d18b10b133d632f8aa0900b0a4418182f705ba094401c8d8a8f5b341440282710f5a0b7c13b91a91b2920168c98d130f5a0a446908251100a33d46a093471a1d20164028d32a273216442b87b1210644e267fd41100025962402c7ad0522348412891fb268e20149018cfe900b4df44025347888a4d1c89c80a50f6e1ec48b78859053a4ed60d78458a68f1ef43e190830f6245bc42b8085053a06d422c51fb9a26339a8e2d1c1037946fe2dc8652a3270b7c284517b8ace00b4aa78477082250c28b2c2df286d36d61d889909b670ec449c4d8b8486081a6bac0971a5710848fa4d29852202da690c30306020b7c123824d0bda0a3a555caab15660d5c5644d138f5a3436148830106060b7c68685ed051e46fa686c2df23e9342e05b91fa998b00dc13796d69983105c2814cad8d0e19d416e8269006a4a042d6820e8f5b352c69996db2d9e1eb25a8c40300211eb63d68d0f16a233346528301060a10246568d01004e42a42cc90c12b2e55bc42d8d0d1a2258ec8b28d131a1620fcb648198995b2d44b6a8ccc96a332b42218b50995b32944a88b6097c3159ca4d4b61804610249df4b51ad2234424a8d6bd1a020f8416e82512d2200e41038d1122f608a4221803b23251eb63d68d2916c11eb63d68b51027a02145b0844502f61ebc84180a100760c041828115033200c4170895117c20af44b4801e97c3238c8bd495192a245ea5b0cb5102f61eb409e951119692d466908b510f5a4ed409c91670f5e420c5b08cad196a008c2048be096c3331401e951126b605e45b04cad84a2111412c82df195a4654138824696a31eb45a887af19824ed409c80851a53094486f4cc1a1be094468c81550109329e1388b5984ba091a5a8d083088a0b7c1708b5901424d6c0bc8b5096c30b7c1708d2b238a36d25acc7ad0076363c9ba8d6b2d0659ba3d6cce714d61eb25a8cd21238a362a535c26921bd1eb666084450f5a29ac01e8cb494d7420c16f82e10142028c0bc8271233e04da3d6ca6b19ce5b840b893b51a52329c5a887ad1a392d466948d2b0d0619d416f82dd219a457c15c87211a321bfc0ac8b5916a20d2c5b04cc1adc21e9c42b8d75198135de204952e99835b7c660803d08124d1a6bad6e119ce29ac22286830cea02ac69093b502721c849c48d751b1e159c43887e905ba36cc6bb8d5903761bfc93480d1156136ce2b3847724d2357a6bacdb32bc635d2b71c17121995b866738a6b2d923482a47c439270d29ae535817b088a02f46c2948f0fba2174a6c56df888a5362535cce7087242e416f8269006a29acb4b56dd90ae526ab48c2df2d215b6eb698d4aa76b0c0418282df05c204bc9da958cadb309ac86f56d785ba16a41074d7785be0b840bc817b030634748e28d76adab0f8401b917b06060c149c48046ada70b7cb68c261286d5b3e12e90df847a437ab66c40519695b2e2048ca0962300a45885149a2ce4524a9a56c982d25b0a609c40918255b1e01d801ead8b1a6ca8f416f822a05bab61c4e32b195b0604580b4ad7f022c0bb532f886e4cbc38b861e80130024006945cad7b1014b37526982b249a2b5dc6af0d15414e826855d20a55ae60a98e9ead6f101cb3756b580465932afdd5fb10ad5ace2ca8d44a16f42dca5f820aacf7) (q (ReplayFast.packedGroup 6 0x754089488f83f60afc1608aeb03ff04b40ff82a70566091a198c88f19de31a20ffc5952a460cac0ff8bcb191a0cc48ad8112991b0cac5e7c06702252f2666e8a4e866307fc19582e90ce216545e782bb17922f2c2dc8307066216d425f91050f161cd40d0826b04d209442008c8d0022323c785901300525962647cf911e0a060c5404c8d9d5e166474d4bcf83fe5b825e5c59525be0b145e78bca902b056c0a2881483ff04b40ff84212cc907fe0ef85952a4607040ff82bb246a2f3c2068bca979f173c2e58a9097972b5c2e68a8c978f2ca42e68b6a97732f1c5dc40c585d219cc06241ff83be16545e483c90d7e58fc11182cb03fe089496f952303824b6c2064bc7978e17042e785cb179d2f1e5e385c50b922f2a5e3cbc70ba2323a631cc63191a17146484cef8b96325240ccb7f0b862cc2097c819025d33762e6898497932f248348c9099ab13ec27c8a129717008c90a4b3b89f613e456e412d86560e4c09683d304ba5b823b0c76119aa33bc0ac8cdc8ec31d846b181551a791d860ab81611a5d0dce201969486b31b84a0f412d83aa077c0f1832b067a548c1d382e305d2589c88286af012604b4128826506b22e2c1f3855308022cec1b98ff71a1e45ca1b9c15b06e61d840424b3b9d2a2cec760815f19eb2b9c53484f514cd2cee2008b3b1d6a395c222845710be20c41b9815f1d552e2e0ea81e32c4e10f259dc6ff15cf29c457084f715cd2b36af88aea8c7b17648c04359aa460cac174866f0cda19cc16e8355072604b412e824503ea507cb1f86a50ce204341c981e303be072c0ea91ef06b216d488e8acc86b3089c00c813109d22b32096c1df03aa0e4c19582e90cde024c336963f283e1abc3528673220a078cb1381cb2a460b74b7391ef06b20074ad8812d2a96086c124925d084217b41aa8cf5084e077c0e581d503c62cec5c5863d0aa212b43b98ad52b763fa67e18fcb9fe2095412b8e929677149424d84c508023f2a1acc1cb03aa0cac17486af072619b4b1f866f283e5b9c0ef80930d4a19cc88281e32c4e548c07d82dd0262107c216835909d24db431282492dba09c410d828b0416008424d84c508022cec7e5cfcb1f7e3ff412b8e949f973f2c7f482551d163a145b8c6ff02be11dc5b84fe99d823a8c0af96ea9f97094c12c96431f952e2e7fd8b3d967a094c12c8fe8967b3a3412a8ec696772e2c7fd968502be2cf45a084f516755a1682b8e3d2d0a3c9ab73c235050256c4124842d02615b8619582e902261abc91a56dd864e0b7435e92e712ce236a10ec21d003d5a2610d96e68ffb20943fe5631880258c28a2d1450a9544ae26d912aa7e3134c2ac93f0acff008cb44539782a64e5ab37c445048311dc120561389ba05ac9285245806e10e49224bf197e25c72080c44507be21fc3938100a7c7060c9f15085a10a4d6aa9ed613288551e62f382650a12188431185a70b425ab437091d70d1613ac2175333804e4ccc8d1545d83064ea240ecff728ba51e21f5c81d27aa206c8b088410bf613d41f554799fda59bc74a545d88063fb28f9c28523e535d61318d748dc71b8c39f5451886e137438a94130a3e11bc09c955ea7e311dca28532b82724d02935c21b051d46d6131906d0be249c28b6c03924b609742f884210bde434693883550d164196358820e9163051c9354241880a518ca3c4239821a4a2c1208239116206540c995212c424192458d28b021a02bcb1781ef247e0f2403788b120c91ce639c83a10aa141f621093f081df205c1d2819b0342482c07781348dd31ba4ac34bc9a0fa2f242df8bcca0fb17342e38c8c99fb00f4425c0271095181e38786070e2e54f260bc193032a57a25fcc56723692fd62f6967e97e30004a494bdfa8ba5b7236cc8230db12f6e1cb83d4969b4cac83e8bd88f53057458846d582ca47620ddc4452411013602696510f5104060bd8445017a04ec2b0937319a6106443f946d0fba1fa436a838f0c561f040dd942326b60404a8088d496032c04066916c96032c040688b4c86df01d4038804526fd0dae5ef836f06e20dac60b436f97be2f9c1b78bda97bf0d941b4836117bd2e4e67e913e8e13086cb7047078e0e199c38443c78ec6441a1e1c3c705d60f0a5c6c34721e52e2e5c58bf1171a14d45fc4b8b97ea2e2c2948b9297eb14ac2968bf4993b5b948688c9d18955c8e9ad908310ae1004a9a53d7aa6a4f5c9ad571fa18a5c7c93e5721a1765c7e0b580b6ae3b4d6c9eb94a4ae3711bc27e536b82fa4daab72c7252dc9310e3a98c42ad9310ecb645335886e4cd28fdc03923f55b161ab96c4820b0c74082532d80524cb2b8cc1c52b793ee62b38fb8907b0dfc41e50678896419aa10c57928412d261998b48995b431465646d987161b62b1bc1952c6d0b6607482d89a731eb469c57178be63d429e4c43327915c5620380109acb00f46b25713a1ea4d72b88c4092809508626e9420ae1f05ecb8652c9815a0594964570d888a00f49ec8d56ae1714ac7fd5709889201ec841881b001a4d6a9b5d3730ac204ec07f936aa8b342843db87b108de458442c9458ae0f100c7fb570588164842863c859218e215ab09c7b12c255c0e8fb9410ae031ec442c94deadff1114b0056fd84e2474ab7dc40525fd5be63d888592ad1141623b8504adef0eec80054578bb2515a8bbc3a722ed) (ReplayFast.packedGroup 6 0x9dc8339095014a0a74a728385001214cca8086d7292931a622185d90c5e420c13b9067212a029414e94e50da20e1400485332a025252631cbcf2326197a5e7d691179e318c17b830304860b744224c6398c62f3c5358d4a98c734345e74c299212309e3a98904979f34146be8bcf19ce11146c782df2c7a46a41388d6b24824dd46c2803b1abe29ec0b092ee979f0b7c5e78ceb194233348ff8ba6979f363c6138bcf1b1642cc65e4bcf984e0bdc1818291048632d420491af004653843db93bf179e4584a0343f787ee2542613d6911a952f3e2ca85991a022f2e01c95f4978f3384201960c976317145204ba1881641b25c9c271210629ea55ec023277d2ac6558834b15792e263e4845896fb1edc1f9916108de58643014b7b8a920e9407a87430d02126a5bbc38d01c21e92538c4052499142e01e850a8497092c5384b67808a01c21f9c02b22620fca5b2c02d229d2d561f183e1083a147c2464b438dd6475a54ac74b15292ca65c08b2f0ba22da21c3c387067d2bbe1cc874295cf0e643b783da95c32a0cb5c8e7495bb1b9484b4abf9cca051c74f4abb872e0682533c03114cd2ade87592de951710148a74a8382ba053c7ca4a77872a49aa467c23d119d29d622295e294df077c5e7422194de08841234a6fa99a0932533c2370415298e017916894c3061cb1a48cf8062530c038482d855e4c1a165cae719e9092e534875714dd07fe20e842b0c4904b6233848c80b71014ad14013825a004c02d821b16cd016e882832b16fa0cac0ff8013060e0f4c0ef812d04960b2c55e832b03fe004c18383d303be04b455d805b065607fc009830707a6077c096882d151521ae368852d072251da416c32b03fe004c18383d303be078c0968ab7025a07fc1958013060e0f541e981a503be072c27d8a770e92233c45e888d0ade14b419581ff00260c1c1ea83d303be04b455f877315710b2e125832b03fe004c18383d300b60f543a481cb03be20b427d869906ba1b4c16588cb118a22e4411834110d607fc1958013060e0f4c0e581df15050d061c4834090d7233c44a82eb227e045c53a482d865607fc009830707a6077c54981ff0656004c18383d303be0ba43578aef0b9a2be2125c32b03fe004c18383d303be548c570832b03fe004c18383d303c6548c0ef8add00b60cac0ff8013060e0f543a483d3039604b4a9184f904962e846148389022e0d74369913f105a2334174868d0595092e02d84f9065607fc009830707aa1d241e981cb025a548c347824b0646173443582cb119622e4362486baa460cac5338c26866314b41c8951285970d74a8f424b97122ec41c4811706ba1b4c5c9951e818b21ac2b7405b86562df4982832b03fe004c18383d303aa077c531401386562df4009824b018a0b2c53081ff00b60cc2031cb2916aa2d0c59c82931f7d016e864806300b601ac0fd8b2b165a172c4a4801e965b250c00f4b2b9276007a198c24b0596298400981ff260a318c1988a6300ce2d9240ccb2b10322dea595cb77165616fc5964b778b8e17345bb4b878846535a5b2c1df0171299e35782e894c307540b642cb859610e453081d522ae2f2c3578031178d29861658a6103c6589a467c32311290b2e57e801319de0e5c16581ff16ca0f640ea81df2a46299c1ec81d503be078c19582e9006a1a9404a8d6314d229c427a88cf0eae1d345c348cf919e41625b3c1f5048d2cc65b38b3098c7318c2e7931e98c72dec2e88b2a96cb092c16e8cef061645f40b88a61825a34ac195811305d21abc3528671006a2d9404a806714c1092e677839703fe04b4a91824b084210b4099813703aa2bf48ab801507b21abc9b78177178f2d94b014bb9888a1e5a5b2c1f5257e025a530c5b91771233e5348a610a5a29ca339c8cf24dd0cc65e38b64849734bc096824e802733bc1cb8d2f025a04e4736801280bb0cc4631401380ba07fc0f183d90f0204e4697812d2a460314339824b08561084634809b00263372125c12d1a5e092c634c20103fe01740f183d90f121e1c0fa84bf25bd19ce09c8e5f18d2093a02ec1ff1aea33bc1cb8d2f059604b402e92bf016a0cac17486af2c0501761958113006204e4b13805d1722358c04a881480bb0cac089803102720ba435286732a46323c04a841d083e04cc0628cdd00ba2d72647c1391cda323a6bac13919de0e5c697812d03be35d4736d19f026535d609c9627102a2cee01a8d7495cf04e459d8ae69cc7057c7fb4d638836107c2a84d3d9cda3fea677c32b19dd34be195839519df58fc33682e899bb0cac00f8031022506760e58397033932561ca82212c7d031619580c499230a04a66824e97970cac5e54c8f8272589c40a4c8d883a10a428d4815902a32340ae8f52991b20547314c6988425a92247c535091d2f4635d86bd0f152f365e68ff51ff92f3637c86f7203907fe19581ff16fb1a941744b6b87c216b25aacb6d16aa0d6c59c41ff825a07fc15682b9048d23465b588d10b8a17445e64aed97022df459741ff825a2bb40ff82bb048d2d9e5b385c50ba22cb25b3cb290b8e2d9a5bfc3e1111f182c2d642cb8d7a0e64b1f41ff95da223c16581ff04022baa576caed111e0abc5bf95ed151d2dfe1ca86bf044658fa5b5c8d1192a17245e8412f825e0662598cb6b166217245bf4aed83fe455c3578aec9797))))) (q (q (q (ReplayFast.packedGroup 6 0xe041df5691864e0f4ab42cc25048a2fb2b3cc6a11691593e205918c99a33344042564996ee1f4436f56438d4644c2249c6b905ea21b424941638286058aa87c1172a1d58e64a080cd1425551608b9544ac6b242c49a963181a224f2b10c0d3019a244aafac1432bea39d2b0cc9cf124e58360658948abeb04ec7324b778d6e08645bb509183be4242ac4c8b927e55516070950e9ef30b141cc8773226a33e40e695451ef2198a40cc8151031558616287730cc95516373881720e21d048d284e9003a18dc30a8664aa1b0c9c1ea53d9888a524c9ec8c10a9ef1924111864ea92b10cc2d48620a66310cc1fc5325ac9216e2863c445218e1162452c6f50aca22922b4c5692d410676074819ca55f1c5421b865b04d6558431195a90b4e4cc423f93caa4a307e41244c0787620554a7b4be597ca301a8a1c4c7228613328cec6c12c412e262b28b89255d4166a8694a69eab1bb4ab54f3f8436416268dc5d923092a962228aa4914b46747a444e19902320c3ac8c3e828713843cc88a502863d8a452c8a505220fdc0a781431e72322c0ad8139015e346c99248a59e7e3d548a988a502b63ff27aacc8b028649047ab4f49a85a51ba79fc8a51916050c0148f491d9a1114a498f3e914b322c0a781431e72056c09c88a524823d3279fd2411e8132f62378cbc914b00a42018583114a3fec2209429277e11bc128907d2b121472452c8a52a8a3b3a40dd0830bb2206c006909489c31384b354d19acea3ff2270c4e1191705740a18f6489c3053c0a18f390052056c09c8f551ffa13847a684052d7a3b3c6458f3e89c3346468d843109c13d5609c815b0286053c79c8d191a3610dc7aa8f4d09c3494424284df09c20d527aac13902b6050c0a78f39292a3fec26e8f54a92b056c202814300521104a1480cd249a3b3a7aac405086e160c68c8d1b2ca2147c42c870f0e2e5254a0091d71ff650c47aa55f190b209447804c8b84ae5962644cc8919161d646224c098cae503a452c8430f6210dc2bc84dd1149301617e82f903412f9e3ab84f52d892f966028be70e962f92602c7530e9e3012603cc0917d21d6460352d784c64b5cb0155ed864e0cbc10655eb8856579e1c98395049d56be05a88eeab4743c410755858e161c448eb4849908e427c424916102be1bfc28187cd882e17ea06dc0bd09ae11dc9788841108e41fc3e6909f01b5559618382f904855506076849aaa1f0e2489f81890fce20aa970c381282d21d623b83df09fe21c443a881b2182175c970926ca2d309b48b454d789a6476a9ecc00127b10fae1ef83eaa99b03fc012924c919f102c11cc57d047111562ac84d308a9032611e88cf019201d2a5dc13110294e0612b9381112e2284841837b212a0004a37525584c2495484e54958882555aa31c445080a518aa3bd6ad0c4551462f3843b085d507e3b78740a82b1b4c1a05229843648a41215407845e52ea947cbd9030e136c9475391868e47d29bac2531f154db62ac94a8a63f1aac17452d7a5ae083a2bbc57728a14bbe05b90c4a54741b4b7a8d1ea543179c21985090b525612937c22f254148a617c828ea32346442294bb784e2099c5db5153880654ea66dc03d19b6454c84a521584ee225c45091610dae2144404885f20ce0a743aa949aa41702acb7151ef880a33ea8edc07b2cf1422e16a8383211640728cfc4f5035a21ae3a6886a8a27144caa0518f864a45ce347950e90cf1a4c24788670d89417e3ae905ea2630ccc88b507b8732482a834c1b509f2463c632505f863e06d4a0a8894a0b30e84af3501d8d360d8c1734ff1836e0f0210ec033043a46327a9c4e70a9539b628885889b17038c0814d7583b65afa6afc5350722123ca89886d11ad34be35294fc8bab04940cd40e783a64afc0fb80e681ef03dc2ea4d2b81ce004a690c2b307b1343637191070c453416204940099c3110cab2448ba4fa10e42d492e90916145c3e74ccd88de593a343c445088639721fbcca118c65b6c1fb868719c10fde6318d01194235c41fb8d4a997b16541f94ca19942363a656c5d908962152650c5f319421a1e6318d4b0d0e19d401a82690b5a56ba650cd01194232f46a596b719d532866a587ad2cea34046568ccd194200f42029639282132b63d68cad1a9534066318d4b2db208f401895ea99ef11bc8ad4cf5881648c2677c4d30ab24b52663c73523b532960ec8c4898c74d1c6a54bcf896e12c43ca4bcb8e4e21fa3e3d3912c621f1a5e2c7b321822e5a4a8cbc51a4225425e3c0ad21752f16b69895104a21a1c33a82df05ba2f142d68bcb04112f164a8825105be00e45e74951978e2542535d05f23452546535895119d632f463182df05ba0974aa796650556363c2eb8bc504112f3eb4b8bcb8556091a4a8c95118c6097c63182df21760ac4123495194d635c44a88cbd2452363a535cc630f5a32b45358bc712a2363c6318ca5179e2f2c2ca967a979700e45e582b72b5d2f3e3d68cad2d952f1eb678c6294d725446c785d90f5a318c5358ca519c129aeb3a8bc692a32f3c4a88a6b198d25465e78dab18c633bc67b840912a133be5e78c631b561eb4656c0ad195929ae5e78dab18c632945358cf6978b165483d4bb397662f143a787590eb6322229cc55d0a71337613b844b2545323e20293ce8daf110c2ec889710a218bc45088092106) (ReplayFast.packedGroup 6 0x16543288e3d1c4211042018d448ca30fc42ab81130b521024328901b08822c440ad8fee8ca30fc42ab80210b2a2a2a283c4d302ba4b5221fc15d08ee134c74b43f18ca200c42d485f31b1e42141f88507087e00d401086ed0b2a2ff484483ef2182216ca02933d1b8d2ff62f986511b1e4214283843f0b52182c30484092012156462c467d8d7e19f2304c4090be6363c010859507de430442d9405267a141c01a8eac8a0f0f1c304860b0a0e2ff2842c651087e00d401085a90b2a4214858900d267a3ac2858c4092ade500442c87b126363a6a842c0310b5251c484250899b7e388c677c15d19dd4216328843f006200d401085a90b2a4214ab79401296a36fa842cdcb267a389221fc651022600842d4843f0b2a40dcab79006887f194408983c7006200842d085a90c12182c2ca843f0b72088c92e443f8c9210fc1f882db200d1946328811320512ff622686488ca3044c1e38031006a005c2d486090c2e1a9c3058651091a1194231842f17fa421480285952112113499e8eb6a1131654227854f02f24aac56a92ff1cd2064405850858b52194401a859509a611bc3768ff702be3a5c74e95490a053a5ea1a926c97fb16a401894708e8f564c8094651806216a4305865108ee51c462947238ab64b52328c5a92009141e35f80170b42182430b8651085e1b7427294aa8623139ca5541138b5200c4a38860b09d60c440fe850711a21afc38780310b4218648b291112606133c26280ed0b720bec08981d315a9141e275870f0e2a00c401a8017002a16842d486090c2e1864353860b0d76438417b92172956444421792670a0d144e2e48bfc8a0f51c42278ad5230e02ca188c515002e182428980150c320c442a287232d590c4630486192d5a00542c186190c12141c28a8249026a0e6c098850f0622068407a846c86231454283870f0c121864b618135026252ac124839b062206823a0c6bb098919f635d88d08c9f40041298fd8878f0f1c275c0310b5210321e3c61922ca185c27586db0d7a07f42d086090d4e182c1e394aa89d71b6c2d086090c2e186435384eb0e7a1cd48b2864e89d7182430b81fd0b421a9c30584eb11a21d8c87082f9211113ae35e80170cfa194456e842e878f1b6c27583c7220e1d1c74b88d089d700d400b87410e2a1d8c4688643085e13ac0ba8f8d902a2ca23a0c6db0c9e0c1c17c85b921c22342333c3070b72442a327d40d002e1af43a08add278916ee333872c8b2316e42dd85910e7a11343274f3f85720acc03a4e97860e1cdc2db4e73844a16e243ccd1f20da11bc2ca88790a05337612b8cdd04ee00048584d21a10a459a63bc03308160dba63ac6130eee1c7a19ac3351e7d31b636d869f0ec61c6a633c5292276434ca8982ed2911315e19782c1228131563bf8327055e588a61ad0e72d2d30961ca82ad183b077c8e746d78dae5822607cf8d1692057c73d4bed8dc21c825e0c6a10b592e7e4dc8759136d2dbe34794170d8a0bb487d432b847e00c403a832b040d2d265a4814f02a63a5a5a4cf8d1ce502fe02180be962f0f8c4fd94ab2b4521b607083830f4921a634787570d891b261ca82a707b51a563bd91308397072c5a48c7285eb345c17341cb8d4a30740e58b170d46034462a41cb8d8e1a9460e86a318aa1a7c63b84c1095e317c62b81cb173e549443790ef05ea30d418a838306c61a540d783c085eb1a8c62a86a5183a072c5cf869f18ee1b1c2608c5f095e315c63680d316de5494434880d10da14ac2a786b905aa1a846338c2503aa303c1c686c929e60bd45f682131a422f02364c2e51ff5072e36386c918ea30d41cb81cb07ad31d63518c5518ea1a7c63b86a5183a407618a901c98eb12bc62b845f0d3e31dc2608c5f09ea1a3440987a310c6233423e86c70d42319c3528c1d0d3e31dca4b8c3506c61a542cc870698db03840728b17095e315a612d0eb183a1aec1ca8333226219d433886a30d4231546128bc1054e086c1ed810f01a22c5a612cc670b8631cc2de8c6c8d2b0ce426090e118be1d6c63b4669838e02d22c6c6192431039e2c68bed01ce307463a81f52d6e2f022c6c58d18ea039c60e8c3518be1d743348afd0f1e4002334c36715fa31da2c6cc7501ce30742c688bf21de30d462f875d063e19a45e08695184a2fb414c96c520d62e7a612c669178231d407396b718391a563348bc118be30d458b81b718ea039c60e858d117e43bc3ae831f07820f0c1c0837f05325a14607466998be30d458b81b718ea039c60e858d117e43bc16e875d063e0ca40fa8bed0cd20f040828381173e303c38484cc8cd30d9c98f8c768b1b30d462f875d063e225462a8695162e06dc362869118ce16340fd8bc08b1b0c7c362869118ce1a3c63b86690cce1ac416e86b30b8e31cc63686bf216a16346078381052e51f410083c501c62fb441a8c571046118c83b96cb0d151a5661a831f18be1d7444a952318a9039e63a8c5f186a1d749f98c75186a317c0738695063e22dc40682e681cf1d7418f8a0f06be0d841b1834b17da2dbc63b8c25048a1b84a228c0f173e4fcc45f90ef20d60a5c56d8bc118e6184c0738b1701a23154b67c51717695b161b396c518ed5b2e3708c24ad8b0d341b28c25288a2dbab5cc32f05660f52b5bc2010b9a319ab52c1d5239d5a8619782b307a505be0d2816ead2f)) (q (ReplayFast.packedGroup 6 0x194c3648909120e1d2c48246c9813e0f849bd935928e2171411f8a5514ae1d3c3a689f9146e079436454898c7e49729bdc3e100d210329acca0b141a1d2c50752dd83e6198a8efcb9f135120b61f08fc283e7477c9ac937b23be4b74305860f07ca07cc2da809f278a20b4a448e96a8fb51f44d05489a11251242e3947c9d2f3a5c4c4547d94aa0d9c4fc4cef99de2392a35c3e11d3551261f08feca6f7477c96e860b0c1e0f940f985b526f64c1aa1ac40d097e01b29e2c0170c4d4dee04f801705560abc3138db4a5bb477c1f281f30b6a027c21592dd147a4dec0ff96ad04920934a2482ab055e29344c189f30eaa1d4c2e78a2f149212f4503537b85760adc30989f3130636d452585cf0eb6281c25e8a2ea6b30aac98352dd8856107496e82610c494b768ef809f0856184c12482b105560abc89292dd130227c452285c70b921d545208a05097a28b296ec3e1002e006c2e085bf0b8625e44c392bb881a4aae261806ca43316fc50551df85220fdc20e90b5239f108ca3c5165802e151288ad4f1040d43ee5278a4721cb171c4c241f383e6195c87590e1066e09acabc50e18856107487091170d421872863c2f70cea445a0f9c4230cae07cc14883f7084610ac32b85f5083a0f9452391210b722f24a7b8a3f01d610ac20e83e50846484c36d90fca16b0f846b74db59b6a292a858c9a10b8a266a844c9a11336171c4b8508594163db62e38a069ea71d3c4fc4e9792ee1d644c34db594921d644f94d9f949617244c44d9b93d2282c3ac8a0c9acb294c527875313ed35165288a4f0eb227da594cb291469302648381db14712ca65288757149d2a2e215826104990dce529874f14a1027e5458fa5013e3acc6a2809f1d660f848078f1b06e6410cab8903086e7027c75983e1201e2a2c7d28423083a366c1f2842b1b3e2ca490990391e360dcc8184b29813e3acc1f0900f00562ca4215841d0c4a30242ca90452ade40c26a2c64f1fb22ca4545900107b236d267dc01700360074a7c4cef8b8e2412637c4290846574a303c60712c206dc4ac4a8980462a22635d1210c99314e89089769837100c8074b299652306c12e8fd89837400404f8a8b05220ec41ec95ae813f027c8184c0f937e0d5c4ea4bfda6f627aa5a4c08b04992c5e2e18a06813f0f8404f900e8a17216c3d594c6813f027c7ec841d217202ac1348b291e3638c41f283e1002e142c2ca820f041634bc1619121081a0172285c0ff0a150d6e1ad834d06a2268a1adc99106b627ea586cb0d13220d4c4df4b0d869a0d2c4c64607835a06ac4f7409f95163e945a482910cca2a2c1488b4907b240041d888ef0f5a10a420e84231b3e027c3038b17161a24e258bc9fb0856107404589910c4a0db44df91d321d607ec87289f912ee171c4f9409f9b3e2a2c14883d920020ec447787ad085640e42b381591272022c8fa91d304e22c5c1a38f6d013e3c6a58bc42b083a005c1f194ab162e1bb43e74b4996922ca25c8c567218d2d261488a8b20020f641d889f696532a2c7d24b0d82a24002545ca8b161a2ca45a4968101523aca5a4ca8b07c22e44054840d17fa2d243328a0897fb2a2c137927d132605940ec900113d20d341b389d718d628325c8cb291d652d265948a8b015a3aca594cb0d151610ac78d8b29015e5a0481884451c6233ecb294b299e3640c42228b0d0056100c32793be961b0f848074a8b87c22c34ad58a8b1fb2005c00d92dc961b0f845869681201d2c3600b801b22292b861f08b0095172a2c5704b01a8e256aa570c291120619948628eb29517240c1488665151609944734a8b8522193a423c22f19b5036e0a2802d01b51d1e35385ac8d0700ac12992bb010519f649c89d506ba27ea328c191172118260ac91cc8a8b53c43134507804e1014a5745058e6215f427394b11ea6125c25584ebabd25192170c2e1018652aa21fc2fb05d24d621f8c20503f90f1e23b8d6483fb05dc536402189d60082089d0e911a10086305803503fa044c1f88021078e19f40188017002a16842d486170d4e1c7434186dd0dc21514b2b9471102a05d45b443c78afe1de40bb8b29040b303c0a88b48804308141e383f10aae044c0188035004216a437685950e8e141c2828407087e38ca283cdc3080e3a72102c3c707e2155c0898035004216a437682051d3a3ad475b847709a651aa102c3c707e2155c08980210b521bb41028505a022141c809420587e208140fe860b0b2a2c9409c850511a212cc2608b0118a51416423925c89fb53dc8748648878f0fc42ab8113078e08140188035004216a430586ed0b2a194427e850508122b545708a8b0c112b86305861903fa0fc42ca85a9004200d4018865109fa14142048ad50f021de446888470592161c05c4847844643a2304c58903ca07843048c1b18e630bc58a88470ea631ba423c4b301a2314a304ccef204d14162ab86ed2112100c1f78847213e057428244fd8ca20fc42ab8031006a00842d486ed09fa371c6df84d308ee100ca3544fd8ca20fc42ab8113040a00d42d486ed0812182475084d3280a216485584fd0a02034c0668ae1155a07845864609881219441f88557006a00842ca83ef2182216cacc97110c123b22328c3f10aae044c0188035004216a42ca86511d7e3a7c6e284410806477a328c3f10aae044c01880210b52) (q (ReplayFast.packedGroup 6 0x155c3a5947513fa204cb6288630aea27cc23e8ffb1fee1714230845f0a6d2dae5b5858b221e24dc4fd4c09856e19925b5c3e1013e07cc5e6893716d61c642c5809f1a8a5bd4604963107c23ef2ba1ca430b7e36d2b7ac09f14aa1d4c52c858b1a8a10acb7a574183e60f941f080172b7e082ab7ac24908565bb4373824c98135bd46045631857a241a5b5c93718da2daa645c6a3091931b60f983e507c22f0400b90eb041a294415b8c8a96d7005c8b290eb041d24de0f9871e8ecf0f945b547198b1607cc04f8939126e1d9c4a48c6d0eb61d544a5894d0d3e1b6c38c4c6d98da24d43b38d2f129131b64a08767129224dc1f083e318da242cba0894b0d3e1234b185741926e443e0f9809f07c22f32636c767098225223b3c9370b1624e40f9809f002e006c00e87590eba1d4c4a58941129a251c3b386db221e1aa43558b2d127a24d4068890b097e172c49d49378b1624e404f842907c20074ba08c6d12921d743a98941129a251c28786bd20ea1b6c4a8893d026224b48eb90710d5624dc49a834b1e9a3bec068817b121623840f08f8898db162c49c974103e6027cba189410eaa31b44a657438b1624e4ba0850f098224f44858d2f01a224d2ba0c09f0852107428f894b0a421d642598948ae7f293c529874b14a15cf63a88a4eae7710a43518b54ae7310ac2119699872a5a62b9bc41d002e025415c809aae6b005c00d807103be01cab99c94b12921d5c4a055f58a8e205a7f4c3e1157e160cafa458b8b163fa4b98c2bb08560abc12456c587ca5b127f4c1f30cca162a585ccef11f9162e48183e516160ae485e85b903e63fa4523842b2e625b5c2c59154ae631b244488a3f0d4244c27f4c2b90cc92c2e0f98b0b058a1992585c42b161607cc20e83e1002e44d44cf809b1fd15cbe4c48a0d0b9e290ab96c99f147e17e45284bc9979228fa645c1f30cc92afe6458abe96034b6c580572bae565cb451d874b14715cb63a8875714b15cae52a8a570e9a28daaa2c96112822774aa2891eae531aa4246572787ca16f2b92c1171e995c46b888a590eaa28e2b88c75b0e9e28eab7ac75b0eba2952b40d68114aa1d7451c56eb89622862b73d0d904995b8e52b874f14a95b8604f96810eb21d3c2d98a56adbb027c4fd89f90e961d5c4fe85b313dd3ef6b6e8fbd07763e22b6ec3b3076a3dfab6dc985065e27dab69c1db12095b2e3ab89eead031d643ad8a36a1c3249c3ac89168c771b84878459d8856588c1ea858b8726093a0f9c58b0b3a438431d86130c1607cc62a55a3940e44844bc4c5587ca005c5249121041507ce2ce863b0c16184c4a8858b03e610ac20e83e5002e108cb4085cd18aa1af436d92132b455b1631c85b498ab182c309809f2d2e1d4c62996c318aa2e1c3314c55802e315410756c387ca16e485ec2fb21795a5e1f28a4d2242262a629c3e518a627cab40c60b013e0f9451e85b50b7218e417d8307148a0f543a989f08c7743842ce858b03e6027c1f283e12d0208a4b4b85b50b7218e431d96b726b21034b6185cd14861d2c52256c3860e0bec04f80170036295452b874f0e9a27e451b83db03ca4b6ab5bc5cf0ba2290231dc42b07ca07cc2c5859d21c25a04b4b85b50c76183c12456978452027c1f08017003629246da8a4b0ba21d2c3ab8a07149a28bc1cc84bf081a12c4491806d142e07941ed80d1064e272ab40d0e10b3a162c0f9809f2d0229246da8a4b13061d2c3ab832f149a28bc8a081e511f95a061f296810b695a161f28a3d22422602b40c3e5224218e44c389890e96262a870c3e5002e43ac870912121da0832b29c97512f6034c49753c5943a130c8e7c0d11251439650f80d313a543862ce801721c2184c305910d04154386875858b1396027c52590e5149a1d3487050e58b16292c2ce842b083a43944f996790c4a3de447e50e5a1d6272c04f875b21c328bc26084b31246034450b459d8b1607cc1f28a47224216e417d830721c22f242ce83d513ed162e2c590b50be6363c20e91ce9123439452746c98b8626122ceca4f074e17cc04f83e30d861d4c6a28a3f14a61af436d8d8f2955162e04f801712a21b249e2858b03fe083c88686ab112256ac2ce85bf0ea62914ae9c6bd0db6475a2cec6c9278a162c0ff910d0b3956ae4fc95938b7e27c2448d3c50b5e07ccad786628b174f1436485af03e6027c309858b0b7e290c3ac86632b5e27c22c5d3c50d92162c2cecbb126f624122c5d5ab278a07d430986c907c2162c52189c906c63fb22c5d3c50d9a1a34ad581f50c261b242f9809f002e006c00e85c10b16167444887a32b264dec25e89070eb653e2ac9d593203a2702ad5c5af278a07cc33195af03ea1b244fc89f10b8256aaad7d6d722122e1aad5c1f30856108c36686a32b56440cb6b8652ab5726fc4f489eb01a2130c48b55939486170450652198b7e24125d8d2191762281290cc5c1243155264ff85c1142953ce4e494b1a96228529e2c6c9278a170c2e385c91482281487584b71392285426194b181a224829e2c9810b8216fc4bc8987096e43ac4ba897b09864f12364c1f30d92198aa4bc0d1124d4f16068890ea5bb171c2e48a0a8d931b2492e4f5389ea2502364c6c90c1e55e49e2860b03e6027c31f8f53064e588a7a9ce970b8e29547a98a568d934b74a78860b0b5e027c21584232912) (ReplayFast.packedGroup 6 0x4e404f875b0a2208cc15b84c1138e034c50945118eb20e9cb4089cf0196034c87084b514350adeb1089c30196246a119c4b32e7507ce04f858b04660adc33c851103e61c6c49b84b321c924de04f81f3126e08cc288874f13a22afc0658928957f0adc04f867903e6162c260871a926f08cc15b85110b1626fc06580d3122e12ec4f5471bae2227f44fd874d13dd07ce2888679056e162c0f9809f002e1c6c408925f0d3a0832408d4fd13ed1c6e55f89370a1e0adc260869f0a2208cc09c858b03e610a400e871b0dc204d4408857503352afe2c189369027050c74981451cc9204609c801d085204c41f08aff1022204c4de80cb122919e62c58abf0cf227ec15b8233027207cc04f83e10fea2f3255fc2b70d3e1bbe86395d28cf30adc119813903e610a420e83e10cf212ec29086ef0466144415b867909762744431c0d3143919e633c823302720adc3fa81f307c21bbe377900a8feb10a420e851f09661482377c23306d20f847fa46798466144449480cb13a1144687582b688c329443ad8a34856f08cc2c5809f0a221bbc15b8d4516d65a0400e8139085243e215bc6ef0466144443189e50fea007409c8429026a027c1f0846120ea25ac08b8d1d2ba619e435582b690c71bbc3fa8abf10c60b7435595d2957f1bbc04f801d046604e42148511026a162c6a2968116d63fa2377c7f5003a08cc09c84290a2204d42c581f3013e0f941f089f9157e35144fd867d20165b1437786f50eae36d44f78f5b12b20e942a387430cde16b4ad54abf8b1627e43fa8c092ba61a9c4f885cd0b7e314a3fac01d046604e42148511026a162c1f087f513ee2dac55f858b0fea3ef44df89f9013e27f43a58b9f13f53ef604f858b0fea27dc5b589f913fa1d2c88a89fa96d708cc09c81f3083a005c04d90f701291fd604f858b241a007411981390852144409a83e1241e1fd43a989e714a62dac409896f0aea160c0cd4b6b90c6027c3a9801d046604e42148511026a0f847de8abe8feb027c907858b0fea483215bc3e107c65ca415b46798cf208ca3fac23303e61c7c33cc7f50a1e0ada288c2330b1607cc04f9631241a2dac90786e10a2219e443182b696d7027c2c59631241a08cc0f989f913fa1d2c4fd86e10a2219e45b589bea41b5d1490656318b16027c1f283e321b258c4b71968113f25b2c4fd56e3846604e40f98429083a1aa428d871eac6308cc09c925120e13d6e4ea8139085210741f0811706823d6c41585210fc2058c0d39567896a245a928c429003a04d4afa8130a41f5b8c3ac875314b13ef616e86ab2ba604e420e83e1002e026c04a82bd10263ef40e7896ea22b162c04f82dd0d56574c4fe875113de00741198139085207cc28890f9826a3fa2636c6bd0db625448eb4b9f813e162c1198c09173e27f43a889ef0a1e2daa604c95113ed2e7e36d86bd23ae1aa45b5c0d313d5218e04f83e507c20f8c3ae875310c61aa4246850f2e8a28d435e86db12a24442431c937046604e4214841d0a3604e421483e1003a439483a813120e2204440989bd01a62762409c34f2e4920464aa80d312b91fd604f82330b1627e4230850f14362bf438cc0cd124d1446355915c88c35d1451b86bd0db65d2c4a891d70d521aac15bca1b01a6273a119c8130a2211842c581f3013e10ac1f283e1056e16b433786a71a8a1c644e78a552dc60c5480e96c52dda20446da8b9f0fea08cc9288e96846708641f0829704664b74024840c8e3307cc1f0809f0a22162c15b83e50b5a1a9c6a284610eb25bd487b8906856f204c288846116d61c642c5809f07ca005c1069121056e1d64ba1875d07ca448428a9747221d0ade4098017041e0834288846116d61c6404f842b083a0f8443185150a2e5d1451b86db2e965bb415b8fbd27ea483a431c01710260834288820f0b1607cc04f8c091a89204e288846116d61c642c581f3013e43e46a288631d2e204c3ac96e32d8a36d45e085c314812f061f283e12acd204e04f85110b1607cc38c8b6b08c243e443196811a8a0f84ba08813120d218e0f983e1013e144438c8b6b08c243e480581fb03ea5bd43ac8a410bf22682409c1db057a3ef2288c1f3002e1444b3b869d87ca0f845e0451188c2027c21583e507c608a434e963106e614440fa86a52dcd144604f869d08c208a4b1894f116d613bc38c911518da1d6c288469d88c22dac04f8429083a0f8492f90eb0d9a445435182b70a32160c7de4511939a28d451f869d203a144425388131432289c431845f08f9445600b9115041d43e604f85150d5643e4ba2574d946a5d2e3ae8a4eae9317344bf57478b7e28baba2d74514761d4c51b57458eba1d5452b5631a21a2612a7eca530eaa28d2a3ac0d109822492887ca2d0eba2902379c3a30c7e49aa230c58b08c227c40f983e1221e27ec80585f9132251d44fc86f303ea17344bb46f393e20f9400b820d22421bcaa3ad10f08c22dac214841d002e51d428c86a329fa1b3410654758b162dac38c851113d643ac26089bf01a2245a887c46116d61c642c5851513de27dc2c589f1002e443c4fc910d2ced443e2c5809f0ea227f4b6286f38b7e27ca230cb6b03e60f941f087470b1607cc04f83e507c211845e08d4488c3162c0f9809f13f60f8480586f30dee13bc214841d07ca16b486586af0d4227ac28c89bf13f2)))) (q (q (ReplayFast.packedGroup 6 0x764b0641d781ca027c39281d72e565cfc119874b13f22094436c1e51209209604f874b0a420f6238dc0cb124d1486162890486e70c9c1c983d68467027c0eb87252e5603944fd8373143a1c6c25f892904660774230c0cd129508ce04f81d70e4a5cfcb9580e513f608cc23091368467027c0eb872501ca27ec11983272e561c6c1b98429083a108c2908589094a53fc2aa471b86e6287407289fb04660c9c04f81d70e4a5cfc4a8972b03e64d641f48a430d5e117ca0e871b03c60f5a38dc94b09272874066892886e7075c07289fb013e1c94b9f837308c30b1448343738e4a027c0eb973f12a203944fd82330d62117cb95832706e60f6a22fc42b08520c2c1c98b4286e70794483423383ae295404f872507ca0dcc8908a4b2e5608cc50e84b10b8a4d621b9c233143a075c04f87252e5607cc00b801b09624d6425a80732b7508ce4e883730466292c0eb8a550b8e26221b9c0e513f6027c0eb87252e7e5cac16083d903c6473a119c1d701ca27ec04f87252e7e5cac1f285b9120e0c1c17d82c503ca0f6a0ebcd2f013e075c11984b3143251d44e6423394a21d3451a41d78466075c26184b7125243ac50e80d113a1075e498823303ae2832119c931013e1d341198a2d1a5e130449889c9096652c2119c09f0e9a08cc26184bd096e247c8758a1301a2271a119c09f0e9a08cc1b9845f08c2590c509446189660f942e7897b2242170450b445f940612cc4ff4373813e1d340f983e9140607cc1f484c121d6246406889c084671c9407281f3013e1c6c25989f713d624c425e89f107d227a2072c1f3013e0e9c07287250e9e1c6c9078373097a12cc4988a0d03ff28741f48a4281cb03940ff8a55013e0e9c1198d9b08be174474b445f94aa027c6cd83e522420e8e2e28db4846703940ff8a55013e0e9c6a28a592d8a36d42e38e9726f6241a0ffc0e503fe24c452841ff81ca43ac4e881d7141a12dc9e241d7948607cc20083e9143a1a8c366972e81cb027c3ad823301ca075c0ff971108c25bb433786cd10d907fe0eb823301ca07cc25981ff104a12f4b9385f9094e0e8c31f96ed0b661d1433786cf0dce149426086cd08be1f9c1c1893712f6285c48d8a110926276249bc3e9130228f44908a2313be124e18d821501c60b5c249445f92f227fc50289191402275c503831b042a1a6407186b908be0b5c1bf908c904b07fc0f98511104907fe26089311432249406890eb1399075e11980e5013e07cc0eb81ff096624dc4ae8373097a24c42fc495d83e610ac21185b3097a257487689310c9925764ae8a0912f2281431c8b1692bb144431c895d07d226042e48a3c92bb552450b493783e653c425e85f9157e19bc36645f9941e29141f48a1e83ff027c3ad81f303fe027c230886d2e21075e11980e5013e1d6c0eb971108c217e4436c86d145a24c6414916490db25fcb6285c3145d17e604f875b03e607fea7890eb0d9a28b44e386a314260fa450184c301a2247a0ebc23301ca07cc1f2886d097a075c128916503fe12cc49890eb22421304a7985f9248626ac4ad8a071382246435b8219062a03848454931846621b40eb825101ca459425e81f3002e006c26090eb096601cca7995bb141e25e4b628b1690db039404f83e507c60dcc4da89690966129c1c08a19144e1ae44988a3f29e21a844c284c121b20c6c1098297124a278c0d582d706a221b486d493183e60fa4412c4bd1411075e11980e503e6005c00d801d097a075c498893b10522cb41f484b31279075e11980e5097a07cc0eb84b3126e2094a78895d11ea0fa447d495da2460b0c04581ff0cc924de4c98bcd11e120a6307869c904b12f400b801b126e20061f094708fff26641f489948ffb26c41f489ac8fcf258c1f4895c83af08cc07284bd002e006c0eb81db00de07ccadd88f08a830c741f2886d16ee084c47e912111c90ef63ea8102870f0f94ad141c78fce2002072c09f0eb20e9c4a48d452d02483c07289e50dce5bb40bf89a12da62f34482417f885652ca072c1c7013e0e9c3ac842b067a1b4c1a88aff21c2039418d83151d2e273c0fa824c81cb027c3fe968105ae0e9c9078b6b12d60e0c0bf95170a8228a4072833f104e2dec3f9417f8ffa5a040eb82d712d60e0c1d38d4507ca477c4828bcd13420a541c38827105220943ff8837077a05fc10882190b6e36d20bfc7f302fe09f23fed68103ae25ac1c1920f074e351431486390c7e36d48ef8219120a2f344d08295070e1ff413f4bcd857a5b0257fc2d7074e027c3ac9681241e2dac0e3896b0706351418e80e115fe1fcc5cfcb7b0c7218fc6da821923bd2dee108809f1a8a0f942db8db5043208548ef8e9707460aac1474b6b813e35141f286b70d7236d451486390b6e1504183874495ff027c3ac81c712d60d441c1882721a9071e04f920f2d020e9c6a28759074a071cb7095f50a8e2dec5df863f13ca28a46da8c7d23be303416b835104322bfc04f9681241e151c1d280e903412bfe493831d01c61fcc41390d6957f0e94a9c4937898201ca33cc3e91459144651f83e9143108ce11990eb013e1d641d381f32d0214442c58a1b019a43848ab86af14820fa425f8d9a8b170f841f186b10919144609c809f2d02483c9288429083a0f941f185210d6243644f285830aea12d449381b11e72045c0cd896a8467) (q (ReplayFast.packedGroup 6 0x1bc5b58b7b066a194c474862d177b0d748064b7b8e4a0f841f188e318de550447b85352012100c8154b6b8d762daa5bbc0ef07ca44843c28b7b16ed2e7e5d89685140e172c524493b929225142e2893a96f703bc3c48785065e1bcc368874907ca44844a88ae707c2005c00d801d081a239c02488fd120a53e446f832510d222d445e913b0f420cc459488e311d20e5c38488f71b1606941e94b298c5a508a379c0ef165203bc1f291210de624243b5877116862ddc473c3e111cd2d0e00b801b003a2d0a473c06b08191bce48480ef0ed61bcc48288ef11d24b841b3836311ce07d44754b7791fa23c45b5c5c512092d0e47794f9036e237a514cb4313da28a441e89da9687362c48b8915107a249a596c9f9067e2792594c77312110cfe369837f06a20cfa58bc0e507c603d424d857b2bbd039607280ef13f5075e07781d714b12bfe215841d07ca0f8435081f90c4616b2573cae7120610acb514ae795ce241456ecae1002e006c56e4ae7920e03bc48186c307ca19642da8b0a95bb4aac0384abf8a5628aa513c36306a226f2511c35113c128661bf8351077d278e4ba836312ed24de74986ff1d3d209649b882488bf0e6422f474d8e9a319a4eec1c30ba9122e662848a93631af456e47cf88761f3a402c80518c50e260148388932f00ac1f743318e9a0cc24cac1c52a3125a613292a092c70ccc573495d85525a2249bd6d923f51a5634f869490db0e64b1440ef8dda03ba379c2ab0de520ae16e954a904b00e49e447e182a645ea352c0252aa919e622193508a8f100cb0a421784ba085a1c4c2592cc10d76201902e859f0564adb41e3adb20b3a0b1c3e52241045e48380ef83c6027c0e580ef1652151c162801700360074482875729f103be1ae84bf06ba03bc0f1816307c2005c00d838918ae045c1ec438981de078c0eb83890a8f078c0b183d887130b144844117858a0e22077c35d03c6058c0eb8a53073219e44e68373283a278c4a39251097e249408b89690a8e03ba08bc1a7022e3ce233cc35d0cf212fc49246798cf20d7233ec0d1143119e606896ea879310ac286435d83960d741e48a4e8a1b0ae412443c986ba078c0b181d714a60e640728a0907ae1744b6d435d8396078c0b181d7013e0f941ae8c572242295c9ac85c514990d760e5835d2d8a0f244c3897909f717144c143c9ad8a4214b6285d10b9229221aec1cb03ae027c52b93590ba2262a1a0c8fb11e20fa447a41cb8396058c0f1833303ae0d0452942338cf2284a0e5c1e302c6075c119835d0792072c26184b71256034450f43c98666450462b82c511e20b141f0801700364aea1c4c06d08190d760f1833306ba075c87589d28467078c199840104660d7449889510d76078c0b181d703e610ac21485f913a61a8c1b98b4286bb078c0b1834187320f5a119c1e302c6075c89882e3080224c40f980170d4617e462b820c83c7075c07289fd03c627dc49896c513e227cc2e080e503c627dc1ae8917046626fc4f484b70681078e07289f9013e075c4fe8233137e35143ab89ef0712078c6cd43a3830e3ce21c4c4bf09620d0448b4233a1d6039404f81d713fa35144fc96c51b6a56ac0fd85c71d2d078eb6283a282c7058c87580e502c6078c4fb823306bb24c44f881f3097627ac1f484c313d108ce4df89f7122e08cc1a0c0d113d508ce49889f10d4612dc36689e90b9e25da0f1c1630466077425981e321d60ace1598913126a03344e142b3856e24f4068890a8467058c0eb842907c6108c119830906020e641cb839308be28ec4f3896f0aa21a9424d89d314560d5cb8542338466058c19983d4850b0f841f18c8a846708cc0eb973114a60f240b18333002e006c00e8285283e1d141598c9117790ace21484230547064ca9342858856461c151824f0467027c0eb973114a607cc21483e1002e006c00e9071102e4e7c14292730322461c983813105720acc0ea806d2b5a08cc37c86f7206908ce7fe8ff70dea101471441d18852107428c817482c7027c10c8163068208cc3ab81d703a233ea1a0c2c503ca2ca20b1c219013e08cc3ab81d701ca0f941f08d4513fa27bc0b196dd157e18e432b866f1b6a16b4ac9416381ca08cc04f875713de058c0eb80e506ba27f210cc09f04661d5c0eb80e5043227f44f7834106bb15f440b4341813e08cc3ab80e5043227bc1a081cf11dd0d060728219013e08cc3ab89ef02c706940b181db11dd058e00e8429026e03944ac89d50da6027c3ab89ef127219f41a08117104e20ac3f0816309f627acab3838905ae075c07289fd013e35145cf850c8433027c1198757034a075c21480170036007438d813903a25cac59494f907323de40e69091132e2584098891f06e241c44ee82d70da60e24a0a9545104e14942869617177e18fc5178219135d074604f87570e3604e40d28429003a07440f281e30262238c48488df06ba41c4476435d81c20e6448182d70da60d741c483412a1e209c292850d2c2e2efc31f88fd043223a238dc71b03ba0794470471b802e006c00e894103b253e2290c3932a1908ce0eb80e513f2295c1cc8233064e0f5407289f9013e14844368b28846703944fc8233126e14844a489cf01ca27e404f8b2903c61c6a119c0e513f2273c4128233124d24de0ec8904904b03944fc81d714ae0e648f64233920a) (ReplayFast.packedGroup 6 0x27e4ad589f10b9a314a339c90300de16fe1f28b7e895b0254037877d1205031616e86ab0d15025606288ef002e006c00e94f9012a01bc662875d18ad025604a806f0ce6145c47a83e507c6027c389870d095a23ac18a85bf069623b416f944521b21a2c47189090d821aec47b8867120916fe03780950e1a1c4c2df4673812a01bc214841d11c2146c3548c6d013e1c3425688eb06c216fe67789c48a830d7c4c744ad80de0254386871307ca0f8c16e868b05fe4c7a160ca1b142e16fc50a409580de005c20e82c1012e0254062842907c6006c211801d11de53e4481861318ea440448287490eca1acc47c88eb0ce60b549f986e1288a091445a96cf11c6154447490d311ea54942a088f711be12b446148f98582240c037841d002e025404b91010eca242406288ef18ea24143a48613003a006ca7c86ab15fa2c2c39088df11ea1b3c47c951c8c732fb412642c1920618e404f8b43058201bc1f287770eca351458091211b362b826d8cc7d1a7f4fcc362869313852b86062806f08520f8c2118673288a07bc2a88c7d2a82241448488e311ea34fc47b4673802e006c00e94f9120a24244768ae111d619cc9f94d9b83f6241447d85bf11f934fe18f886696032d0c00b83e100362c0247cc385116a44ec570872c8c73031469f88ef0c7223e24fbd74d13ed34fe037869f18db331447c4b4382ee0b022cec2551f410b06062806f0b3a07c416086a90d560814b1a42c198da03142ce8b4303e234e403784290846574c47c88e112120b0457091991a7d0b061f283e305821a2a636c8f9013e03142ce81f1168601bc6a2875d1b36315c3aa8d3900de31b4ae98d2f21ca25326cdc09f00de1aa46624d45818a23ba636c0c500de5d2c636920c99df25444814cc5818a23bc0378755120631ae63689088c731d74482459d818a01bc214801d0b3a563498988ef11c218e44758361138a1aa406988f4938b007400b801b29f201bc21483e507c6108cae9868b121246645708ffa8c73007400b801b29f201bc21483e507c6108ca9186ab11ea574c34584f7121246645708db08b3b2054470450f93da14a44fe42bb938a262a08bc81512790316037910500de18e447a86a90576005c00d801d1916143ca7c80c5198a0be42ce40c5803a005c00d806f0c7223d435481171916143ca7c84ef11d606943a4876912122b840628c6a998b01bc31c88f50d520aec04f83d505ee0cccae989050ea22422645c3e107c6123208bc06f0c7223d43548c8b11c20aec20e8017012a0f941f183d905822b9c34582f7022d2b9e17f830b07a50aee0378ae705750b06214801d0dc21c3409a8e5e85770a4403781f31942331435495d3121233bc48182c10576027c00b87510c4e2412677ccef11f13476b9e8a3499f71a7cae94cef80de0f841f18cc50a1e5ca2662c63911e9324635495d2991701bc31c88f518fb1aa45854c6b80de027c9f9877b12092c2e1f083e30a2e1232472c3e507c643ec5e486bf10da1a9c86e486d87ca2efc2da463991ca01bc585886d0c72240a62bc69f120918e603786db0d7a08a41f283e312a218e434588fd0d3e33ba585c909120601bc1f283e116162f9e353888e961711bc5858be711f207cc472822907c2005c00d9435068130260f98931097a0d025f3c09f00de1d4434a8904961701bc573c77f12052b8662b8c0891cb2394570890300de0b043bf866295c3239403783e515c244843bf95ae95c323945df973915c20cbc037876907a92b8621583e508460b041538c6a95bb294c3168a4693cf0e5c074812e938b31f4296894e920f0c3c1819584833b525c4e7411786020f4a037c06f11ca240c0378ae1002e006c0368071097e130c08b819d0f1e5b14585419d80de005c00d8ae100da01c425681090222043426184bf120e045c3a4890315ce1dcc00986f319162b7421484230a960c8c36288b5116e21f44f3819d138a1d344e949e7944228ec6af95bd12c106760698be7033a276c49f83932d49067686995250e9a25bc4f3894d024a0672645c06f002e006c570806d00e212e447a4a3d9482171c51e497f92fe170c516498192ee26244c3868d063e16fc3628981116e2f04406897513c60b9a63ec5250a52221c4be4c6793725c9c52544f189e2207a631c9870b7e260262bc5250a52221c47b4c0f8856107430e82010c452b7656e890493c7278c4c44c0d948627241b189f0981314b44714bbf8856005c00d8423003a53dc992864895bb01bc56e4b7b87ca0f8c16e96ba932326441b1898c939b289c60749258d761af43c6467d924a19f44e64b77949e291c2df8a3e96d70f942dc406f920601bc48348e785fa4b02443c3e301ea126a346c3e507c21a3434786970b5a2902192c3250d891c96192831d13f11bce34d868f139d01be0778749002e006c00e86f30e4a2ddc03788e7034a161c3c784b7095653e447a88f70a52221a478c0ef0e9227bc4f5888789ea1d34443856e91cf01bc4738b770de61c940778429083a005c00d8423003a23c43c794f9168612dc255851911ea23dc2a584f50a523ec2478c6f316ee23bc1c2806f11ce237c077874915ce10ac20e87830962241447a951d116a034489d88eb283607d40fd86290c4a197a037c6f307ca44844a8806e866b0e6c284406f8e4a10ac1f080170036108c47e88f115c2))) (q (ReplayFast.packedGroup 6 0xda43738349126515c6009809f0eca123c1e183c507020dfc2dd83c9117a2234835806f22ea15c49738957162e0b6426645718a4a100c2b845bba8fa26dc12289e4891f123c009450dad8a2e7a247c83911720f24b628a4900de1724201898705863f3a1e4c09f0eca21a416bc5c52d8a292a009c2d71406004c4f48a09091e0f24505875d063e027c1a683610eca283428685bb107222e443445bb802e006c00e8a19078641ac4eb836912b61b9c1a48b2a8a1b28344f48a0b063e1d7400b801b003a06940da81af1656256c1d280e910d222fc8778a1913ae0e2e0928198869b27a450183c914161d7404f831f002e006c00e878f069a06d40d781b71656256c48c8afd288a27046d889d721fe21321a6ca0f070a280c505875d013e0c7c4a8806f07ca0f841e28839117222544ff86a90716143436095851f7e0b0c2d6834c8a1b20d489d88391172282c50085290b761b121c5c72b07150f264f484a3141e1d541c28673013e1ddc506850d06ce0d8c46c8993138243bc0fa83c912f20c6c1e244a392a2128a247ca0912a2004c16b834f091e128e3b58cfb01c9123e16b801314120d3c4f48a0314161d7418f809f0eca28341b0848f10d222d445f882321de1a44251895b17760d8ca9189c089470b5c501801313d228241a78a0b0eba027c3b28a0d06c20c7c43488b5104603a403781c909451a4603781a5035e256c07484a3a57e25e414c8297132626ac122833f13ad123e5058a0d13d20c7c501875d13fe13d444a88bd111a123c0d7895b162e1312247ca0307c615bc2928b5c86c3133c4f48a0314161d7404f8765141a0f941f1836106c60d444e089d70d6243621b0ca03141627a43ae809f0eca28343478919064a22fc87781b7063e01bc1f283e328324b841e0895b13560dfc8ba89d712ba4364356834c869f25444f48a0307ca0f845078755070a027c3848a0b0f1e0c7c1a783611232133c0db86a9078220e48ce88b92b0a0c9434885ad14090d865018a0f0852108c1b089ff0946152c50085291ff50d8618f83850eaa005c00d801d112a417c45a88bf165643bc63081af12b6511436c89d6869f280c507870914160c7c3aa895108520f8c211838b0e5627fc44a88b521a60d3c57e89c10696275ca22855112b6230c2478a00869f10a420e801700360074595851b06c20d941a789c11326275c355861317d91cae00b801b003a31f4a918b2b06c227021c5c3e5002e0f8c00d801d099e1aa48ce868b0dc2275c1a7838a8e131d5404f8777141a19cc1b3836306a2264c4e089d703ea25e414b8245135519ce3aa809f0eee283428688d921de234c43e86d120f227fc3848c65036e19ca384c31d0ce712ec48c450da69e0cc4292852912b6221c50043c9836e532448c401385ae01bc00980ed07920e643b4909114122544ae986a90d3e133a1e4c01305ae280c5078a090efe027c3a8869514150efe04d80b481db03b40374387855a1432076c2ad01d9004e50680ef00261dcc50440ed879201ba009ca0d01de0b5c0098979070e03b45034387870e283407783bf141e280c5008529141a1b44077874914161e2c191972710d226ac45a838f2d190e1e5068a0f0da203bc3a48a03070e281c1df8a0b0f160c8cb938869135622d41c7913b0e5a0cc4292888712b50efe3c2886c870f283407780eda5ba1e145044013941a283c36880ef0e920b5c5018229065e28244a88785070e282c34783bf002622d489d8b29066226ac384895a80274fcc19289c1123203b400943bf941603bc3a48a010a520efc46a88b927e62ec40fd89c0877f1b44077874900de2ca41df94031356256c314895c895b0aa492d42d785ae282224ecca105220f6a1dfc3910a6a544a1c5cb0b16550b5e24e897905ae282c191838b0e921e243be877113d2283450783850d1e1b1445f90ef26f2281446f83be8717127416b8a0b01de2834339834d941625e42e68a0485af25e4037895107ca0f8c35d87830982129c07789191402283419080e30d721a7cae9868b141e1b3c37089d705ae0e2c25689e9069a0ac415e89ab1326084c3f89076869b03bc50686bb12a20f941f1869f0d161b844eb86650c26264c14c834d1f7d12b6256806e893b1274505878324be03bc506449d84520e1c361810501de28343398bb0820b08a41c3806f0e921e243be877113d22834507831f0d1e1b441c286c5116a22fc89d90ef269e1cac5948629135625744ad8535140212a424e891913fe04140688367138207d44c948df8ce62834077878913d20a5c4d597271ed90efe1df836706c6264c10089c0911f17cc865467380de25443be86a7013e574c507875313d212b616281e507b10d062fc8a1a812b25241b089ce80df240c25680950ce60d0447a890312a201bc35495d31a8a12b4614809e8ce712cc60445f994160fa4520434188de12b40f98673012a17e426088df068117e63398095111e129c47088df08de351425681f3013e23ec2fc83e90ea6282a470c4ad012a01bc1f186db2231237e6a284ad013e309c481806f0d4e31aa447c67308de240c25680951812132a389c91907d22482339c095097a12fc03787130ce61a9c47d46739a8a240c256809f00de0f941f086730ea6223c52046739206254403795d30ce62912389c3e507c2005c00d840d00da448490c88fc8d67) (q (ReplayFast.packedGroup 6 0x1a74405c01704191e8e04a85710d3e0dcc00b91930f461b34305820c8f47027c04a85710d3e0dccae987091022130425982b7128d1c2635d869f07ca0f8c34586e115160f622b8c0950ae2025435d8013083a0f9436396832b82322c38495d5040a1fc42ca8403267a40a2384d27d06e6025435d8013083a0f941f0870924865a0c36395c10b5a322c3f887a30b3228523d1c3e901a62722384c0950ae3075c072839906660f5a1b9cd2f012b0f941f0857106e61b640748be701291c1679d8ff681d301bc15e82c30cb60cfa04ac0e90ae20dcc40582330f4601bc00b801b016a02dc03980950e0a0e4c60e47058f46005c00d807306e603a4037878f096a1c140458709139e286c06989488e131e8cb2985d100251c163d19578812b01bc074857106e6202c11980b70f46005c00d8073016a10ac12680e90ae20dcc11986d90e92004c0378429003a022c09a880d0f1e15ec25a84a903361c2438285d1012920361f1801d0f12279c0da8c6f16b908ce03785870f1e077c0ec8232901715c43d18013002e006cadd930500e51e8e00986d90ae20dcc3d195d700de56ec032841d03f20f94890895101d210ac214801707c620049b784cf0b0e52ac375880b0136081449d480b868e05c2400c06f083a0f941f083e30d5a1234ae08581047e1e3c0ec845f07a51e8e2b883e503f2448400992432162100c7fb82551f9d1da6215923c8e570c2c18095848e270c0422f433f978255e204ac095067d1c26384897a8e0b27e44f589ed13fa1c144ac4709930e25f44c5894f0e0b2ebc43346f392f627ac14b89ac8db3004c369c2d7149d0dce074806f013e1b4c6b2869103ca0dcc15f83d886e703a404f86d31aca1a4403781e50ae2075c35383e507c216b430c957906e6142224ec2f706021272369c57101d2075c358c6a70b7d1a4e4a689490ea624e2348cd1d14a519ce2a8849a8bf327dc3c9809e8b7707641e94571802614361f296b717622e7cb4291210b96261a1e4c3c914762afc4b743c987922584294895e879314b429a8a2087871c4c48d439fad9a35f21c5c80100250dfe716840520590d0652189f1148224844a1831f06d206c45b740c587ca0f8c06240e981d2004c16b80e9149d0b5e1f285d10b8a0b5c4c2433f87c20f8c2c08ff908ee4ac450d42e385c60db44c842d7a242291a119c4cf036b10a419f40e980262544074877301de06d4b62848f1496171452a41b581d21dcc0778013036a29542e58a42836b01bc0748f790856449412440e992a2004c074877101ca3244247850d068106be14a911f20c103a633982d701d20d8c1a881af139e15c44f241af80260b5c33980e906c60d441b383c312a21a4404f876507ca06bc513898d048a269414b89e322421a4a0d7c0130a1a05be35e8b7b0dce08044c740e985ae004c4a886730d2208cc074816f036a06bc4e3433f8d5a2d520d7c1af27e506d6339801305ae08cc074816f063e254434883c9117a223419f8935036a13e42018572867f004c4a886730d220b5c074816f063e0f240d7c8b7101a40720b7c429083a2544348809f0eca147c3b440e985ae08cc379801312a219cc34883e507c60cfc2fc8a37139e0c540b789e521b20e7c35681af01d21ac441c41af8ce6005c1c089b7048a083a074c3c110d206940d7892712d603a41c5416f862a01bc1bf86d30b76290436c951f1e6e13bc4d0901d0116202c4068823106e44fc0b783c08db3232c358c80f203916ee1f083e30d5a40743d188cd0b76547a2fcc2d704661bcc00989510ce61a4418f86c5067e0b5c11986f30026254433986910d7a0f941f083e3116e21f438486ad0d161b3c38285bb89de123219fc01312a219cc34882d7067e5b142dd809f0eca17e2349c5c5139517e620e84290a323fe22ddc4f50b7628da19fc01314365b142e28a1684670b5c00989510ce61a4436c88350d6208cc2fc8a1b063e1a3c36288b5117e208c877833f0e561b9c44a45f9802617e4349831f0d8a22d445b88bf104621f4877833f20f21cac367889586921f9c0d78bba8e5727641f489de8d631af41f283e30d624364345858b0d9e13bc395831f22e51cae2c584ef14821a5c382872b118921a63928ff0906b1b6400989510ce61a4404f87650852107428f88350bf2162c50d483580261b6428647f1927a0fa44a14769946e252427c8ff88db3004c4a886730d221af45bd86e70d5e0b5c36c915713ca0dfc51b89270e4a06dc1e088350e57208c59646d98d7a2dec367801312a21a4418f868f0d8a22dc43e87030be62f0216bc01312a219cc348809f0eca0b5c52a46738ce6004a1e1c013078619ce4fc96c50b8a27ca1e1c0130ce60f0c0db86d9124e5b14524801300de56ec03285c9130d1b6600989510d22027c39586d88e5b01cc113937e8e57004c1f283e10e12432c32d84031f9d1c26009850d8ba2143236cc01312a21a441e181af013e1d94b6284c5162e17144b24691ad02574c64886a7221e0fa4509875d14350f0e00983c30ce728dcb6285bb8b8a28ba247c6a72ba50f0e4a883c32d021d74ae986a90d4e0d021e1c09f0eca123c18d831f062a261c52a89cf0ae227941a883c3106e21f40fa81fb13423cdc52045718d7a0f941f186e721b22dec3588340891f027c3b2848f078641ac1e2838106fe15c44dc8953134e) (ReplayFast.packedGroup 6 0x48344a89117078612ac17e82f90dc2152c09a81a287d308540ff8339013e01bc21484230d3e48340e6855100de08540ff809f0d3e1a4490682c50d520f8c264849b05fa0c241ea433983a6005c2a083390d4e1aac1064339885200740e9821506720fa45f681350b7e15043bb8815129224bc2e6894287d31ddc4a8806f07c21c44ac2840d0d82019c64584c8867308540ff855500de10a400e958d026a04c437081cd078617e210ac21503a612f41f4833903ea1df41008bc88673085498f809f042a074c25e83e903fe01bc193833887d3074c0ff82150a0a14441f4801d002e441420e809b0d5610a46b2809f05d20bfc06286e10e1a15c609a8555902a251a1f4c4bf096244143be84bd013e1a4c1f485550ea61c622aac0cd125515069bd806e8a23085428281d3097e12c48828917127203344f545058a0a1de43be82150d561454215863905ba10ac20e862103f62392282c2150a2a01bc0ed81d303fe10a400b8423013e162438f84bd094a15544ca8d650c164dec105449d8b9a291216ac9f90532261a15bc5151ae908561f081d3081a074c0378069056e14540ed84bf03fe12f425884a5056a08543c09137015605da10ac215137e274c28289ce842b0b5424e88b5042a03444958927122e14163a9809f0efa239210aca1f123627ac4bd8a1107d21ad41c2872501c6027c3d2877d042a21b450b449d8a0a03444958927093a245a282ca1b07d24fca24ec75327e50ade0e984bf056e12c4b1a448f87c2103215bc1d309620ada1f4ca1f14361d4c4f543c58d4e0f941f080170b5a18649944339867235921e1c6bb0d3e475a1cfcb0d13aa15044de438b858a44d21aec9bf12ea0a5c4d240f587c613240f580f52b3a126a0ffc06f085607fc3b2912504920ce630990f683ff074c037937b03fe0ad42478bc8856b005c00d801d06062544142d32521f507fe34f87630ddd074e00980950d3e074cb4195d283a7004cadd81d3056a0254037842b002e006c21180a903fe01cc92f8163066e192404a869f0d76004c37691172baa0d74ac2802b2e0e490c12c8d1a83ff043415a41d3856a004c650839f021a0a444a88303060210ac00b801b084601cc0b186491a65062e04a833901ca0e2c00b801b056a01bc14281d300e6058c0ed80af0d76004c2158429083a0f941f184232d061b1c34581ff031657a40fd81f50e6618943c886eb0cbe0e6c329437d87060e044a94317922e26fc4d489f313de256416a83172c91062e0ff82b500de0ce4072838b0152004caea80950d761b1c1f283e32d061a2c00b801b050a074c039833702c608a40ed81c3027201243a481a5085610a421195e90a0a0df4399849b0dd60f241cd8ffb170e0b8c1ae8251031626a44f9862d13f9062e17a818b12da0d8c4aa42f592520d8c489418b863a038408187d10f421f8c41d818b296e0f120ffc0950d760ce407280130d8e0f941f196830d161b3c1c5801700360ad4037828503a601cc0e180490e92007407c84a1093a07fc1e182f50d390f0e00987e717fa438c1e141ff85c607e40ff8bfd181a0d8c1f489c2893b004c04a82b500de0a140e181d30036007407c84a1067203941c5801700e602a4aea80490e9210ac20e81fb03ea1f9c5fe83c30c4a438c92182590ffd0dce21484230e62152a142c2b50716043419c80e507160ad404a86bb00260f9400b83e30036108c3fa828500e60cdcb4186c70b0e131c34581eb0a0a221a19cc2b5012a004c1f083390f0a51c403781d9012a0794b9d8429003a0734098841d0a3e004cb9a80a915fe20543f84339856a01bc0ec81e5012a03bc875894b012a2744b9d8862856b025403782b501de0ce40eb80e512c60b145284339812a1a7c19c82b5002e006c366807307150ce615a8095002612ec1b98339093a18643098510893b01bc0eb80e50572258a19cc373012a10ac20e83390d3e1a843124373856a02541b9849d01ca1a7c19c449d812a12ec07786bb00260f941f1849d0d161a7434f81fe86e719bc19cc09506720ad488b42a580de10ac37080b5054a093a15ac013012a5a0c1b986bb00de10a420e83e5002e0f8c00d95bb0d8e1b2c34586cf056a56142b882f500e612ec9b790630e5b005c99442f5812a17cc00995bb00921d24037841d02c607e40fd806515fe2c843b5967906ba0b8c17a8a59149627ec494862d21c626e44ae896c85eb01bc17a869b13a6272c489862d21c626944ae89548d371a6c80e8d170e050bd64df89170d360c5c17a870285c71cb44fd82e3137d1cb639689d106be268a396c367132115c600980952d061aec15a958507ca0f8c363868b06e601bc2158429083a189430e808b0ed61bac0b6c34702d90ad604a86bb00265a0c1f283e30d8e1a2cadd837300de0f8400b801b248616b42b887a30ed61cbc399972d0b6a022c05a82b5054a1cb23d1c3e5012a1b1c1f085ad0d960dcc03780170f461ff405a808b05d2083a3fec06f002e0af4161820a8f4715c41f2809500261b1c1f085ad248656ec1b9806f002e006c5df886d2e5a0d740458add016a0ae415a82a50f2201cc25a87fc8ae3004c1f280950d8e1aecb4183e30d160dcc370870d02ee01bc2158b4886e7025435d801307ca0f841f185710d3e0dcc3bb96830d1656143868c8b0b5a14421b9c5710f46025434f83730d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103425884b7093e01243c78795056a1af4b6290d90c1e475c10386cf091a13bc07781b502de275448a89e506ce463a0dac0ed013e03943a4835b0e0e232c45c87d5036a0a1451b89f9036e249a142c0ed013e03943a4868f064a1b1418f8916836b28a43928927107a245a077c0ed05d1027e1f283e1002e027c14280ef036a1e1404a85410572432c30794fb040d0ae60da828501de1e1404a8541013e005ca7d820c8433173449741b586760efc0e9809f04320cec03781b503b203b414280ef077e1e2c1cc83e905725a841e982fb21d243ea1f4c42b083a0f941f08623219506d604f821901da06d419d81d3077f12dc04f4285813e03b41428a55096e0cee076818a850b03b404f86c3012a15044c4828506760e1e2e68a4286770f841f192b0850b027c07694fb0d860254142854113120f941f084870b9a290c2d6860f2af10a160768a508433027c25984b1012907fe86c824e83af1324ace8886813f075c03781ff2ac201bc2158387013e075c1cc80170036007488183d305f60cbc14241cb84361932069c0d3143a252c27b8a3881a733547a9893c813f01bc0ec8429003a073409880ed083a079428c81d701a6025419c88152e66027c3b9894681a701bc0ec876f1a5e072c06941ff83ae03b41629103083a10ac07681d7085201bc16281ff04323de430e81d9003a073409881df03ca146404a820106722054b1a433980de0f8419c40d3943a252c06989d0843301bc0ec81df083a0794162842b0c4618943b99679013e08642499732858b01bc215841d058a0ae431141ff83ae258c04a854103ae258c07681ff0ee65b1407782e9931229542e38a4a83ff075c4b1839907ca43ec2dc82fb07a5075e076806f03ae07fc3c38789012a4dec43690fa83ff03b40c5806f07c207fc10ac067081907fe0768429083a14641f081ff022e10320ffc0ed0852107428c81ff042a0c9c03781d70f160b1421483e308460f4c18483970aa25ad210ac0ed0852107428c8541108a085215dc2fd22fd085610281772c6907fe07681d7091e045c36380ed03ae1e1469781ff06661c4c1e941ff81da01bc215841d002e0ae4311869d041d045e1d3806f0852007405481d9039a04c440a81170e364774485894d233e252a0e9c3e516ee44845e441a3925a15540d6890a826b0f941f08746825f01a415f824281db005c0ff821501da04bc04f920d1022497c4989676825f03b410a81a32cb604bc2f98d8f2b0904be10a81ff01da068c2fc82bb03a601bc24780690d3e04bc200842b0852005c21187670416022c255854b05d2004405a824f038609c41e4813485d301bc03480170416022c21582e92cca02d2174c4290846152c03781c307923ab215dc2df0dc20f0a0d1c1d30346123a152c1652d59068e10a812f03fe01bc21584290846068c2a881c3288a2f3412641a383a6085435887770a8207fc00b83e3003600740d182a509360c3499282e905760c0651e85cd0b862922174ca2d2e9228da152c1d300de019c097821518fa13220d1c1d30a221ddc0e9806f00ce1ac40978215002e0f8c00d801d18fa132424d830d264a07fc037842b0846068c13886530cbe0af412441a383a615040978401002e082c09ac06f04a2022c09a8eb71176413a09ac1350056596478a41359d8e5bc472c40ed825e01bc09a80ed0efe0e2a09ac12f00de07640e98069057e02da076c12f00de076410a81ff03a6005c07683d90ef602d405b808b026a0f4c1938206825f08540ff806f08560ba415285f9070e04ba09ac06f00d217e41f283072e7216dc87d412f842a07fc17482a50bf210acaf382e9128e08540ff82e9054a17e40d183d305fa01bc57381d3016e01a4180812f0dc2475c3538bc8825f10a41f18423003a04d4097855109360f247fd830582a2051479c4301842a07fc17482a50bf2068c18083e8854b0cec17481a3042a074c0378429003a1dec15282df060a0c04650958d1a721eb46928291016e019c684812f0aaa251c0bd81b312190a9620e91d9077e0f0c0d182a4877f1da41e1433b85d2068c10a81ff03a601bc214841d002e027c348881119f212dc04d851b040a251a174c50503fe01bc211895105d21a7c3bb83c3222e197433282fb056217aa174c1a3042a07fc037841d002e0ba404f920d19f20b141df42e9834608540ff81d300de10a400e82e9091e019c19d80c50dc21c3409a842907c6108c2c5931f09920bf489e86728677074c03780670a821dfc19d8017078a08322aac941123e06c44f742e983a619b42df82ff05d21504405450583a61414288c5410c26005c305820a8a0b068c10a81ff0a0a144404f91930e122042288c6bb034610a438a877b2b0a3284ac68d390f5a1c146d98ff68a0b068c10a81ff0bf21a4404f87150e560fa4ac28ae72e6e1d844a343e985ee328414883d283470f840e9806f03460ce6054840c834708540e981a3191a12dc03781a3067202bc0e983e903a607fc10a806f00d2323435480170a0a0bfc1e2931f04191416215841d07ca108c90991d70e1a027c332869087d301bc03482b48673123c0e941a3842a07fc0e9806f0672027c0d181df098648320d1c1d307c2103410a81d303fe0ce41f481a303d610a400e8131013e01bc03480af0d2a1a442df96c31031068e04f806f0852108c00e81cd1022) (ReplayFast.packedGroup 6 0x4c1f0900c81bf0f84a38806f00ca038204aca0900260f846b5809507ca005c00d82d701ca038ca388f91149e0434351807323ae448406f8a472196170451f40e580260f846b5809507ca005c00d84b3096a1434a3880730d5a432c06f91d681c7004c1f082d71ad602540f99005149e1a8c25091d706e640242b08a3481bf004c0f9842b083a1c2c31181f90c39027e00981f30e5e2efa04ad0b5002701bc0768013012a01a40c54095891e0cea009c0ef012a037c009809f097a2f2204fc0ed013e039404a892501de0f943ca87910d8e03842dc85b506061cbc8eb40e1947e1b2452340df81da10040c5409581da025406f84b70315037e070809f012a128c35d895101de03b407287490d8e475c36780e302de037c50f8a1512f628744f5893d0d2e0c6c0da40df813e037c071816f034603b4072809512a21aec0c586c723ae1b3c25184ab0e92118434c817313da28ac49f831d036b0da483441a3836606dc49c417382de038c4a880950d7603b404f80e503160f8436391d70d9e103402484ab01be1e0c251874902e627f428788f082e70c746c587d10fa61d3443e894d06d241e20b7c0ed013e039404a878301c658e406f40e381da10ac214809f012a128c4a886bb01ca062c36391d70dd61e0c21184ab0a961d240b980e303ae28ec51c8a211abe2582071c0ed013e03941f2809509461e0c06f84290316108c255854b0856254435d86c723ae1bac0b981a3036a16d432c85b9042216f41e4816f01c21d2450f897b13d6284437989ad0d6a0c6c0718d5307b9075e076809f01ca0f9404a84a30f06037c214841d0a32062c21184ab0a9610ac4a886bb0d8e475c3758173034606d42da86590c5216f41e4816f0d9e03843a481d70e5227f452c898b137613d414b8fe283af235c44684770add06d64b28a4b149a285c8cf8a2e834703b40c580950956027c0728783094610a420e85190846152c21589510d761b1c8eb86eb02e60f2400e801b01be03ec07c816f0d96038407785af036a0ce40d18625048a089c189834502e9068e03783e101da062c206816f003a006c04a84ab01be03ec04f80e50f0610a425184230a9610ac4a886bb0d8e475c375817301f20f240da80af0b5e1b2c0d1865e836b03b404f80e5012a1e0c21484a30846062c255854b1f3d068e4b3865282e72774037416f81da10ac214809f012a128c4a886bb01ca062c36391d70dd61e0c21184ab0a96037c0d285d50c0d03862a0833a81bf03b404f80e5012a1e0c25180ef0e92062c26184ab096e24a448f892b1242247448d869909ea1d3436888c50b321c0204ac0ef00de0f8404a8541081a019c0d1809f01de1acc04a854102de027c07680e50f1e5b1407780df036e25fc51740df81be025407780e1093e0b02070c09f0e4a02541f0840d009201bc033817301da03943c780e1050a06d445e8a210f42362a070c0ef01c106d6076809f01ca1d241428b6f117a0d441b487a11b161b7c4ed893f12be1b9c1a4417381de03b40b940df812a01bc1f0840d00ce027c07680e50f1e11bc0eb84c9009203bc3a481b50e4a181c06f88bd2a3a0386180898681bf22343d080ed013e03943a483e30206037c070847709362584292856e836b025403783e1081a019c07781a282df025403783e1081a019c2a080ef02de068e49389210b9a243a0b9c989070e29520b7c09509621504077816f142a286c2e6897a82df027c03780950a8203b4072858101de005c0b781731aea082a0b9c0cd129105be04a83e100de103403380cd01da027c07280490a8203bc3a4816f04320d020b7c06f012a1504076809f01ca161c0778017179a082a07ac02714e103be076809f01ca01bc1f083e301de0cec0b7817312a203a407a840d0af6019c05d878f0e6a1cc4a55865e82e705bc19d80ed013e0394077806f0f2a12fc9bd8173040219f20b9c42b083a188c19f40f582de0cec076809f01ca01bc2a080f502e6022c19f8655297e06d419d806f01da027c072854101ea05cc045833f0caa169c19c816f080201bc04580ed013e039421583e507c60ae4076809f01ca03a42ca85570f763fdc7fd8fbf1822453c42b80012106068c781935b1f1d068e22d8efc82e70cec200859501ea04e459280ed013e03940b780ef085210749b7842b056a169c30781a305d2161c3b886eb068e05ca0dad089013e03b4a3e81b50b8e25dc1b3898885d303b404f80e508560f941f182b9adce1e3a15ac0f5067601bc1f0840d00ce0124076809f01ca03a40b780ef0e920f8c32f8bc1016a06940ed81c30f1e13248ba96c509360c5c1be80df161e0ad469f819d833a286a15ac0ed013e03943a488bd117e1e84877810305ea0f020d1c95107c633a4a5540f5867601bc1f0840d00ce03b404f80e501d205bc20080ef01ea161c15a80b481eb0074076809f01ca10a420e936f0b2a1e3c06980f503ae04c415a8e5f164a068a15ac41d002e46220d1c429003a04c472f81a31cf50746697820682df03b404f816f01ca1b1c19d876700de4dec41486cb0e5906d604f80ed14960d9c4f9416f80de0cec25e80ed013e0394363876701de10a420e936f08560f941f1801d0f22188c86c826f02de07440bb81c3026d05be00e84290ae103be1f083e5219617cc35680ed013e03943a4806f002e0f8c0c584b926f6)) (q (ReplayFast.packedGroup 6 0x5c00e801b264a0c1c17d801303e60f942da86590c525b14b9385410e921e24077898714aa249c51b8a57136e0c84368942311aa1f5436f896b039a5c64b48961881df02542a080ef148617344c440ef812a01bc1f0840d00ce004c0f985410e921a3c07786c5064a0c8c48740ef81d2004c0f9878901165c9c00b801d0036025499280d300de0f8420683e50b6a1964033804905f60c3431496c501de1274b4b40ef917a1e8445a913b002607cc3a483e30da2506ca01942305d60bb41c88525135e24440818953093614a40d997191689038e074808b2e4e0254069854102fe038c62a89710b9a2662076c0131059022e00983e101d201bc06980ed13360af47e180d3149203bc52580e900260f840f98429083a022c3c48a2f02de251428f84f9200d05be00981f30ee629343c48a2f14961a3c03780ed13360af404a854113060c8c3a483e507c2005c0ec86c5116a44ec19889652e3204bc86595ec8117034c077806f01d203b44cd82bd012a15044c189f3052e26cc045863f0cbd022e06989f31496292404a801303e629343c78385097e248c04581b106d2505a045c095097e248c037899b057a004c1f089450116076c334896503563e42077c0e901a602542a089830d620c02076c0950a82005c12880e3041503a607480ed067e2f22076c541012903a61f08095081a03a404a806f00ce01a41f283e11792432c33e40e98402074a069c0e900260f84069900a81d303b407485af012a03bc2a0860f211103be076816f01dd05ce215841d0d521ab430e40d382e603b404a86b1002607cc2f980e307c20f948658bc100de103403380d30a821d244c085c70339034e00981f30852107404a83e100de4dbc20680670f121dcc08b96bf01a505ce07680e9133e05be0fc8890825f01bc214841d0a325afa088c989052e27ea082c98b052e27f2074c0e901db16bc04a83010a82318a074c251002607cc215841d020a08a40768111025e188c074882d05aa0a4c3c489b72bb210ac20e82510c46004c0f9809501d220b4abc832707a6512419c825328d504be08282290d622242088c5c70209042600981f307c235646ad9584820b094404a801303e61d2403783e101da03bc4a885410d6203a42068989130e42d4033868f121e0c9445b887d0be6094400981f30e9201bc1f1957929561b3c381836706e225dc49795eb064e16ea077c42b083a224431181fb002607cc483809500de42d4a24958505be0bdc097839e81db0944071c09500de4dec19f4095812a004c0f980ed0212038c3c2878301dd038e04a83e501c644841148b9f0d62038c04a80ed1416004c0f9810501da282c0718229012a0f948908b9f07c207e40fd89c10632264c506836d0d1e042450786d100de0b0c00981f30e9208cc36288b710fa4bd4381888f099d0426076809507ca038c890806f058608a400981f30e921dcc3b587710eca27a45cf8a0b06c2283418f81f900ca4324347899303f6086c1b389c113560b9c14a8c3481db02541f280e3224208a400981f307c204243b9876b0eca03b45cf40d381a6401a084c111002607cc04a81090eee1e140718d2f00260f841f2912104523fb460685c11496272c1b18c52826b09943124111802607cc04a81090eee0f843c280e301db07e40fd80ec82130f840098d6f012a0f940719121045225440f98b9f0212561409a410987c2038c04a822907ca44845cf81f9002635bc037947100ca0b0c4a881f303f62004267878901db0b8c7f640e3812a0f8400b801b01da0424a38850d00e6043408883c502de5b14071416f821205bc2e892dd149105be27d898681c70f840098f9103e60254084850d0e9210a420e83e52e4e52fc3148655067e2f04865936f01c6401a084c095002607cc3a4897914164b742e68a07140a5c9cb6294bf1356283c3148655071e04d45e08a0d1382506cac488d481db025400981f30f0a128c3c180ed01df0d3c1a640ed802607cc04a87830f0a128c3bb86bb12a210ac214841d07c2005c00d842328e201cc363810d021212ec25791d726de152c37590072012034c1e48125073a0662071c15301c6261c4ba898b131225cc9f986d1116a44eca1140e380de1744b5f894881c3055412c808481bf261c4db829713f1027e2ec92150bf9025650486d301da0254504801303e601bc215842907c2005c00d801d0d761b1c36584c1094e1db43bc91d728e221b45df86eb00e60384071821b12ba0e6c3eb4095812a004c0f980e501da037c36c86c723ae027c399845f0f21027e1f2809501ca03b400981f30db21b1c8eb809f0b6a038421583e301de07fc07140ef812a039420e80ed01be004c0f986d90d960f84504947108524dbc03780ef0f22309403782ad022e0f4a077c09501ca03b400981f30db21b1c8eb809f07c22824a38806f002e006c077937f00e60aa493540ef883a03b404a80e5002607cc36c86c723ae1cc41f283e321b21dbc06f809f0b6a0f84504947108524dbc03780170036007410d80731b3e043416c81371a5e004c1f089cd02e2034c7f740ed80260f846b540e58d821d0206fca0901be475c1e186a70a19037e1f1801303e60f94ac2842314120254037842907c2005c00d866f0db651c42d68bbf10da037c263807301c2038c10d895d0552154424d8309051d038e56e89b481c3) (q (ReplayFast.packedGroup 6 0x8967dc8fb483ff11dca1441b7802650c20d1c1a3087206dc9d18284834706dc15992811f020acc14281ff03460ab411242b98cb2224a15ad5fb28010ace1568f911f4229d477041ff83fe0ab6142802f25ee06de0db80ab050b04446fd41b7836e3e02119c277282106de0db80b7248206dc21c95cf002602dc01781b71f2208cc1428fa1087217b4a048f9f1dc23ce40c393d8850b004c21c85ed28123e7c770844504ce4d049d594e302723e9479c827999a6157c67842339f163e447d182331dc234c47d0859d242a592a119c1b71f223e8c13385e7005a134498b421f887e0a3a0f9c477005a100ca1441d388ee0f7c8558843103e140c93685d7275d06de7c081b7043e07cc0e9822580263e747708445086a1eb47d08d371f16167437f8225080241b468f85950d5a2e243018fa522c2217ca5384591f3e155c274960f26cd089600986ff088a10d422b88592156451c9a5860317ae3e7c2ca84170ab25c6c64f41d39dc23e44201844503a6115a10fc1b7043e4b34112412f84de16a40974225802610ec9aa8f911f3e100c112422788ee13fa112cf9d03a6501210fd2cd1f463e44201940103a7216442195a0836f02dc0e98f81034706dc79c8f9d09ae3e2c0d18fa08433334c42b41d39f02074c7ce8f911f163e8477082550dfe111410842158dfe08462cc9625182107fe7c081f39a623e8c7c58f9d1f423b840ebd60b04aa48520d1c14d04aa068a0e9c0b7036f00bc0b89340836b1ba412641b382be11520d8d2411f39068e37f840b10f106762f3947683330514947418b9dce157c776417f886a4f1c64f41738e6a13f20b7c4dd27dd058e0ad9260825f327c237843b22be189409c958a822f058490d4111822e51fc0978e7702223e4420280272b3e3e8ca0094291dc2216453887b1019a4982097c1111f2210140138ee1279e1114114960705b5044608881179f020094a038ee08227175cb7e411180720f9c69b8d351a621eb408882691dc21024012947f1f46044c7d08ba7280217649e7924d04e209ec13c8859045208c407e8821228e081cb01916d117e2194357819f0b2a117424085fb0bfa3e2c69786fd0dee0d9c37f847d0d8a30e2089d47f1f46044421a9237027234dc3d6848b0b524ba47ce846f104a4c8c682865b0f9e21647d286ed2156462a088ce77004651fc7d181111f421024b2682591f15044677084451a6e4ba49088825090a100432d8f9d0f5215947d241098f6221646824105843e43a2077c01324a903b69ba8cc281d31ab48f540e389ae232206fc46f29450376201962c81b31d3c3a98af881a7037400280d881974f0c33c40c58026089400f4095895a495a045c6a10912528a043c6cb245d01be08992de803b00a40a18086803700ec9ab401786c61a6a009c0171a5e004a00bc01b012a1504abc80950026150400b88290419006e0098095096e130c33e4013812a031400e801b002607cc065878d00de1074215808b0c3a12c435f94bf0e5e12fc5bd867c819701bc045801303e60f9432a85b4818b01bc00e801b002607cc3ca96c50f1d01be00e801b01a6025400981f30e9201bc1f08a49149627cc347831f018a28bc20686c50092019c45e89230f4206dc36f8d8b12ca2c5c51240c581a6292400d89f3063e0074525868f011617cc04a801303e61d2403784bf124603143b884b10b0229343628a170da222dc066887d128a1c0c1b38d75133503160698a49003627cc18f801d14961a3c04585f3002607cc3a4842b083a1874492878d0d8a22dc43e80c516f61b3c3738a230e0503160698095097e248c4e580d10962285a00ec01b0116034c084801d13e6031416e82df13960d2c4f040c581a600740628a2f0116004c0f9871108520f8421195852ba61b048cc8a4d144a14a46bc40c581a6007400981f30efa291a00ec08b002607cc4838b6a8037022c00981f300361dfc483801d02c643a45e4401d802607cc00d877f01a6291a00dc08b002607cc215841d018a1dcc311861d003607e487d401b818a1074215808b002607cc3b98c0f0c461dd435e809500de0f9400b801b003a16d4992872f061a0c0c17d91d702e6032c53782b2819701bc0ec812e818b025403783e1042a022c00981f307ca03142da865510d90316062808b0be6034c00981f30e9201bc5248a4b149a248c4e5868f0da20c9406588b7128a21f40ec87030e020db427796bf1335031604582c501a6004c0f9874900de0f941938c0f0caa1e242da8a49149629344918a2f0d1e0c9445a913b066225941cb81cd07a5022e04a801303e601bc214841d07ca0f84074808b081a5b1403380e3018a1ac410090cb26de037c3c48117025e0aca06fc3e101d2025404580c507ca432c07182010d6201bc2a08013081a07cc2da865901da019c31496c52e4e1d2406f835d0de64fcc45a80d1227624a40828910818b02542a0880b01d2022c35f80ef2e4e10ac8f080c481df034c07480950a82004c04581f307ca16d432c80ed01de05bc0888c6682df037c07480950a82004c04581f307ca16d432c80ed0c525b14b9387490d1a05bc46a88b90d8a0c7c359416f802607cc3a48105137626a41c2941a820b004c0f98749020a1b44a1140df81d202542a08013011607cc1f285b50cb203b4b9380de81df025403783e101d2022c20680670092) (ReplayFast.packedGroup 6 0x2a3a2a4d5212a361524a7b472b95562ac41a883631551083e132820e8c6f18dc7fb41cb91ce072c121414d829a40020e5d07303950536395814d1d891cae0b081491ef51ca675e904d267a406231bd67d0c6e3ad2392c0b105a11c6e27681308e3310242018e128e271cd42bf87928e23076c62c470d990a32043a98c3e829b05347374709965e2de45c0470782b6057c76244d18e0e2c9481384d120411c1e7658ea71d8a373401394ae8e0b2db459c836716b51c0e13585a703f6067c16842259b520892380d36b1da5089e0a98226898b009ca034469804a501a232c46908ca131237ec0ff007a4e62379c0ff1f611bbe20494d48dd7057c11346e9807a4f5a373c4031c111b7e13395828dbb42ec8af8165016d1b668a782db0ab215942228f308da70e94a0646c9952e2a641a58a9a8d8f3d647838fc520260524948938a8d8b060c0aa86388d8700f420280232666350498546c182f246c235fc44106011aee3f587e90fb6420ca2a46b388061f82358c8610fde215c0c1856119a606f47a683b11e811aae00593568d533014a7f46a78ad6158481f46a39b0e2e446914227a4da21dc11346a18056111420186972aee0b6a347c15d0d1d1a760bc947a8d37094c18046998806453234bc02b1a2909e622282788d2743a432546919a263f4a347c55b09a650ba346c4d302be46422c8c44d05121644885467da45e030400f46739dde3b3477a866981b63efa32ed083014d196621d8267077e059404c43bf88760efa31cc5632b690b7e01a826f29c610ec2f091d3033a561c32086810cde19fc16f4637829a39a2316c437077d0e8e0c183a28c5300a4b2e460784a63fda300c4370c3a32f428c43c3a8e20f0a0cac195115917e623a847b1105179621985e10b524ba428482650c4218943708655259517560b2819c8b8f2f9414c8c4d2dbe313a2dfc6e50d7a52ac2d384e508ca11a43a1858905f2445caf284c48b7b011403745bb902e1422173c0330b5225a4132850906860b9a2dbcff70612586c7c145b5860e43a488545af84b2095c7df45a58bca44422cec3cd2651162ea3f8e2481bf03843d888590f6a427c12c856727a2100406f433f84ae02143da909f0f6e458419f84a28ae31bdc8fc456984ae33422aac1611f7d152e22782c08a8709ac11e803124f2078a2a0c15d1e5114de312825119a114a60a1858327e90ede138825111b508b611683b70541148e35a86b90a6d0b9e173820e8a23484425892e88a1f09ac32b85e103c602bc11e866d0cee17d49ed871d0f95143655c81db1855141621982eb12d10cfe19f961c89ff0414739964e89f7135cb1544f9851e49ac17d8cba88a31b8428443858bca0e12062c0c5264909fe2198450838f09fc0e3818889bf161c29144d1a96a5012261d2ff1e5513060c3912a897b02bc08696f281bf055c37f926901be180225ac363155912cea269580895b1c2c3c644a38dfe33048c0449d89be1462249c0290915123e2b58aa481bf165406f448b84ae4efa23ec16924f9118692e850902520d0c00f8045051d0cb601a927d218a09bc8ea8509051604a4095801f05da016402b864100de2114196932888bf1f84088445d881e4e44938445b885e342a22ac4d30ab22264a53442f82ca4af2215c165015a43320d9c477036510a62c181f0884708bca48441d9a5243121f4c16b24f90f9618c8cc687c711341f0c2dd0bda06d21eec0352b0e19bc33f85ad25ad0f262b3811084330864a0243c5a9864b6a1e1c40d15190f0606d88b107a240021dfc26703390e7e0b287b8873b09c48ea901e872f51fc7204391a8fe37820b9c44d02e50e1e37f966917ad0e1627382ac86fb55648ec437389d25a3a1b7c361199a49a21b6d60706c10da6013959686c31bfc3e6832486b710c41ad435d815648921adc4dd05b90d3e99581bc85ab10e42f682d4869b10049d6430986123f641da8fbe868b160438a843904da196cad4862317a24fb428c43418ad6158482d433f8b2a33da19dc2d91ff50ce6200836e8363113416281b086630c6c09843258dfe46ea191c44d163e4662190c0ff27c50c6e00a93b6862f05642b4430987625bda0d8c44d0bea425c15641a380fa4ef2088c30928fe068c73b81111bf63b8422283171f4258f47c881b11f46068c73b83171f4217648c08f8a862f04446fd8fa3034639dc18492331f2200acb4d956e8613068c73b81111bf63e049ba8ee1088a0c2418b8fa3022237ec0d18e771f024dd4770844506023e440198f9d016a34dc3d6840b06363e8401494a9114a155c7d2831d063e15647cf431f88161cd48a88d6309ce13949b4431da88e520caf4836e863704446fd81a31cee3e049ba8ee1088a0c047c8840b062e3e8c0198f9d1a6e1eb4998843308de12049298d130b4a3e7c18cc44d05890c5e0d18e771f024dd4770844506023e4413b913928ce10049088fa119ba173c9c04309860249047c8430388064bfa180c02b184102fe22682dc8027004c05f421d8026087217bc0132d610bd60098d2a81ef004c07b42ed80265142175c01326a90ba6009854285cf004c41542e3802656ca16fc01326410b7600991bc85b3004c9a542d780261b7216ac01328110b1600993948587004c84942c18026427215ec0130c6d0ace009906e855b004c21742858026417200fc013003d)))) (q (q (ReplayFast.packedGroup 6 0x171e031947f0caa1784a4a840d096a2c8421d87e6840b08140bb8aec8b7f4dfc36594648b7b10340588ad480c7099403145b99f9e157c7e94555821a1332031c063086e503c232c4370bc2142492e828d0c824c34156436bad4e33a46b786a11b01018e232947f0bc2018c86287cf015216542d4855507b20daa2aac2252062403c81f8f1b0f723e948a780012e390dae0318465218a02a411285e10f9e09bc21d940f0fea0dac3a185bf0579018e13280628a8b3a1c2aa8fd083bf3f3c7438fc32be61a62096ce9b02c2401a031c06308ca51fc09685bb03bd0f1601883c483bf00c40ef876f041d077e2f08625086600c40ef855b01b104b62dd812c89973f3c74386911fa1077e81890391d66403c9f8903e825b1194018806314ce4c3caa885e10ab604b433885b90ca60a34337866d006257a40099586825b1784312805700ca01a42198031003e202c09684ca80c751fc2f085a90b4e018c2a282510c36183c0fc86bf0b2a077c0ee83b3158a2a3c89890bd21d257ba2a2c5bb28fe018c2d484650bc21e0c1b5850906ea151411f80d907260f522a2c0d90a1200c4290c521040d0dae018854486631ee419840638b76099403140679f9e3a1c7e88fc32a7a3e02031c36b0b52018c232806700d20164018947f016a16f40f2872905c6202c40784c88b7b1784a3f85a90f060dd40ef836b0b2a018c200846500d2171c5f285570fa2094c74d8ead1d56134c3754375a0623acc80786a11e350dae13290eb00c61194034872883bf3f3c7438fc30d423bc2031c46528fe1b940ef8062866340c481c8eb3201e54f47d241df8b52094430781f90d7e327485e806e80c751fc05a85bd08ca1b942d485950062018c0fd806510261f443c3836b0fae076c1ba40638b2a16a4a3f80b50b7a1ff423286e50b4e16840188729066207640e681e503be148418d80732cae010c64a80630f0e18dc69e855f0e950cc62ca85a928fe02d42de87fd08ca1b942d385a10fa21e1c38287d709da073c0ed81e106611e1e759864f0f0d1c6e81c8eb3267a403a2dec4650dca00c438d810d0c1e07e42de80728e3716a4a3f84650dca169c2d088110e35204e0f29143099e591407b91429023015c03280310566202c265880f88ce4ac2406d7071fd9202e235849a8e37200401887290e3607640e681df0a420c6c039965710151c6e40087b90062171c0e781db03c20c6c039871b101739cc59886370806204a400d5d71add1ee660d90308f07178420d860d09f91b9601890eb29e21e0a232c5e108ca51fcb8f86e50f711afe8188eb3201e1afc81f46e58b4e168423292fb081a10dc25a947f0be602cc36886bd242e0af456a46d1816620048759131002d049e0f781f1024e05d2232c4650bca1032232c5bb0dca1b442f084650f9e12d4a3f88018e9a1e368188eb31c623f64a708f1a86530ca43c647ff9fee3a547fd86bf1fd91e1e81890391d6640fc3c390008da31b44206872b896e4ba2368d0eb0bc211943e7947f24221b94368881722061cac7fb8e951ff23fb4b7d8e148da31b949088465096a51fc36891310ce242fc85e85b915a20f0c2e18ad28da31b9487584b50be6005e56c8aad15b62b04368874f002d1e1e0b0844119a11b96a3f85e108ca1f3c05944b588024844a384465a8fe1e1c862927d08ca076405b44658f0e1fd421d826f281e16542d48507096a51c420687d70d7a0af4372846529551fd6a4c85888faf039c3a58c4318611e1e2ca85a90a0e12d4a38840d0fea1834a4087870e9a41ec15e474d8e9a2b623c3d481096a16a4a38840d28fe17cc3ff88170f0e06943eb47ffa90216542d48507096a03623a5cc5f18ba1d2c62d47058e0a076c2e34507a06240e4718900f0a0e40fa3fecce91ade36046c387cd1b191fd6a3f87f18b5251c43f5c40d0fcf02cc56a44b5a1d653c4422947f0b4e44c487585a928e210342ca80b315b22b0425a87d083bb3fdc74a8ff91ff63fb40159707295d07560ee81d509991f5e2c48225159d1f4e89894f105a1126e07b849a8fa33fdc74a8ff91ff63fb43e6c02b295d1ee621b81348f0f02cc55a8ac115b220f456b455ba1d6083a112c2250f0e156c6b38fa88f530e8c76a8ee28f4b1e947858f9702f63d723d2c3a31dbe05f47684299987e2fdc14c8bc2862313941884225844a414c7d747a381661e865618ae515d21d7457d455b8ac6156c7d3479595b22b3c3ad8ac08f0f15ac7dc855f1f61171e5f2874317661e1c2e3829918861d5c628478f8ab23b2a3c6d56511ce090c839821b0ca51e1e3c387898ab615947ee47879fc6157c7ed4785888247bc5ec44ada1e2083a061c0c305c21cbc256478384ca081a394c031040d134626887288f03005410341cbaaca0cbc0e5477f8c2e51e23bec35f155d1dde3bb8ac48ef747c47fb477795e61d4c57b4775a9120362399caf515e61d6456247078e0e4002364c7330d910d5e6118c1506ae3122286c50d187e0d2c60f477380564b523b8c7191fed1dbe29085088edb00c4987476b84ca187a1bacb6d2d562d6a06cc37501b22b24563476983d22f6c0f8476795262a5454847058e0a05345f2837106ca30ca3b0c02b224d1d3656b874b15b51d0e6448c43190e1d3c62047418486086c92e44ad895a4bcc3c647338e660d4c654473395520d7c559472d959a) (q (ReplayFast.packedGroup 6 0x169c30586170362019a060c2c903c60a1c206806e80cf17cc6c780630c1600842d4859528fe030406c910d01ce03a40ea90c524fa015c03480650566019c4058515099903a60fd910d0c16008430c85a908021ee440680e9218a49f402b80650566202c26685150b1103a605a86c9102e1dda073c0d9020a17cc6c78063221a0304305947f0b5216842ca92f901f21c3c07480eb026a142440b839b0c9501c607380710e1903ae6b78d4f1ac203ac67440e9880220042c1810d099e03a42aa414d9ade575c3fe41358c6e52aa06cc5f31b1e018c305947f004218642d38627026a036420081c9029a0c2c16f860b0b5216540eac5bb03a905362f98d8f00c6169c30c860b28fe008431381350c2e072406c84010b521654a06814d03ab02d43bb900f20023f640758eb283931c742c482250db61c340e441cb816a2b8a0e4c2991fb10536a71819c826b17cc6c7806301f2008430c85e10b065ab4994816705fe4c0a07cc5a708a21c7206cc5f31b1e018c30c80210c16189c06085a701b103ae1298fc081b310fc03740c18be6363c031860b28fe18642f080c12aca239c082940d0c96086c121804705fe142415986e105c2561a060c5a9081a12d42f98d8f00c6182ca3f80c1016e2b52060c5f31b1e018c30c802128fe189c2d4860b0b2a16ec20684b50fce431493e949902d6039c283871100e31d5461740678b12089462c40638bc2018c22680710bc2019c09a8067018203e4031406781d60364060806700c61dac30a83d9083e11342be919b032a072460b814c839315f45338209078a58fc0e69526829b549caf440eb8182019c03185a70f06186c89886bd0e7a1ceca55863728fe1ca431b8031064e0bd491783db250a0b8c0f2846708d6132206cc65704d6187a060c0d901d6018c17584b500ce11342f080c10f9e02cc1ec857d0392072c20692fb029a05d440a824a8397484456c8acf15ae1d5c1ba41c9a17a44c488183330ce2588c8df40c1896a018c2d085a90b4e103415e80c10fcd03660338063089a036419781c90cae1d020e4c5e1039609ac1538235262a187a06cc433081a019c06c8657057a18543b7820881b31dac031844d0bc217d4219840d086e10ec25a80670b4e13f4898873b295616f424a857d03aa50ec7c6406780c611342f0806700e3195439a84fd0ed5019e2f0807100ce04d2035c57d047d019e033820501b201ac03485e100e21f3c0e4803100c610cc21b83110662156c3ba43118afa466c11fcc1703dd03662f08071026a072421b921100ce081411b823f0bc201c43e7865700c60c4405a83310652036435e873d26fe48bc9af432980ce01c4018855a8623107c226810d0afa466c0ca9145092e57a20a6d0311e363acc0a684450a6d0816038876d00cd0726038876a821740c478d900f0d2e3aca038c06700c6042c0338063089a17842fa84fd0b6a1ceca55863700c616842d385e10b8e018c22685e10bea13f439d94ab062216842d380c10b5201c4033940f086e0724102947f066202d43994205a1d612dc3c092668393503c21b85a9092a11342f084fd0b2a15f408687290a9a1c6c875959d0e66119c02c82e280e3019c03180710217183407cc0f905d6169c2d0844d0bc243140db82ad063202a427283112d4e36043518d3681f3169c2d485a100c611342f082ad063213941b5831080e3169c2d0806700c611342f085f509fa16d439d94ab018218dc03840c18bc210ec0d840718182018c22685e10b6a17d403380f9016a099403840f98182018c22685e109fa019c018826b01d60b2421b864503a20812060c063089a17842fa84fd0e7652ac2da8067039208fc11b95e9182e48bc0858499018203e20e4c06700c611342f085f50622072430d82ac839311342f085f509fa1ceca5583110b6a1ca403890eb0392078617d806e839300c4917946505c607840e4846b0a990c560888f9a80cf019c20681afa5f61792033c4b50bc20f8c1958657057a1f3c0598ad100ce099454e406780c612d40db8ad91582195c908844d0bc217cc18a8017035e18fc0d28aa3052a019a18ad0eb06522b5c31f875915460a547ec41af95b22b041b38aad002e0c5431f8aa3070206ba15ec65700c611342f0860d057a431493e82ad016e076c0e1962f06210af630685a70b42195c25a80630be60af2195c4b50bc20cac3e784aa86570f8c25a81f906550f8e90884b500c611342f083e30f9e183c32b80b307862b0456c86530c2a0dd415687950e9e14fc56d465395a2082487585cd15ad183e25a84ab8c3e09ac3f342bd8da226c415e43e380c612ac30682eb0c1e0f8a255c5a70b42018c2f084ab0b8f186c0d844ab896a0caa1cace951ff24bfc7f6432ba81e10eca3f87e6860f0c1c1cc83950d25086640a821880c7099403186550bc2187c59087cb0bea16d42e3832b0f061cbca5586370b4e067c394432b80c6195430f8b210bc21f2c2fa85b50f061cbca5585c70c6e10ec2d395a92756194c1958bcf095610fc8748204895718dc69784ab0f0211b2329c0630caa187c59085e10f9617d42da87830e5e52ac2e386370e5234bc9754637806208fc33e95e88657171ca3f80630caa17843e585f50c3e2c842da843b016a01c60188071065648ba10cc219164a4014803900923064db210ccead1d523aac72982191ccd) (ReplayFast.packedGroup 6 0x52fc46882a924b9073e30f85a70b521654ad490eb29e207440e787d283a3017430f85a7222e0be417d81d0839f1e04a569471081a078410181db039e52ec5b4420398b230bc3ad8c7083ef10ec137956a83c71d1439f82f90cde445a0f0c70709a1077e5628363155d0776290850883ab1fc430f41d1851e49720e4c57b2c1d06de12a8570836b10141b4419d84ca06720d8c437033901be340806e835f0d047dd414d802a202a09ac42d0369049e21b91c88117102c0454101854e29da07cc5a10bc50136011804c81d700e486840e98ac20402064c07b103503161298c06818700c406440c188065bc2037c677171901a601a92d680cf011410e406580f632b2031d54f22d901868198f6519a63c4a02ec1af00ba19542f98d8f00c651fc03085e101ce0314060876c80c301742f98d8f00c60184a3f870b0caa0c1c03280670b2a17cc6c7832f026a0f4c6b795d725f203aa033c5f31b1e018c03080210c32441410340658c2e1864032806880c317cc6c7806300ba1954030806700de030601885e104ca4974b5692e5051a004c2fa95e880df17cc6c7806300ba1954a3f806700de075425a85e100c2039c385871501661fac97492110a22474425c87930b26190c98c812707e101beab288e70ec60cdc8ac90730436192a033c0610eda019c2f0805d0caa0184073947f01d1019e030876d00ba178432a806101ce51fc25a80c50e561f9a032d27d00ca4312030c5f31b1e018c02e871528fe1954030927d00ce4be4196817080cf49f486286170c3201962ea80b680c3019c08281fb0bc2017432a81730be6363c03186190b521654a3f870b0e2a05340ee806500d204d439b87930c960e6c364806103b602d2034c5a9096a02cc0f140658e1652ac08281fb0bc219540b980210c321de43b1864b0436456409a839b0d92019402b80690566202c23384c680cf178402e865502e617cc6c780630b52165438a814d00ce01bc060877f0c8e4972060c5a9080217cc6c7806300ba1c2c38a85e10caa05cc2ca814d2956168427e8793084a1294258846d01860862037c0210c321b2c99440678be6363c031805d0caa008430c806f0be6363c03180210c32074202ec5f31b1e018c02e869500ce10ec862927d03b244d41c5935327364b8c15f840d060e07841eb406780ce16a401c85f31b1e018c02e9105041d019e03381b700ce119403384370182178497e40c18be6363c031805d0c320084305830701820f54193832f040d03062f98d8f00c6019c387805d15de182c01086190d2a030407c854303bd03e6206806f80de036617d932880cf01742f98d8f00c6019c22681b1039200c407c81f7046e0364b6b91090bd612b20fbc0f90ed907260d880670be6363c031805d0d2a12d420680b315ae03e456885cd217e2a3207cc5e10b42169c30580f88363019c226805d0bc2195c1359699036200c411e850f039106c632b80670be6363c031805d0d2a12d420681b125be0afc56a41b18bc216842d380f98c2e06c2033c5f31b1e018c02e806703ee00c407c824a81b30cbc10196d72d720e6406c864a84071784972969907a903e62f98d8f01f2018a0fbc695096a10340598ad703c62b442e690bf0785078e206860b15a9019e02e85e10cae09ac033823d0a1e077c97282092d3242920efc23d006209ac32b805d060e0726852820680cf09ac32b805d0be6363c03185e1081a019c97281c92d320a9cb2f40678cae01742f98d8f00c60c1ca06806701830414153864a80cf195c2f98d8f00c6017401084b504d616742de405d8182017421d844d0be6363c0318385036e00d403384ac80bb017428280c080bb03040db85f31b1e018c033828700b901ae086806a80e3113460b857d2a4e22b4af4405d80ba030403385f31b1e018c2f0807083ab0bfc187824280e3103425a80b315821e3406286130c220754038910d15ad01c63ae8753159e0ba456d405d80ce09ac91a84b500ba403c81c92ff1d650176033865704d6103425a81c90be6363c031910d018211342f085f5046a164411d93f700ba2b542be80b080bb017422680710c8a0b3415180b083932adc10440c18182019c2f080e708ca17cc6c780630182019c01a824a8183072497d81c926a6030403385f31b1e018c13f92e908de4434ab284cb0a2250343d190311c623c6ca708eb28393019c0e4843725c617cc6c78063018208fc12886130d7e1ffc06281e30aae077c1d98ac50b0602d20f1c2510d7e07d488681e3016a1e8440b820283c7443412886bf03ee07d40f185b907662b1402b8069050a202c2aa41e38d7e443438681e3102e143211fc067039210dc2f084650c4107260e485f31b1e018c0608067047e0a1e018824b8a1218ec107423fa21a08a425a840d2aca02cca068ad715822b6c3a99031201e38c478d8205804e323a0f1c70d15c61b4c03281ea8393030411e840d00ce195c2f98d8f00c6443402e80d9a24219c433f871c8183019c0e480672c06019c2f98d8f00c6036430980c10eda075625a840d0166194c54640d98bc2019c07381d5018203620eac067039300e498740e981661cb2073c43b213503663b680c5896a1faa060c0670be6363c03185e10cae4d4c13592e305924b9410495b1298610ec14485f521d6503406086490e4a00c406240678be6363c03185e10b42))) (q (ReplayFast.packedGroup 6 0x78c0fd821b1fee08fc39383b50ac61d241048261086e017468682bf03063954b358b850a2a075214bc4371a1a2c9c28a956a84ff1ea40cd827f2c2e2e6a13fc7a903362e9211fcebb047e3c8a0fdc1a702fa1d2410d805d202e1c9c7fb83b503f63c1c0c182c883f705f40d387490ac6017480b87271fee0ed410441e3834e158c10d87490b120a1c0d3817d1fee0ed410d87490b12158c02e81fb087609b468681e320961c9c6228f1d03061aa45d241e38e9201747fb83b50ac6078c0ac939b00ba38e4125c27f1e4507ee0fd81a702fa3fdc1da821b0e9216242b1805d03c6158c02e904b1d76134c0ac86f90ee507ee0d3817d1fee086c3a4858900ba40440fd815904964e6c70f8f0704ff060ca9f93610c71092e80881591d3a473443d87ef0d8a3c1a0fdc5630e923f1480b83bb03c71c9c10441a7843605f40d384371a7634e402e844f28f1069e3a48589044a01747d687270412321497391071856320c1a88ff682fb086c3a4805d034e0a440f1843b04860eec0be872707b207ea0bec1a704860eec0f182910abe086c3a4805d050e16241ec8ac5016e00bca5288610fde0d3c0be81831db23c0c0b4815116bd090e10d811083f7312c1338d0c83c7069c10d805d03f6078a101c4370056330c9ae82510272187cad4950683f70a441dd8749016a0f6456241e3852211042af8749016a078c22c88590f6203b47408e4b0e4e09dc57b9517154d078e73a8edf1f324dd413b91392935069e10d824303c607ec0d38203049610dc3a4805d057a1c9c7df83d90612312c97386e3220e343430e820105bd092e02e8f871db63efc1338727086e1d2468682a71805080e3a4805d1d2239c439382031ce2393405a824a834f07ec0f1843704361d2402e82cf273609b468682970e4e044413f83b5057e312c0be81831aaa2c740d38b8502d203fc6e7427f8abe1c9c642827f1ba6101407f8c73097e2c7213fc55f030609fcb868caa859b423c24842a78abe110422c872710be215c429884f043e50fc5c281691e710a5e9cd84370882157c14b845910ae218484187ef05a20ed416682a71bc10b360c182cc85a33c0ca9f8e1a852f3bac14b8e04859f078c121821b00ba0b3c088826105a10b7e1da83568407157c3a4820285a310dc3a487270abe0174686844108b2217c42982d11c9e0ed47aa875e85a31c9c3a4818304fe0afc1da8cd8859f11042af8e811cba11640c188610fde3a64166c1510c7107ee2af821b0e920174806872703f63dfc02e8eef03060f641848287173a16cc15f41fb80ba086c12181e3201a1c9c21b8749059a4e6c1368d0d03f60b3c1da82bf02f245ac3d242cf9df6384c0c180ff17562c74602968683f74e6c21b855f1dbe37e40fd82891e710b36393855f0e92394473a81831d260ed410482c9857e585c2d98b9c857f2eac3548c4a857b3e1c220855f1df2060cb868e1104ce00bc7df818314c6538c09c8f4b0c72136c35d42a781fe3a0a14cc3b5238d0a5eb8683a3051305a491b41e38486086c3a4805d0b12078a143c3d9061230fa101cc8504121d1497396170e7e441c1da83ab074a30ac36784e105122e8a0f1c55f0e920a1c0f18202851305f40d5913f1632209c25784bb105e31ec4558c78840711042af82031fce3be47c3818308b221843f782cf1f7d080e2af8a3314621d2414c855f052e4e6c13684410512080a14bc4410abe116442c90ab052d0a667408fb327363814013840509661b642eb859501cd0a1e2af87ad0e920a1c3938c850e8a1cfca8b83a50cde2e8c03787a4852f3b0c3048e98851311042028d57036a215c2ca90830c3e54fc37694411e55080e6e58e411bc210ec03d815304050a1e220855f1e1e3a9480f8f991f9a060c9cd8e2523ce1f043f69086850b053c065427f8882157c22c8857109e420c39387492e3a060ca658041175651ec29d853d180a53fc13d84d90d721244625886f07722082125c18328e5090e220855f04365344088423f8d8a0554b8941e38e4e3214b0b910703c6138211ad2e70dc6545c127421f86e20d943af421d9a1e1162107c253041d086e3a485f31b1e005a10cc405293d083e9028cc284133214b0b8c3e8407134c43a41fb97b22214a1f41b18a12099492e839b24d6036606c828e820330ac1a98c1e80431c34010875d0eaa326a010c70d18961d4462340178202017400b850904ca4974370839b24d60a3c186830f05f607ec9c181b100420b8417b41fb8a121b8413290fd263e08220fbc0230056387a080c101086e01742f393ff089e0ab2080c26b002e0404800850924ba1b8487890fd04125b5c1548aa10efa2b12080c26b00ba005c883850924ba1b840fb810121e243f410441f78a121b8492e90f10e3a43f434f924905521dda0f0ca8f158a0a5c5534017802e10dc0eac5e704ca188a00bc01703aa43140ec927c83ab005c0ea90bd00ba55cc92e41d580ba005cb0b826b0c3e16a42d394bf22620754135861f0b5216540f0903120723acc807903f0f721f320f0c05d04d6187ca5f85a903c208f4af7876683c312d4206874c83ab0afc057840d11a1005e0fb8265002d074692e81cf866a49aa00bc01703aa017430f85a70a1249741cd821e802f187c2d4805d0be652b4a38840d039e0b4416681fb2a2e005a0e7c61f0b5252b420681cf00ba) (q (ReplayFast.packedGroup 6 0x20c43d5909f048654cc8d48401067a014406883788567019c713424382c2090a0fac40b0bda00cc0a6849b01ee007c34284811ce60fe4267841b0d96259c32640e5a06235f47548d810b0a485c9fa85190dda57dc00e406780ae4a7c14b924100ce3fdc3bd8ea9248211bc04287b5213e128c8144067a2b6102c01983f90842106c02b810d248208642d184ff03ea0acc263814d00ce0a5c08684cf098e039469782bd17de03445ee42bd9fee16540fc849b0d021a242c682bd0dfe31c464b85c917a50af675a904d1e3a16fc9c0866720950ace2ab85871d7a413412b84d321461bfc7fb41f5821a2c540fa8b1b01ca131c2e48b0503f2126c34486370cce4d120fac5871d7a41340ae8a5f03b62c0a02bc0571a1607d202bc21903ea4a7401b840b20da015c85d82bd15e20acc25d81f900e90ace56a85c515e5015e18a929d052e102c83685a300ae098c5d68beb0ba2144c5ff84bb09fd048e0c1887280af102c836805703f20acc8af8123171e060c78841fda9c61ea40cd8b8e83eb08640fe80b903ea10c41688dc3045e2a3c24282bf052e2a82168c21903fa07d424281fd04ae02e4550821903ea10c415f889b151d0afe0fc81c083eb07d42378ea904ae0c5415f902883eb3aa405c82571542389c18a9029045e15745478ae303f207d42a984bf15bd07f692080b520523aa40ae81fc857f134c0ab855d21410af6874810516cd0a9e12b8ea8852f09547fb421984323f4a13fc2631339086610c902b04fe390c2348f2c84ff0864815827f1ff609547158f15174e49bc16f427fa056086415e4243ac3a128c2ca8cb084330864121903b01523fec12a82631541090e121902b04fe408c2018f2d088a0a5a13fc24320560afc756424384324a7c81d92411d5a40cc7fd823f82c20cfa10cd03b043240ac11f827f048602dc01a92a905a2100c2cc82a716c90b467858e23174e09c413b91d5204909fe7cb8ee7018209c413b91d51f6d090e10c802f047e40ac12182a704fe3fec1d882d10b32100c6c48f152e2e027c16fc27123aa40f2168c26329c6066c3d28b8e854f159c80d8f27018209c413b91d5054d090e168827f0486160481f42d185a216642018b6485a33c2c80d8bb91ff508fe8158111205608fc05b8ffb07622b1479e8a8105a206b47358a5e85a338ac11786ee847f490411f42cfa98a519a10cc21920750b2622294a884333ab48158219057f454c8044219a056086415ecead1c56538478a4219a05600cc9208218856f00a47a442a79f6e159c82b42979d8e00ac9df8b3d1ff90a169589065091909fe12a8ffa849709dcb19424384c62fda11fc111230640cc81d87971ff5086608890331d5a0f2412b815729d6551c3db87b10822104c8b0885928be42820fdc5d904ee112c9c08cdd0b8618c20f1c05505b903c601582572bee51ba06ec721176a16ac1ff40998e92086c07880dd019602640f18fa9044a07ea04cc0cb01ba086c10c8099019618b410cc2430ad6037410d874903f7162414341e381320efa065c0dd01e2086c3a480cb1f523adc7ee83bb0c0e0f641328be281bb03c410d80dd086e08640f18fa91ff60ed41448fa91ff605449cd8e3501fe01748288f71047e07ec0dc423f8fd2420c11a8f1e83c7086406e843701e20174121823f051215ac9cd8ffb076a05440f1856b0cf221843f781bf037a03fc6f7817b1bb9078e9cd81e2847f090c2b58219273603c471180ff1ff60ed40a881bf0fda21748db421981ba0864271805d0a95086607880cb0436086211ac44b271d086675b90131ff63dc40fd8fa902aa4d743d7907f1c320cf4b6841fb9f5205ec78f40cb81e208647fd81510195069e01381a6819703c410c805d1ff6032c81e81fb1d59032e750902502aa00a4065421981e2086c02e8e7d1f6e3e5cabf8ffa841315ac0bd91c50cf107ee01580ca834f101416d4101adf24d7206ec0f104361d24112858901ba4e6c0d3826d273610ec3a48ffb076a30fc6aa8b190202320c37c86f31c7904065fb910502021b8487e931083c73df4722970f1e5d069e10d80f100ba3edc7d48fb11f2e086470040dd81e2069c06e9013208e3adca2187b5213e3fec23b831681bb017407881a701ba110c0f181fb0a8e3afa0fdc0f1034e017406e844303c600ac14241e39d42482480d41a7843603c40bec1111f5103768128ec920ae00ac9f487b110b20372078c21b0e9205f40d381e3041203c41ec81fb0133099c0b4843714c602dc04c41fb8e920c247fb8267086e1d2402e8d0d2b8a158c7f08f75225e4dca078c17d0436069c0f1820903f608d411f874906120f64393843700ba312c371873f220e1874337867f01e108fe11a8727086e1d2402e8d0d07b20c2462542358ac61d2402e8fe11d760eec11f8f7509c6092c13f825119861ed47fb83d90fda05540df8297046a1d245658b63056e39b464e8c3b1a5e034460c4297988a1b8c883860084ff10dc02e8d0d1fee0f641298be8849701747f083bb0ac61d24125825119861ed43f68ff707b20554adc853504fe2b145af8c3d056e129cb72427f8e920a1a125c3bb0e923fdc1ec825317c508feae690f5223508260f181a70ac605f410d874900ba3fdc1da8209273608fc393843704da0a247fb805d02a21ea40cd829704fd08fe71c81510495082602e817d034e) (ReplayFast.packedGroup 6 0x570c88996d506350116910818f021a160ca1b8031039a596c0f2801f008a01642df827e834304342c19437233a079418d4009a05a000c10c8009034202dc0ef8dd91dc607f407f95d103361ea40fc8a5c83fb37640138e5504ae020c3d990c105d1077e00481a1016e000c0ef81e188722cca0efc297043200240d081e1030602dc0ef41f99fee39ac1d88a7883bf1124175942b22c216645408aa115d6180c7fb8f3d0402077a0f0ccfd1bf9068610c800300123c440d0829700624acc0b4819b0f5247a40fe41a1816a00c415382950026166455082fb15d62aec0d083a103f2078217dca8103060c5214ac19b0f522a02004c0090006086414a82fb252e395217dd29705d733f46e1429584ae00ac04187b321820a54174d0a91bb10a5603f80b31fee00ac12b80830f5e452c0ad829502ce29b214accfd1bd500260018219244e002475e8f25005651bc3db916104ae166430183f30dda11bc2c1851d11823dda0f2c2370b0a059c271818d2bd245f40c791128013000c2c29227021a002458c8ff71d5209545fb859918fe0fcc10080d1183d002691381a509de15cc4448ea904ae00aca3787b722c2166485383f31af635fc2ee85db0bf1000e02880030012402a0a6c40927ad00260018009206901863d880cd26b9013e2628e0280130864004844103e50026816800380a208640a6806105d2000c0048f95294a215c84184411e1251740c1901f23ee0292004cf0904c60024710803d08122e9c119839c801302a455082551fdd000e174806100a2086400184410222001e3cb8fec8007086403082e9029a0bac10c805104c6529c42d87ab10ae420c2ac8003000e0034480899d146607944fa829514f6469c6ea4003a94e216c3d5885709a60bec6ea8409045e0c1c78785d90012000c0274307a94e217c8b791d504e20a6c12a8efa85f7098ca538857210600d426991db0bae09248fa827120b229ec01d803d003e384c6f3812904aa057c59f42f986fa09c45d342eb8152240417542f7a3ee40da17ac027034e1014b0293ce85d723fc259826301262a8409c85f708a90ba603082e384320afe22095e2812f00d41318b3b012617b404b81650836561c838866f09fa01a2152c44117e101860288061200909fe26782bf0999018613f8051054a018216fd43910ee4bc2152c14d00a2098c2cc82df1fed09fe0a6805104320b8c808827f1e0e40441748f9284ff3c1c05484d3089201ec7fb825504fe3fdc37f825527f20a9480b42df84aa1bfc5fd82df18010a962f6826301260a9460042e3a052053402882191e220b8c18a82e982463fda171c0a91fee1bfc2cc8aeb15ea0b7e8f28746857f118c24d414d829a014410c82bf1d361104168d36d200d0afe0a6821900a2454c75594a710b2451c75595d50b3258743e8414d85a20acc81482d10432134c12b8cc30f6a427c1ef807906f6053415f42d180a2401215fc4d3113e2152083c10701910ace2cc8eb508ee49b44248ff6829b057499e84772559044e70f8f072a7e3e4a030d0111c6633f478e4051829a4904089821900a201840a69035253e044494e846f0565053603080511c5a11a478b411380c208640288441206a4db475740679cfe3724a9f8e5a80c3044c920811300ce014410c843508164a7c94e8489090241b43d6811108de529442b91d902725b1c6c3845d00c1044e033805104320534922859525260444a52885f22de0afc70a82552406044ca4342bf806e529442f916f04c6538c211936b1e9d08860b5915f04a210041fa84570f9208820a6c21900a2019c0a68d0a8007000c00384b2829b11040a6825104aa42ec8af8e151ff204e40ed84090ab2134c22a8a33146217dc9ea42bd8746066c5404221993e48b428e4107a0ce14cc9d4406fac3a33341c3406780a20864033806f0442041a159c1532d8d041e08894a510ae420c01980b51ca6060cb8e945d150200ec7588107003d0886028806f043211040888561056d07d69208eaa80df0864028806700de0434920840b1d6633a46738eab1ca6161c2ac84d3294e01ec5198bdf10b23ac4855914703ea131c23783871d2902e622082b680df110415b85590aae49047898d8520720434205919d04ae00cc8b188c10f6e3d94453801303f640dc0fa8555098e1b2c0458d2f0902259c03790f324e20d0caf4879e80cf014410c8067017204446e094a510ae420ca9f8e528173014403380b90432110411081111c621a9c0118f488443095c22081110ac2551c7a48ae300461604714406780ce3acc028806704321104718802309163d242008559243a40e2033c21900a2019c2189537243a12140e084010b2a110422b885910be1ec48a387db22de08846e08e951cce08bc12a84db028a499415083510c05088612b91a30f320212033c5870882019c20080b308ae2b8c42c85590f6238a48d78eaa80cf110403384410ab2316420494a91b81019e7148eab04ae2d82028c0512059015e21a826305ba1b7409a405180ae014414b80670432053621a803904c6476407290bb17ee05940e18b8f0a5614b45f98c03029a03dc8388221008e007a072c43504c647640ed90ba80a3015c0288ff704aa12148cb8431007234b42ca85a301c9014610c82b31fee40a437f822f04aa3aa401191af21660584a5087b70f661ed4138902f22c2))))) (q (q (q (ReplayFast.packedGroup 6 0x65623784f50341064e12b8fff1aba31a4a2b414b8afa490412b814a82df064c962414ba23a1cd498d87af20fe06547a794ed1ac5042e028810b042a402a085c14b1d66095c085414b80a20b14089814b05d2401c6b58f052ab61edc45381fb201a113439a911d2c6e20fc0b785ed05a10ba68a9805085a353dc0c9414b80a2052c80583031d5d052e277814b0e361664807414b822615f40a58050858b3a6c110ca751ca5052e047814b2bc63a6a0a5c4ef087a095c0a58195889a447440a808507ca1edc11083a7100d052e04784ef029620341ca414b84ae0652002c14b27ce00143554297888a4d5a10acf17088a0a9a0cac19520160c0475741958dfe08546b48f050dae4032028c05101521964028929f00a2489c8148195200904c62cc8130832b3fdc816859908ee04c6424926c80a33f3c754966b0262044c0289031248210dc38a941308de3fdc129900520061654681405182625c1402841319f9e3aa4098902d1fee40bc7888253032a04e404281f783ee1eda0cac2770bb2094c0ad80290c522d1c59f91790f6e09148b7964116ad04c60988113206217b42268735223a14c4a7b828d205220fc162816e826313bc089813102ea44748184131852e102c0198113026240c42268221051a0a2c2f6857d0e6a065420f8d63258a0b166be8193832615f4191844d0a9245f43658712832b17b40b983fa826315f408684e90322447409881952226472c18d4297852e044a15ec33d23fd0a5e22684ef087a0b7427282c50bda0b0c0ba822105160a3414b90310afa0c8c39a83e5079e598c18942979fee13bc33a8d8f1ae212343908b70844317b45cc41138006044c05486588227000cb82811283a3074498741b39e463dd48a590508227044c759864f0d7d044e08981b3000507ae1689008836706cc7e181b31d36161c02e87bb20123fb412981df005255ec2ac9007086e1c54aba8f5711823c120d9c1eb03663efc10e805d0f763f4c7e8855908ee1a320d9c2212baa3ab474a81b31d55088602e87bb043252a42ac869b1ff5086634d8ff88227000c0898daf002d044e2c3811300a107ae2c38113886e1c54aba819c80a3401402e877b1fee3aa47e782531e2240a481792ff267a173ca5b400380a2000c7ea4051822608840f580031fb208640288297248254c4778811119e65c8a14bcef31f0649042c084851c1a4d343e38f4480a301440018fd080a3086400181eb00a23bc40888d491a9a01047df42218432000c0f582211f9d0106224855d09a6523402088710bb25c22110c1111f860a9477840418306134ca46815910e221ec841884f2e121fbc9ad94cb014a14ec2ee81bd0082508c1c783ae83d7044c0018fd9043207ac7e78587052e11047e884852a62088464f42979f9e4a7c70584351de21024a02885721062f6436a8f4283d707ac10c800302263f3c14b82bd1f8e3824777816b05f10af67e782bd05c71104b0042bda52e383a14bc219000607ac7e78fbf052e382420486ff0ab2134ca0288592156057c28042979f7e0b7c20286e683d708640018fd90226161c7e780a9244e07aa10ec4031f8507ae0f58fd083fb1ba472641eb8ab22b8a089c0030432044c0f581fd1d0e16bc2208b611c1507ae0f592411f8507f60f58fbf1f8a3a242d781fd1f06490470694250f5e420ca9f8ef283fb3a247df95371e8a013c77941eb80123f3a0d0d22b22b5044e10c82bf00a1019e0168145017a2e5c3ec88a280a3000c7e7404596fa330a004cfbf1fa2151437f845480070144004900b0226011402880090006019c05b95d10341044e001929700cf08640288009008a019c0898fcb03fa39d46df81eb1ca107f68b180b90f62158442c8df929be3b7a0efc15b1fd9044e022800900a2019c001821903be02cc0b38a6d0882044c6df84691ca1044e7e5811283ef229c0fd41138052056c9df84091c25019e022821900a2000c00490191c3e3a7412b91a30f5e420c3d881f71e0e02cc089844917b216147ac816728e248ea022c003008a489c21c80670432002402881fd03361e9410e94a5254a21843f785610d62105477d421d9f1209541318b8e83fb000cae88045808a01440048fcb00ce086422081fd08b221843f7821d1ca23a4c73a82958306578210ec441043907f62b08110808b014400480670006086402281df9d36072e7828fed009e3d5a022c4411d3650dc6b7900f008a100424941a183361e94540406780a20024802404fa2961ebc66b4045821a06840f2804500e9002600182190012077c0e5804f1bbe10140fe8ee92a6a215c841829500ce57449b58ed6852b10148a441fd8012077c027821900064a5c2208294809f072c0018219052e07f40e582970012077c10c804f1c0615846e4840329a5013e202803d27ae013a14bc00903be072c10c800308824a5c14b84c51b91072e0ef80090432000c0e582bd1dd215842208c1110c21fbc1718e5b08723ff4aee95cf1dad0b8e20194d31dd10af62209227052b0a5c72d41cb8432000c00481df057a410c0e5858108720a548ec41cb8396044215ec441244e0a9e75782978602094c7fe429582d20e8c0cd8ba30ac23e82100c701022107f605b95d1057907e613b80c083d700f4b8e41cb8ac216040e541df85c600220c7c167244207ac8bb831a80b304342c181672442) (q (ReplayFast.packedGroup 6 0x1ebc7ab907f000a364c0bc833d279a46a424b8175235904de09b8eab00b204dc7898445043104de09b8059029601740ad41738aca1e3a0adc68703e5052e09b80591ca629d4757408384ae07dc0414077a2a601da09bc30300b104ce32f8020825b454c78b411984a65932089c05d0d0e394c75895d5046600ec00082db0bce09942ca93452b62007a02cc059015200bc97b811281272cec8ea8093051a059405d920682270164082c0a90042025c08685871676024c0b2879d017719bc33f85ad00d1025e332805d0cc5022e336867b091a02ea02ccea9011601640a58eb880b340147fb902904a611dc0b08cc30f6a427c3b084a324850146129802902b642ba010c05900a2086c02c805d006201443a4925d0a1209942be81cf273e081c0ee90eb0041022e0189029200a017492e8265267a073c927405980b24904028808b012e0144089808b1d5e3c5c0829034822740b4045c0592482022a082c5650591022e028808b0dee1bd47fc408b80a2016420587490e3e31c40198105011643ac366820d17a643b42e48c96820b014402c87490e3e326420587490e3e31c42e285cb0ba2325c649810517a501ae22284411cb10166035805100b2489c04bc0a90e9240d47fe871f0df22bd2035c059244e014405487490e3e025c57a86f71ff1016602c8fd500b23f0c0358059022629d4726411380d655c477841038b32453a02cc05920160164757805900d63c5c2228077880600ac9df85d31ff901660818e9b020601dc77d806b02060144047805880ef040c7f6806b088a040c02880598dee0ecc7e587490226077c0428cd10f62016442c80772011016620080591eae335c3db916122de180c2e782a082271c7c0968172820701ac110915300d701ac7e740d18b3201d6a30926c80d701ac9138075209201443a48ff70df2489c38f80a915e901d603580a900a2489c3a48ff70e3e599a035c06b1e4201ac0998e5480d740b402881130afa01ec086874900923fdc04783b304aa1bdc0c9813319d633b474e83df005a04dc02c8e69028a034403a810300d6071419796d715ea0f541ac96371d7609dc9fc8b950232302a081cb5f065e1da2068c14509de15f42928103030a076428b8b13186e133c0688d2f182906160a281a516be2c0c5ba81cd220a15b45918b4f1116061417283bc80b315f4086819102ce01640f44137880204da099c0511fee095437b8133028602143db91610c061664802413380a23fdc37b81130e920ecc0c984dd0afa04346ca819102ce0634099962f2a1607a41c990bd22aa0c4c199815b068e1c2490f8b8283271c7c3bd817382062bd2089c113205904de2cc95f8822701440898ff71d5200a43638ff70766556c1c4820f02861edc3d781b304e220c48d4833d036d044e0899029200a3aa40b3858304ae1664022411380a204dc02886f5022613bc3a4816f8e3e2bd20a5c2b31d3904de75c9015209e490c347411389de01443a48ff70e3e1be41d991f1020732945c1405182064a7c0284097a97a2bd2028c0970206014478d80a9088a403caf186592085025e08180a90cb2025a085c16f1db1025e08181130afe02a408693e5244e0144085814b0ce6025c0478f051e2604dc03e84d702de05cc06d8ffc82e716642ec83ea82df036c78141379dae3b648618ece812f025c081410b8226040c91380510afe02a408693e5021608747e18fd10cd23d0a085c051088a044c081810d0afe02a40178097021604dc13b8233154e00ecb74926b25b504de82095e32019042e0868103015210045de807504ee2a9cb74926a812f02a404b410380a2044c08581032e0a3f6402e8525034a3acc8078d991b3a3c6c822802b04ee04dc27790010c9e083c6618aa5075a0ea43d7856f2106222ca809094826f40e4759900f0f724bfa081c10b0be6363c089813700a2040c085805d02263a1c7eb8fc3043a55a42bb88590f6215149ae41038226042c2f98d8f020604de205843300660fec2cf93310afe04348ce91d10e621c2c3c587910d9612841e5922f0a9e0734b794115866a53d2081c051021601740818e9b02261a1caea934308de11dca098eaa8207014408581130206045478292ff0aee3c4a08ac445113a4efca33825310b20e547f687b110861c54101410380a2044c085805d113a04342008bbd0296040c0a180810f5e420c84a803b0bce00c4132934500e5040e13b84010a4a0694024811509d20644406825302b6458ca5b87b70f5e08a48b7908306360a74a729095275204dc1c1803f03121f943ea8103160e0914584414b88063c12085c10b1faa042c02881131d0e3f64014814b24823f440b78fd729423efa0b7cd4b02dd052e77884452bc63f0a085c1130216052c6c78eaf248240d498d87af21061edc8b7815d1e2e410c2be810d009205bc8208277212a4ea401d964f045252dc14f825104a6438c11b934516120a3c213842d0e71052e028810b0226052c0c981f51d66394c0b98eb119ca4854b058e948327095474a417399ce05be88e8735089a102c2be85ed02e614c4a7b9253051a107c0b78d628297014408581132482052c789823f1df9052e920814b207208fc800414b8afa102c920814b2ab61edc3d788a7210607ec81b87350bda05cc298925304e21a746b1414b847e4c6c3db87af22c245bc453814b0325) (ReplayFast.packedGroup 6 0xf4b814059888a0162043c03924ba16a41329229041501a60348087030a03c46eb81411bd2385426b805d1c5a097c8f98bc7067a04441e494b928660c920a0cdd700ba38b465b8cb3086a10ac0888e1500820b64715404182b2050402040f181e206147178dd71bd24a0405683c9034238b4a4d8859215613ec70a41a1a5da2e4408840f1830a10ac1e481111c5e38540978e2d01e2526a0c2d47f0309065619e8ca6830b06146e04193879252a20c2ce2f030a38b431e8e14830b38bc98d87b110b233847188cb90cb62092071c17b01c5024e2f396a8810f01a4049808682b709c4031412f84c2179c01c85a924ba52541559256822715049304093888604bc049815b02220f24a6c88592156451c0898e5306de3bf20adc15b250e17646748e9500721bfc6828ba710b209c412e824900c6451c2108481269217ea0add2871ca504be1fb809302b604441e48185031e341c7298d0510b242ac9749323025d063e08884092999061678b840902ef142c682415b82b64bb47298ce9007a341442b908325d229ec991927682b74a1c75741418dea1152043c069010e0504a3f80d51d610506a3f8f1881ab5c0498d4087a50e021c06a81110f8e052a06ac087022203fc2b380bd028e009426b8bf910b2218485580530fb61fbc0a0850101aa364c0df901d21ce2132043c087004a04441e480ff1826052e78c811780ba3c5a07ecee900ba3baa043c0fd010e3ce207ec11702961bfc0af815b007a11140128409174e115c92693cf08aa084c42b80fd210602841c681c682b74a9c775414ba54e3e3a08bc435022e03fc77e8fff007a4e6419d41178ace2fe4078c8592156451c1b740878ace009407f8c131da501a670e80f1010e045c03492c9088602b4134952b217249fc7868f5f084204e401e91e280d34b24782803d00f61764056844309de00d413490b90842496cac382710d0219bc53d828500d21ef48418595228e215c2fd949b09e213d4479411781e23c14089c1110886044ca6c40f181e2162a082c4d32e1103c6043810528fe3e6478780f1022710242854105a8fe02b47878269259242e493f8445007a3d84210813923c503c66bb8f0e810f13bc0438dbf1d26057c728803d28fe3a9407881a50ace03fc9b1817701623a845348a5b0af6355475383b514c903c601e8445004a3a4c0af8cdf19c613bc2048d05279e493442c8857046208ac07e87db2106028c050827104f61fcc12e9307048e1f94751833d126e364c22a8188810f021c0498e1c810f162c0ae92610f622164a3f808681730424930409382124c6a043ce2529be3c3a03bd60b04ee2284404920280e72cdc0468a9a80271424018834700260b84af4930e80ab49f4018846102e1008630185ff0b2a105c8dc83fc80130024010865f2e0a006a004c01b248201cc010809700ba006c004911d253e3efc40a8fd51fa23a1c7a185af09ae0152004c01b253e00247df801b1d123f6c7ef8fdd00ee16bc269805480133f540048fd280ef04e45a591f080e7006cb82807700e6008404b801b011e197c94f840b021a161c8ce895103ea3abc7298e950dfe057c22a8ead223a0c7c7338179182e4b0cb2787dd00764ada03bc01b253e3aa4039c01b2e0a01dc01089510036025c2c39241021a023c09b865f0126021c0398ff91ffa156405c409380fe102c0868587233a490488e831f102a05e460b80852c9e1ebc01d908320fe028476992c71e2501ce205919d248200cc043936d206a3c4c027827f1eca1b2c009896700e5021e9208ffb207608fc819407780365c1400d924100fe1dec7fb8253010a1ed484f87b722c2102c8168243205101ce8d4834309d5015604287b5213e1edc8b084a3032a045a022d57d28cd006e00d804500aa3a14054802f25ee006c0228055020a3a12022c055003601149138e86808b01cc97c804500360154201807300ba1a1caa18e8a80e7011400d80210cbe015403980a9012501ce7268a751d1d015600d80551f8501c6b2c93bf00b3110c77c4055808a006c7df803100560154201805d0bce09949a2820b0b2a0b6cab784451df1015602a82591fa90156201802b2cb222ec77b40459f9e006e00d8059244e011474d401b804200c40788021008a0174805805900ee025c782844500aa35bc12b803112a204340ef8569010a00a420087b722de021c0e59009107e01c40bc801b00e5021e0868585006244740f2818f04fe01cca41808680ef4014022c077008a00c402c92270042052c089865e82970164913807700ba023caf182a680ef01640228076825b1ef42378b7280ef489c754404580620084078804500ee0174096413784a6095c7fe407780b20114222805d244e01da022c0590062008404b804501e306c432f40d9866a0362022c6071e2201742c2803112a2330c3db916f008a09c4146828b053a0a6c6c0902d074e08a4a9d8599080203c42df86ed22e9011666187af20fe17b402e8585049e023c7fb833d008a447441f81790d063d8c0059514808b40b466187af0b3240ac022914b02ce3d8a099c25707e5016602c92f9020a016609b9007026e3a6c09b8f0500b204dc0a58133201a4c6c08687af0f624974018908310b2073c84a940100765422099c133029704dc7828021026e017402c8097201625442c3844504ae35bc0f5931b223a))) (q (ReplayFast.packedGroup 6 0x3d60b1804d01ea040c77a4163809a018c034804d00ba018c2028059004e07fa065c6630195050e22184411fd5042e9ae87b110b2555a07ac04d00c610147e892ff1d0d01a67ea96ff1de1018632d87152a0a160431195a917a214642c785a4809b01a4026806104da10e401a90b929c6033692e82b103390186026825f00c601a402680cd00c203d407f8035080a042c0da95350b2a216c10587ab2b29042ea3f80cf2c023cb207ac25f01ea3ba41718ee68207018c22282f481eb10e40b5940a819b01a402683f724720184066805d02223c646838efd01fe05449578f1b0ad60a6433c40cd80c2018c034804d09ba10e406680f505ba3c6207ac44d1e31033622196011e2d01860318069009a48e408880ff01e901360348063080a0134081801100ba033c0858061019a050c775953510b21ec49ae81551e05050e2028011019a017406780272ade55a42ca885910be016c3d8885304a24d74a828143029e3bb476e8727043d050e2b0818a819b01747738f2f2ad221643d8935d02aa3fea030c05d004e101436182510f360fb41f785952a0a01840d780cd27810186ab4885900c203d2085c405002201740678437004e115ca14885908de1ec4294935c809b01a403184050206004402e804d1e32101421b84dd2ad221642ba9650816310dc02e84dd0af2594442c95691e3101362028011086e13741f38445007a47bc8f3810b016215d40268111081a06b4567410b880a1114008843709ba15e4b288c2c8207394c0818063007a11140a18eae8207042c03196bd020651fc72e410babfe018a081d6ff00c501a6a3f816300d2018c202818902060684b0f8f2e820710140d081031e66042c3f08eea82174cfc0b2810a8207009c20281b31dd6159c08141b3815a4bc4860885b2c5a3cd41e083d10afe3b640c7c16527bd0626031966f02c7018c0349591004e058c0c482f51e560256ab78595006a43142f380948313564417a8f2882c75644b004069a8fe01a203cc1112ad221643d895a680d3018c03480792df610140088f2b088a47bc0b140cd819a2c4203cc06900c63b0c343824080d3110c0348063004e10141ef818f00f2004416995692ade165c2cd885910be016ca1487b1114e4d740d993eb284e058423884f709e6207c2ef825b0ff21fdc41987e30ff61ad435b82ef05e20bcc29181890c6a5c3413e41b3880a55a442c87b126ba110c01394290366522c77f41b3819a03d20c7c06300d2063c0d0c4430481063e72b8ec1007a110c0a1d2d323de028a034c0632d7a1a1cb00406380d2018c705406980c63f0c031814300d2056621a91d904c65c82034c14300c601a477a815900c601a47f38ef5088a050c21a8d05174e215c138908323b2098c8e9824723ce1b7485d8427085a05e47a380b703b62f6446e8fe28287018c0a18ef1088a063c743414380c601640a181a125f63f520d0ce870b5e2d820c7cb61076e2e9a0a1c06300d23f42031c063028638720bbc5612e3a0004552414380c601a4714814328fe0fdc9228595219e044401b8cb91bae38540bb96c922d237a409c817b2a62554c2008e310ad658ec1da91c482ef38bc0888dd71c2a32e401b8e2d0bb254c4242840102a25004b3d885910c209448a387ef29c659b49fd8de906ce155c0bd81bc828751fc03480631c52050c0888dd71b825314aae94668287050c97d8e2c82870fdca9b8e2f0bb2569465c8dc11bd200a40a1932d2af61edc2ab9161090a4fea084c2590c51018ea3f806281ab043c214406380c601a406a8f05088a401c21c92390222042409dc2891ead042607f817b271e04ec05e87bd0f82014c3ed87ed0d4a046c0dc834b1fd903561fb80d5219e49142ca810903664e34867811125f61f1c7b44109822254c42008485006e042478c8d070bb25004b3d885904a2451ca71820127f615d478a4109aa621004242803d27ae05dc81e8575269a1f1c7b540d59e264a1c0c74063a8fe018a049c7150cb6024a031c0631d3604247f98f0f088a0352084c0631d3604240ef926082c74b4c99d414dab7e495a05cd52d2089018e03483f7029a058c03181b300c602e478c844316c2096477e40b99ca6018e03181a101724bec82040b989ba15d48e181390171068697d8eae80c7018c26e8575238604e4b80926080c73ac467485d9174e3414138885900c6451c241857527f5058e755959102c5031e92b80c724b506160c895c2829b01a41fb80cf030a06840a681bf1e321764a6d81c510b24df408841c5890a341ca9b8583038a3b4a0dfc0cf07ee06fc81e85d9243a1004a6d81c72cfe04420e3cd8d090a54dc2c18f67038b4fec450837b265906fe01e81bf2e3a04420dfd537037e008c218921d0802593412c931c829b06140a681b3a5f63c5a0a6c1a1030a00f40d9814d2a6e4bec5a68f68837f2d347b541b3a5f640ea0d0c1850342394c01e8eb119d23ab42ec971d02221214a9b85831cce2f643de914727f506860978eae829b05340884185819e3aac0b1c12f206a2d8412c8ff881ab536c42c87b102c501a603480d51c15048601c835524e2127c1fd40d580d203547e1812102b23bc2090c0d500d23bc47eb845b1e8625a47ea84d7081234145d38263056a2164138915f001e1f6c1238139024103560348ef101aa3a1a0acd1f7174d05060b2927c81e3) (q (ReplayFast.packedGroup 6 0x459c0764045802e005402d804500d237240fc8db680d313bc0d28443005601a403582570bb251bc7a491850f6e1ebc453908320ce21ac9d44069802e110cb1e8dde808b1014a88940110b2210c0348443008901a68548e5a80b7005c00a805b1b82005c00a805b1bae01a43db88a703f601ae00b8e2c80b710140139511280221643d8844300b6090472b405ba8de044a022c13700b5005e02e80171c5e0254022847d0125011600a8291002e385404a84371bd201146e08dd704ee179c1338ba91c561374977816b00d5011600b8015008a385204ac0150522024c97780930282005c70a8e292b76050a049c01700fb385400a8dc1008b56ec022406bad5a4ad2034d52926b901160158118802f01a40268017008a01ac20e4069809a005c034406b87d201a602e8eb12a22394a022c069080a017478c8045206d01a60268027080a110ca88942908ee3c4a033c50924ba0b041cd930c808b518c9784017809a017400b804500d2094c0338f0280d30114013840500ba17cc8d187b110b2596403480fd2a6a3cbc2bb963b1e6901a620280272cb2017405880cf00b501161488027080a017422194012c9a069c42c82510b2a3c0438b85e704920cd427c4017809a101402e8017008a130c033c405088a519c102885705265a72022c027080a0174b2c96fb1e55005e01384052a225934129840525fe3bfa00ac069002e011400a8439051100560358015009a018c70a8dc1022238bc0aa8100808b00540268063008a019c02e81111bae38b41528e2a80cf011400b82d500cd01161fb8063009a01a400a801700ce01f426e81112b4a37a46eb8e2f1c2a011471880ef2bc638b203ec07d1bee32ac6578de51ba6386c0748ffa80fb01f479c8df31bde373c1d180951bea05440494095868a0a946f840938cf2470431c407d8872097c03e813f0126018404a8e4501ea576a04ac13f019e0f7c04a80bd0132158420c946d0c5621fa04cd5e31c8502566ef95c91bb9024e09f80cf0126378472280f51c9205ec3f486388127024c0228e471992332c0744045827e0112049cddd1bc615845e5407d819e0f7c6e88e051c020e8c0a292d90bb2380c13c80611c0d019e033806ba8fe01a2033c01500d2013403181112b4a37a46e08dd71c2a052488d802b02f61ebc14b908320fe002c05281950235005e034804d00c6005c033806b00ba38fc53a8dda80d73904221806b1c8200b404a406babc638fa033c063002a1acc0884017802a013403180171bfe3714015969326ba1ecc860806700ba2e5c71f40679b8a37fcb49810a802f0054034804d00c60f9c00b8df71b7a374c38c9694802f51fc3598dbb02c2100c00b4045876a082200bc1011c823784b4a8e04802b019c03e84e300d2013403183e7247200540b18dbd00ba10dc70d87710b06040a00ac063009a01a4033807d07ee00542018017002201acaf18dc8802f059c271933504c2497400b94cf05020abc15880932afe01141c840939946035203ec06700d248e400a804d00fa37947fd8dbd0982374a03ec01500d201340318093080659d46dc8dc709b601f41ef947f2b96372a049c01500ce01a40268063080602646e48db9086e032c0498dcc819701746e58dc70882157c2298857109e50fc6db40998196097400884370bce5ab4a818624802b019c03483f7028e0264939801502ce13740c6818503220d0c2bc962f04ba08ec10392570d5e589c0cf950a828f019c034923900ce15e426e8069009a018c1f381631b7a017421b8e1b0e32040a04cc06700d248e40318069009a032ca3f809881971e640a28db880cf01a402680630312019c70b80cb1ff615640a392c91bc9051e5308dd2819701340338069031202b406581a11bc9032e034804d0312019c70b80cb1ffa018c26b8dd3015a0f7c0a38b3b28fe0cf470d92650fbe0192033c189019601a4026806303164b240ce8e3d1bda38fc0338dda833b06b4201815f015a067416f8dee833b1bfc0ce41ad9c8637c42ac8a611bbd062e0348189015a062c0d0c1650322469400a92828317018c201804d00c601a40c58397009a032c03180690312062c71f8ded017a05140168443015a2e5c42090c120fe216c85c8b3b08a60cf48388557023605e46b1418b8806062a0cec47709ae140c438907f1b260cf459d418baada062c22293fd01b637cc15c8df48317036c6e74189819601a402680631b8259d41bf801082c734646de40cb80d254ac065414381b637a2085c1011c81032e0268063080601746e09529019503d66f08cd31c89032eaaf8101240102666e081011c5d01a60268e0a80b3197c001404d809a018c02c806880e3333ca498fd480b301c402c805d009a018c1f38fd90cc60262038c063009a017402c814301ea01c40d38595080a009ca14846f0e2a1b7c9e54071809a017402c814301ea018c20283e70216058c03880ca82c73a340fe8e7080e31c5402e8027080a115caf88070821701741f380cb00ba050c21b85850e2a55d40858e8d1c9a1e14730410b82c604e40854163804e10142c287152caa1472065c0cb1fb1016607a804d00c6058c977805d004e1014a10846f00b250a20b1c05d009a3f5c0b180f5009a018c2028e8702223bc42bb967f0cf23f620b1c05d009a3f5c07a857909ba10dc0268063080a3a1c081d651264d) (ReplayFast.packedGroup 6 0x9547274093a9d2030202fd47f00330064049805f012a027c04795e2813f017c7eb4095802a403202fd5fd002a044402f8fc31e0a00547f683b11ad209dc04a809f0b825c5a058c1690a3d02562218277049622a445388090f8a217c14e93b52751024e002948f00ae1a1caf1406f802a3fb202bc0151d3500660028015003602bc018823d25b600649398017800a08f40188015298209740a6867f0b1e561a00ac01500ae045c00b401580de001405880090222024c00a805724823c4a049c0b100ae3bc2037c00501620024088806f086a015c3d680171a0e102c920929d1e2611bc0a996c71e2a021e18c92a280df394c02bc005016201bc00b805d248240d40438eaf088a015a043c06f002e017400280b1001204446c887ad086a102c920929d20da40d423786ad0902054cb6385e920760b0c5c88f6880df00140588009010e01fc05a806f088a1eb400b80d5019e02546c38ff9019603142ab856b0ac208a481c903318ee1cd422694831ac6024a06ac0b1000a005406f8fbe81973fe4a1680e0810f01bc2228005016200243d68017010e032c06a8797172235847a785ed23ea102c1a392a281ab032c21a806f000a02c400487ad002e35347df8d491a9e102c02092a306323f4a065c06f088a02c400b8005019e032c04a90331ff2060c1d8825529dd033e9208fd0810f1114058801700ba001404381f4819710d403580168193002408840858bfa1114450916106f6217ca15808503521162058d47f002d02569208004802f00149208016802b095c00a4087800a00240888e871d2a1e5c7574057800a00240c94017802e40dc00b8f13002e001402b8009010e3fe404a9233206902560028009015e096411e94c104ba1654a5f8a872cf6172454f4087802e015c002800927123aaa02bc017000a04446c38ff900ae3aac04382e72069021e0aa800501c209649b881f70b2a53047e84057802e04447fc800500ae3f441d880551ff2015c7e882771b0640d412a809f069a3d4200bc0172e0a001200bc01700df0444002806399ea002200bc01700c63f5c78c9041088a1e5c7ff4063802e159c00280631faa3c5ca4d827710b2217c42b87b100a645bc84193a9212a00ec000800b27d23abc0a9840b253a11bc06b80fb03564634114829e80c7005c2b3949b10b242ac8a3806306de3bf42b3949b10b2451c855836f0bb2110c42f88a70c5e215c8418005020a2e842ca93e10bf61bc437d8fbf1aba092c0649067275216c426a818110662354a894063802e159c22194a908863a1c3cb8e94802f005c0028f1903764e247584017802e015e9c48004802f110c2b394a90886159c22c8859228e42ac0028eaf298216541b08e94802b53ac3d888590ace11642088413000a00cca75815728b1001600a8017000a3872022c72700b1001600b8005088a375a002c01500c6015c0228017000a38a403795371bd238540a4955d0ad101be04a8017000a38a421880b100de37ea002c01500c6015c00b8cb9196a02c402282572a8e044406585570ab215947158e310e6a44746f48dd7000a05e445793cd1ac6021a065d4a900ad02c600a806300ae011412b80171c5e375c66e938104ee173c67f40998e92016204ac01500c6011415b8056812715442a7808789ca021a02bc01700ae3702037c017197232d42b0856b1c5638c484c84dd270a0724a6e4057802e015c714801500c60a440ac40578126005c00a8063052201bc2ac8e2b089a015a037c017008a005403185f31c2a023c0374093802e02547148e2f002a018c0229531248a100470a85950125025600b8e2f1966005403180451bae075c70a4069a106041a00bc01500c601142f980690812005a043c4e7024101a6034801500c611a47294069802a018c2348069002a018c1178409008a005403185f3011e475477e827104aa4682034c01500c6021c78280692019021e00a806305220564043409384aa59ea043c01500c601140498d0510b2215c8a39083010d024e00a806308d23c62043d27b1e26582c77e406f808a0054031845910b242ac8a3806e80fb10d4035c44d04c60b7416c8134808b01147168045002a4b3470e4045808a01f4820806b081203c40a5406b802a018c022807d00d63aba00bc08f002d01f600a8063008a341442b908324f63c5a022c05d002a018c6c78291008a01f48068d97006e09bc2d492e9216e03e48e8817f2646198c38587ce80fb12d400a80632802215c841927b259a3c12022c05d002a018c0228eb100d753840a54045808a4844200801500c601ac1178025279e394a035c44308ae2af442b8253210649ec77e404dab061462022c045002a018c75194e11e19011600a8063052201740228087002a018c02e804d1d4a01a6204822f004a336a026c01529c2018a022c05d002a018c1488087002a394400a8063004601742048efb02323c3a00bc023026e4efa00ac017002a01140268e2f1c5a55c406091f71b8101366eb8045804e0134a03804d008a005c047960080b710e416e404582960056022801503f2016a022c0451bad016e0358045808a0134148801700b602dc0f08405004e110ca14940110b61eac0d385952a2211dcb088ee480b71014013844328525444aff8477252e3ca2022c07d008a110c00b8405009a5444a0088590f62016cb008e5a80b7)))) (q (q (ReplayFast.packedGroup 6 0x3fda0bbc00119d505ce0008eba82c700046d24161800235fa0acc0011af905560008fac829b00046d5414b800235ea0a4c0011b85051e0008e78828b0004734414380023af20a0c0011b5904fe0008da6826f000469d4135800238da096c00120590486000904e823700047d5411980023f8208bc0011fb5044e0008d508223000475a410b80023682083c0012099040e00090468203000475b40fd800238d207ac0011c3d03c6000900481df000480840e98002404a070c0011f25037e0008d7281b3000480b40d78002414206ac0011c71033e000904a819700047ee40c980023e0a062c0011f4d030e0008f58818300047b940bf80023dd205cc0011a4902c60008f70815700047b740a1800237aa04fc0011ec502560008f4481270004817408b800240aa042c0011d5101e6000902880e300047e7406d80023602030c0012061017e0008e3280b7000471d4057800237f2020c0011c1900ae0008e9c803700047444017800233b200ac0011e21001e0008e26800b00040048f828003001400080070be6052a002c02b00ae005c201800500020444a9e8f12800b100c00280310002001c00a801b015e043411e826b00da0104a618595132e430442d95991e26159478d4057802e00ac03c8403000a00c40158001000e17cc6c78015003602bc0868583047a09ac03694c32652081c2ca82ff079a1c0c4cb930303de1814420816702f2093483f833d1c323b4a015c02b0522015a015c00700020014015939b1de100ae0008e52802f00547828001802e01fc0028031000e17cc6c7805d00020a4400480b500be024c92e8071039e0cd42ca828f029e0c3c19c8b24800300ac00b8001000e17cc6c7805d002a40347eb84032d2a09ac81b843700c202e2015c017000200140188445000e017400a900d1fae100c088802b047a09ac057805b00824b6c81b904529861594b594017810a022c003826f0522005a049c0070002017404a408b80020014003805d010a4e6c7eb40858002001c02e8eb080e30014018800700ba0742000c00100af001c1328017800a00c4003805d24ba073c06c40018002015c02f8017010a022c02b844500e2001a045c01517c2401a00bc05f000e17cc6c7843704d6018400b8057088a5342038d2d300e102160d28015150501c642c88570f62420c894808080af015c000d56910ae420c2228007000a4974a6082710b2a028c000956e80af0014003939b00ad017e088805f00e2001c00a8005003602bc135823d006217cc6c7923108024b6c6b79467007648fc42b8b93058d01c60158007002a001400d80af04d608f401884452462100496d968b05b5017e00280c9000a017c057811080bf044400390c5000a09ac11e80412462100401892db00e2015c277808500be05ca042c445289d01c600390c500ae3aac02dc007000a08f4135805d00624b6ca6185a70b2a081c9188401216e03e401d84450be6363c21b85832652067c38182ff058e47f4305921704e205e428c812d014d010632d93da802f00542b5900e800f001c78b808b0082005c20182ce802f001c78b808b00e2001401880071ffa111402080170806115c43087ef00b640ec2b0829480b7001c0028041002e0a44004805b000e005c222845710ae420c7fe83b1087213740428f51014a09440bd94e31ed1022e00b800505220322042c277017e410200bc017000e3f5200bc04116a2005c0d280050082001c038948f0806016e22f9034802f010402d8b5100b601c400b811080e3001c757405b800e00140048f848083001c00a900a800f001c020805b00562f148b34041800e016c0388041010a454c76d4085800e59cc02d4071802a0014b3a801a80b7010400a8f048083001c222963d000e01041488257088a001400481112a8e027c00a8d6f006201fc05a87ad0052459c7a4848b091e07dc2b08401201e4034804831d107d0106003801500823f0c0158070808300146808007088a0104b1e8007002a402402d808502ee0442042c0151ade001411e8031088a02bc96d803b247e48c4200946719a2215c09c908326ca07b202dc007002a09647f64041800e111402d81112c7a0014a6080150b2a51fc03f900d0bb2021412c881c803310e427180b0800f006400382bf14ea3c52003c0190082015c00282910012005408890090116001c04f408b800a0a440048111294a21843f7885f22de158400a8fed240657741388f5702d20df2020c019002a001402b808b012600247e48f7f1a8e350c7e38eef00823efa049c0a10126005e964801681430054804408b800a10e49c3808a812700540888f051ad235b480380411fd901be0558269018500660378019012602847558fd11e2607e417b80c081270014037800900320054088808b200e001e00a8093000d028620180050012117a045c0151f8501be00c808b00de028400282690156016c0888005018610043f040a194ea3c4a037c08b0032027c02d806f02220f240028269047a02ac00a80c308023c14a9788592156451c1b6409f802a401a049c01522e1022e110805680bf15f4002810d0522340400a808b247e47f4b7781f080b715f40028017042e06448fe401989ba0064226805b00be015c00c8e531d2a111460882112926215c37b800121063acc9ee80a080bf017c02b8019013e0944049409f9c9a) (q (ReplayFast.packedGroup 6 0x6d4805401da016582c06c400180ba04b4000802300a2008401f804302fe096400e87b5213e1ebc83f9083006601fc0ba88150afa113402e804b00f21bfc26b850308de016c01e947f01660b2c38f80dd0e6a04cc6b1405b80a2008401f804f8086001a025c001013d010e0049347119d00fe019802300fe0004010805102fe05d412c803f008600743d7907f04b2012c07e81030dfe364c19e85ed28fe093c065827102a5010e40a817f00ba043400480af081612f402780430e3e041c5a08f3f290a079a01fc02302fe0964019807f000205d405880ab032a1bfc01f90a2809f137c004403f82fe000401984490046096403f88150042014403180a1007e29ac296827128fe46a4059907114e5012e5a688c104ae51fc0e6403380a22fd402884850042160c9208023000205fc12c801d0f6e45840258051006610c48cb81c10b2a168c90b95630a31012e0c48185169a04fa019c80502c6230405c40238046021403e8050804751fc01180510042012c21a8009000201740bf8033009e1d2400191d504c619041f0404f82fe1bfc04b871f0006098c0728c01190609543c44033806602aa025c435006e160c242816b1a5a492c83e851d03c6025c0e240338206066402f4023804251fc00081450202002404e814880030174096802100024474019947f00b6008c98d87b722de05fc2d7807123660182011c02100a254dc03c400180ba04b4019802128fe0144a9b805d0102008c0258587113e01fc004931b0f6a427c3d790830f6e20c48b080b300a246548f3827102f205fc2d7800123521bfc8c08603067a105c2ca83770a060e9c23781ef01f62e2c2008552809701fc00480b3012e000c37a816e804700cc0408023007a01fc010947f001202cc02895370206045c2d7804f2ab62f5411785870f5e1ecc1d390830f563444360804a81030084a3f805b8012001a027c00900fe013c08181170b5e1124aad8a6b0f6e09c4418817f000246a419e81b6809f00a407e805f00b6134c0ae86f50e4500ce0288021085e0212010c31500ba04b404780b5010e020412b802129d61ebc841907f000e027c0bd94b9057a03ca010c0870102023c05a802100a2027c027800702f6512c01987af0822420c83f811f01e50206043808f016a51fc04a817b027a0202047c31500ba04b401084e9016a51fc043805d01c6055c0388b5300c245440bc8007011e516a071c0210246014205ac08700a2490405a831501c601e205ac05124820084043807f28fe02d402e8071025a01b40ac819b06e615ec24b81372bd231da043c087034a02120a5c0070f8e027a043c02100a2102c0ac808500da10d4043413789d2065a08fc2712356047a091c44d06b601e2071c0e3013d020646484110065013e09c813d015610c49bb403f8892013ca2d80a080430c54091802100ba014401f80fd024200a40a7803d01fe4c0404084010f6e1ecc8b087ab00964874081817f04b21bfc0e7403f824600840c18449029e00cea2d8006804300fc0918051248203140ae805d0236102c0198020807f048c028814f081600cc02e8137007e0484010d31b0f6e1ed48b0909f02fe096437f8020807f017409690810aba134c0c1844902c2052c014931b1a4211e423992d50f5e003401f86f1109e535c29c85db059904de028924100f1048e0eb8123026e01240d2c1c900a104de0a381010dfa0442091c00703ae0144042929d08de048c18a807901164e5c0059289013d048e0ec8051253a1224240840b024604dc69c85e927224a8a091c05d025a0144244848100ba05fc0d287490006076c091808a83b72544028843520da168c0c085e909da0ab432091b4834b08942c48097034907669c4805083af014492081d72a6206bc200800702fe06b444f91e70f7e1eac0ec81db03bb06640be41db8f8e01420ecd4c71e71075e920814702920404012955d064106be920803729c64e4c9d3419b862a01e45a980608247048c0384027804e01d2028c05d00a1054e4598a6a826705e4899405180a203c2098d0df018602760cc817e80a304b40288cfd013902ee9d381ad03360f640ce8a78813b51fc0384075880e0c82028c051000d01ae0b4809c80a303c4035947f025a002418a91670f6e1ebc8b0916f210601c40b0814b04ae1664853822d0266104c2ed85dd08f611d4a65866b00a209d4139882080d751fc04280bb025a002403580c508ee04c40bf40738b2a01d2035c02f001206bc038807902b201b40a9817f04aa0ec413191d500d601cc146828b057658fcaf48206835f01e404584d30aba166411340bb810a00bc2f6826323aa47d4a7180bb25a106b60d681ae83a3066404a41078dee1bfc08341cf8b9e180a0dbc117036e041a0e6c0090081072e00480fc839351fc68541c7a6ea03220e2c4fd0b6a503206ec2d701b901460bf83b100a101a64288068834f069c9d441ad82f606b201cc0390b5207420d1c1a30f7a4f4a0dfc00901e906f653080a08377095493741b581b60302034c44b00d106960d2828681bb00e406e41b3a94205fa0d7c3a302f906b60c180b08357009c20388468353095490195c72c95069e0bd809e834314241a18012800300043bd419d800216da0cac0012b1d064e0008e62831b0004a34418b800241520c4c001197d06160008d26830300046d1417f8002) (ReplayFast.packedGroup 6 0xe40a1803f004215d4080801b001d00fe03382650bce1c5c38796ad0d164444acd844e8043142413284370042022201cc50924ba0e6c9868265086e1c542c08127004305b4010400f802200c40078100806300c48628035000200e405681b08073497413880010016033c225803900be00f405187bf0f564b3407793a1018900e686280a900a900c601a80010062523c0d8403184de00d4a71927d02d6431421d80cd016d0086888849d222252ac026401d8cfe17bcac3401b8f8222043e188a708961c9c2b18183215a111a009c7270071003e0c180610896517400d9309014900362ec84468017010c006800b003a003c943952b2015003e1f3801d001600340bf80ad00c2112ca958269259242e40238021032606540608421024210040c380bd246204d401e803e801b007400580ad250e4b2485c842104d217cc1ee400b862a0034030800f0016011a007c00f013d003600781ad032a0184225800d1e724b0c3ee87df0f82004c8f380568027003c00e806109de4e6c905811b00b60382006c00f035a065400e806109de003405892c30fba1f7c3e0823501fa4e6c905812100b603a2006c00f003a13bc00681712765003637e855d001e007427781bd04be00340b8915e801f00740079389000e00c4030800f003a0c5401e805d089601b40098401298e1e9c841804e802701b414883f71a3e41b4244801280630074007938902fe0c54030806500621764039808a80cb0074000825f22be4b3c032400f82fe0c5400e800f00ee4e6c805804702424e94200806e80ef05fc007804702fe0c540078031000249f4284812b00cb113c1764031826a1bf4090400d801a03d2007c6ff00c2176406880f0801b1bf4074400b80160034225800f001500a613b927b27524cdc05080090745002e26b85d90896068c032800b0fbe5a7a00ec03102fe0074014807080e752340828870805304b40308077062900760bf806100020024039807d04ee00c409a802924f604843de8ba9228e210c0608165006a01fc12886dd01360074210926d268a581a03fd26f00c100c6000803080fb01cc004817f00c2112c03d81cd1faa00a40af803d0876032c26981d1176e028c3de82670dba074c7e1407382fe01c400480612c16225c841927b000d003e00792b8802710d402e840f0b46004a025c40f0491011e096804300960004277927d02e209bc86280350bce474c284805503620a0415481292652007c17e804680ab4e6c02a406382960c52027c15b0145012e01480438022021201fc249023a09c494d40338012006c0d581488053010c0388033000215f401480ad007e4314060403f8afa02b40008029006600fc0218ca100c205fc85c841b083e0a8c21080350dfe17640c28073018d00ce01f8043194205fc06d8401047256ea014c0ad03220594019865100524e7c6b140438522002401f83c7000d00fe0788011007e0214943804300c205fc0dd8070808715f40008011008605cc0a6814103164bb497492110b5249f48629323093e039c3e781c30a9e1d9404b404380220214021804b25da01c2025d2871fa9010e021829124de094436e8969025900fe02780f0807300f413b8632806702b41e8818e806300d40d8402982ca50f41cf401384ba59941a380ea802300cc009803900221ef43d8802901da0382014d28d0023004c03080110052425401d803f02b2001c03680310106007c0d0812c807f01840098033034e0c52009c0010126004c0198314802700fc1fb807122ce1ebc841844b00224974284827105060cf405194e70076001c036809f0062004c00f403f807203c48b387b722c204b40bf82592c9500460088001006600fc3d79083009603fc0aa927b0191012e01c8011007e1ebc841804b0f661eac01e80292739012e028927b1f8500fe00880332346459c0e34011802200e40784011807a0004019840700224c040aa844b25a600fa01cc0630096000401c4063825e012e0968061009600a40d9404b809601e202ec4812b35012e01983152482001c01e955d260100ce0308033009605fc014812d0bb2231ca508595248e01e2019c03300974b4c02e403380ba0004019803d0096062c06c967510960462025c271006600a413b83f70096018cb8a900a80c7112cb3a825d16b2496c2f88427084210b42f78063036603ba031c0df0b06444428d93f502720d24061907128b615440c6404b889600cc024802900fe3f540598fc3009642a42cc84070b06210ca4e923a80bb00cc030844b232a1ef43d8805d025a04240bf40618002024a028c05101b1017602e80930066112c8ca87bd0f6200a459a817e80b70f7c032404b8052101c97f8fe50b5e44b201fc4070052465454487bd0f62210cb57935c806700cc003806301e100ce003800905220fdc0578033021a00fc025823d25161004931807900da027c91f88b0809759d402592430021012e08680af2446012c1358031047a498ca6193290c1a0f34a56404b821a0a441fb80af08960f9c028802904d600c411e9263216e00eca6180f9265216542d382ff079a0fbc27694ad058e2104302827121060ab4053844f02f215f48fe403fa4621004008823d0b060434057844b005209ac0189263246a081c01d85950b4e067c1f791fd058e21040bc82710cb900ce1f380510125008e00480d48043))) (q (ReplayFast.packedGroup 5 0xf7c20c80ab0306060408580430a4a01ec0098421002e045c0048139011a02448fa925b299e4b9c092812904e22a1400f93b900761ef440f852f0a4e29f453f9363095203dc07f805f094a5532004c00b000a010c00180c5002e045c01693b30011005e0058001019e006c0bf40138016001400180c50002033c021817f0036045c0169387001301d402f4005801e0024021843900060004009802f004605542ec817f004e05a4a71835d04a2001400b801d033a1bb42c080188047060c009800f00120f7c0218449000205fc011948f02320ec412a93bb04e2574405f92750831008e0bf80430026003c00483df0892176420c801b291e10e4ae780948037003c1d8801a8027003c00483df008610e400184490002004c01180d500ae176420c82890141008e004802d00060004011807502a9008e011800f0bb205fc00480430872000c144802787be112429281ad1e720c1496c4023804e0022009c0430006149400780010be602dc01180350085002600180430a4a00240098049016e00a404e806b018500a600780010be600dc011c0990175004e0048003001e004c02880e11f8609dca2e87c322de480c0bf400980860024009948f01e9004e92080068013009402184390006149400483212a7e10043de95310fb64dcc09d400981c205fc0d781dd1e71000e0218009001a004c0018071219e04c2001c04300120034009803d0006003c00083df004204649d880948043010c91c800c8027489c91c8040801b002c03c40098522003c2f985250002000c0048045001e0a4483388a90f8a00a2004c0010522000c011809d017d000e0218525001e00042f98165004200ac0048661001a000c959800f0002002c009402ba592010a006c02b1942003c22485f30016073408b8fd9007a10e42c193f52aea11fc24386ed001a45749b295c2801b003c00081190bb2044c3de87c3228e229c2ff800d04a209c4025402b8a4a003c00085f3001600ac330800300623f0ca9b81168063002c0158009001e00040188013819e017c2ec801280630594959402ba1be10ac07740218a4a010c3a4800f000217cc9648058803b003cb048069112d006e12a8017801e514c03488028023517413b801a801f04b4000800b002200c4088817325f600ac0078033006200440058111001e00040bb801702e6112c00e803f086e160caba8145017a142492e839b011204e42f3826503aa0cf4138933905620abc08781ef02f24a6200ec58324ba14241cd82650d0a03e42d0801d265e0454111816705620abcb38400f80024974007964701f1003e0188011028e002c088800102e64974138801702ee) (q (ReplayFast.packedGroup 3 0x2600280610376003a001c439252a018418a800b02fd000600180010012035a005c00504ee06a40074009800a09dc00482910006003c0e580fd02fa490407481a91ff500260028003001e3fec0dd80030002035a002c0710012010c0068315000a001e0789241035e018a002c00d008610e40029387000d00260108070800b003c85492592741000e0058005001203bc00180c50306003c021817f02a200449c4805f004a03fc190953f08021ef43e08d1f20da451c02987ed08de16540dc80d306c60d7c3014011801e000400580cf0a4a17cc08b801100b100260218035000a002c0078001019e17642248003018a) (ReplayFast.packedGroup 0 0xa800d008605fc0018001000a0a4400480072c2606fa003c003000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39093 : (runProg 6 (evenMask 217) (s39093,get4 s39093 0) p39093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h38 h52 h56 h71 h74 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,(R (R (R Z7704 u35 35) u94 94) u99 99),(R u1 Z3 1)⟩,⟨(R u82 Z927 82),Z4560,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1818,(R Z5504 u56 56),Z1818,Z1818⟩,⟨(R Z2778 u38 38),Z6788,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3754,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2145 108),(R Z5847 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2940 121),Z6944,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z577 10),(R (R Z4035 u8 8) u56 56),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1383 91),Z4911,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u38 38),(R Z6130 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3179,(R (R Z7125 u71 71) u94 94),Z3179,Z3179⟩⟩,⟨⟨Z732,Z4292,Z732,Z732⟩,⟨(R u27 Z1558 27),(R Z5187 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2473 108),(R (R (R Z6572 u35 35) u99 99) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3306,(R (R Z7425 u35 35) u99 99),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z7758,Z35⟩,⟨(R u91 Z979 91),Z4624,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1892 101),(R Z5639 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2802,Z6842,Z2802,Z2802⟩⟩,⟨⟨(R Z322 u8 8),Z3817,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4809 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),Z5954,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2974 121),Z6996,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z643,Z4100,Z643,Z643⟩,⟨(R u27 Z1402 27),Z5061,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2380,(R (R Z6258 u35 35) u99 99),Z2380,Z2380⟩,⟨(R Z3209 u94 94),(R (R Z7149 u71 71) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z775 u71 71),Z4360,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1596 91),Z5282,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2574 82),(R Z6606 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3337,(R (R Z7458 u35 35) u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R (R Z7794 u35 35) u99 99),(R u1 Z100 1)⟩,⟨Z1032,Z4684,Z1032,Z1032⟩,⟨(R u37 Z1960 37),Z5735,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2842,Z6872,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1245,(R Z4849 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2268 108),Z6006,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7024,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z675,Z4164,Z675,Z675⟩,⟨Z1470,Z5100,Z1470,Z1470⟩,⟨Z2414,Z6338,Z2414,Z2414⟩,⟨Z3259,Z7333,Z3259,Z3259⟩⟩,⟨⟨Z804,Z4432,Z804,Z804⟩,⟨Z1629,Z5381,Z1629,Z1629⟩,⟨(R u52 Z2650 52),(R (R Z6722 u35 35) u99 99),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3386,(R Z7640 u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z180,Z3696,Z180,Z180⟩,⟨(R u85 Z1125 85),(R Z4751 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u57 Z2070 57),Z5774,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2909 u104 104),Z6920,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3980 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4874 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6062,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3138 121),(R (R (R Z7073 u35 35) u71 71) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z691,Z4228,Z691,Z691⟩,⟨Z1512,Z5146,Z1512,Z1512⟩,⟨Z2444,(R (R (R Z6500 u35 35) u94 94) u99 99),Z2444,Z2444⟩,⟨(R Z3290 u56 56),Z7360,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z821,Z4496,Z821,Z821⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5443,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2729 101),(R Z6746 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3456,(R Z7665 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3551,(R (R Z7736 u35 35) u99 99),(R u1 Z8 1)⟩,⟨(R u82 (R Z931 u81 81) 82),(R Z4576 u56 56),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u52 Z1837 52),Z5508,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2784,Z6819,Z2784,Z2784⟩⟩,⟨⟨Z285,Z3759,Z285,Z285⟩,⟨Z1183,(R Z4785 u8 8),Z1183,Z1183⟩,⟨(R u108 Z2157 108),Z5851,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2944 121),(R Z6974 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4048 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),(R Z4975 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,(R (R Z6138 u71 71) u104 104),Z2361,Z2361⟩,⟨Z3184,(R Z7131 u71 71),Z3184,Z3184⟩⟩,⟨⟨Z747,Z4308,Z747,Z747⟩,⟨(R u27 Z1565 27),Z5199,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2485 u104 104),(R (R Z6581 u35 35) u99 99),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3310,(R Z7434 u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3594,(R (R (R Z7770 u35 35) u99 99) u104 104),(R u10 (R u1 Z40 1) 10)⟩,⟨Z989,Z4640,Z989,Z989⟩,⟨(R u101 Z1898 101),Z5677,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R (R Z6850 u35 35) u99 99),Z2806,Z2806⟩⟩,⟨⟨Z390,Z3825,Z390,Z390⟩,⟨Z1233,(R Z4826 u8 8),Z1233,Z1233⟩,⟨(R u108 Z2256 108),Z5968,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z7001 u35 35) u99 99) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,⟨(R u91 Z1422 91),Z5078,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z6270,Z2388,Z2388⟩,⟨Z3232,(R Z7160 u71 71),Z3232,Z3232⟩⟩,⟨⟨Z781,Z4380,Z781,Z781⟩,⟨Z1608,(R Z5308 u56 56),Z1608,Z1608⟩,⟨(R u82 Z2586 82),(R Z6619 u104 104),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3352,(R Z7463 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7805 u104 104),Z141⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4700,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u37 Z1973 37),(R Z5748 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2853,Z6883,Z2853,Z2853⟩⟩,⟨⟨(R u10 Z466 10),Z3875,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1249,(R Z4857 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2272 108),Z6025,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3094 108),Z7029,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z679,Z4180,Z679,Z679⟩,⟨(R Z1496 u94 94),Z5115,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2427,(R (R Z6457 u35 35) u99 99),Z2427,Z2427⟩,⟨Z3264,Z7340,Z3264,Z3264⟩⟩,⟨⟨Z808,Z4448,Z808,Z808⟩,⟨Z1640,(R Z5404 u56 56),Z1640,Z1640⟩,⟨(R u52 Z2657 52),Z6728,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3413,Z7647,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z186,Z3718,Z186,Z186⟩,⟨(R u82 Z1133 82),(R Z4761 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u121 Z2102 121),(R Z5779 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2918 57),(R Z6924 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3996 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z4888 u8 8),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u101 Z2317 101),(R (R Z6068 u35 35) u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3150 121),(R Z7079 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z706,(R Z4240 u56 56),Z706,Z706⟩,⟨Z1516,(R Z5153 u56 56),Z1516,Z1516⟩,⟨Z2451,(R (R Z6533 u35 35) u99 99),Z2451,Z2451⟩,⟨Z3294,(R (R Z7367 u35 35) u99 99),Z3294,Z3294⟩⟩,⟨⟨Z825,Z4516,Z825,Z825⟩,⟨Z1726,Z5463,Z1726,Z1726⟩,⟨(R u101 Z2738 101),(R (R Z6770 u35 35) u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3469,Z7679,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R Z7742 u104 104),(R u1 Z18 1)⟩,⟨Z936,Z4592,Z936,Z936⟩,⟨(R u37 Z1879 37),Z5587,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2793,Z6827,Z2793,Z2793⟩⟩,⟨⟨Z293,Z3783,Z293,Z293⟩,⟨Z1201,(R Z4796 u8 8),Z1201,Z1201⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z5857 u56 56),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u57 Z2948 57),Z6980,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4068,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1392 91),Z5003,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,(R Z6162 u71 71),Z2368,Z2368⟩,⟨Z3195,(R (R (R (R Z7137 u35 35) u71 71) u99 99) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z754,Z4328,Z754,Z754⟩,⟨(R u27 Z1572 27),Z5220,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),(R (R Z6592 u35 35) u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3314,(R (R Z7444 u35 35) u99 99),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3603,(R (R (R Z7775 u35 35) u99 99) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u52 Z1009 52),(R Z4657 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1936 101),Z5714,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2829 u56 56),(R (R Z6855 u35 35) u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3841,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1237,(R Z4836 u8 8),Z1237,Z1237⟩,⟨(R u108 Z2260 108),Z5990,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2982 121),(R (R Z7007 u35 35) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4132,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1426 91),Z5085,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2395,(R (R Z6313 u35 35) u99 99),Z2395,Z2395⟩,⟨Z3240,(R Z7166 u71 71),Z3240,Z3240⟩⟩,⟨⟨Z789,Z4400,Z789,Z789⟩,⟨Z1620,Z5354,Z1620,Z1620⟩,⟨(R u52 Z2595 52),Z6656,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3373,Z7474,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3666,(R Z7810 u104 104),(R Z166 u8 8)⟩,⟨Z1095,(R Z4716 u56 56),Z1095,Z1095⟩,⟨Z2016,Z5752,Z2016,Z2016⟩,⟨Z2857,(R Z6891 u71 71),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z475 10),Z3881,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1253,(R Z4862 u8 8),Z1253,Z1253⟩,⟨Z2276,Z6038,Z2276,Z2276⟩,⟨(R u57 Z3106 57),(R Z7058 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z683 10),Z4196,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1504,Z5125,Z1504,Z1504⟩,⟨Z2432,(R Z6464 u104 104),Z2432,Z2432⟩,⟨Z3270,(R (R Z7345 u94 94) u104 104),Z3270,Z3270⟩⟩,⟨⟨Z813,Z4464,Z813,Z813⟩,⟨Z1652,(R Z5412 u56 56),Z1652,Z1652⟩,⟨(R u52 Z2667 52),(R Z6733 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3432,(R (R Z7654 u35 35) u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z190,Z3742,Z190,Z190⟩,⟨Z1148,(R Z4766 u8 8),Z1148,Z1148⟩,⟨Z2122,(R Z5784 u56 56),Z2122,Z2122⟩,⟨(R u121 Z2932 121),Z6934,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4012 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1375 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2332,Z6082,Z2332,Z2332⟩,⟨Z3166,(R (R (R Z7109 u35 35) u71 71) u99 99),Z3166,Z3166⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4256,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1520,Z5163,Z1520,Z1520⟩,⟨(R Z2460 u44 44),(R Z6538 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3298,(R Z7372 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z829,Z4532,Z829,Z829⟩,⟨Z1736,Z5481,Z1736,Z1736⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6776,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3477,(R Z7694 u94 94),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R Z7747 u104 104),(R u65 Z25 65)⟩,⟨(R u27 Z954 27),(R Z4608 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5607,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2797,(R Z6836 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R Z297 u69 69),Z3811,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1212,(R Z4801 u8 8),Z1212,Z1212⟩,⟨Z2209,(R Z5869 u56 56),Z2209,Z2209⟩,⟨(R u57 Z2952 57),(R Z6990 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z634,Z4084,Z634,Z634⟩,⟨(R u27 Z1398 27),(R Z5038 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2376,(R Z6250 u94 94),Z2376,Z2376⟩,⟨Z3205,(R (R (R Z7143 u35 35) u71 71) u99 99),Z3205,Z3205⟩⟩,⟨⟨(R Z771 u71 71),Z4348,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1586 91),(R Z5254 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2553 52),(R (R Z6597 u35 35) u99 99),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3319,Z7451,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3616,(R (R Z7786 u35 35) u99 99),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1021,Z4668,Z1021,Z1021⟩,⟨(R u101 Z1940 101),Z5722,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2837,(R Z6861 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R Z405 u104 104),Z3860,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1241,(R (R Z4845 u8 8) u56 56),Z1241,Z1241⟩,⟨(R u108 Z2264 108),(R (R Z5996 u35 35) u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7013 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,⟨(R u91 Z1430 91),Z5092,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,(R Z6318 u104 104),Z2404,Z2404⟩,⟨Z3247,(R (R Z7298 u35 35) u99 99),Z3247,Z3247⟩⟩,⟨⟨(R Z798 u8 8),Z4416,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1625,Z5376,Z1625,Z1625⟩,⟨(R (R Z2644 u99 99) u116 116),Z6715,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3380,Z7482,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z174,Z3690,Z7836,Z174⟩,⟨Z1115,Z4732,Z1115,Z1115⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5770 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2894,(R Z6896 u71 71),Z2894,Z2894⟩⟩,⟨⟨(R u10 Z482 10),Z3886,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4866 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2287 37),(R Z6057 u94 94),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3118 57),(R Z7066 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z687,Z4212,Z687,Z687⟩,⟨Z1508,Z5136,Z1508,Z1508⟩,⟨Z2437,(R Z6494 u94 94),Z2437,Z2437⟩,⟨Z3277,(R Z7354 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z817,Z4480,Z817,Z817⟩,⟨(R Z1656 u94 94),Z5431,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u37 Z2703 37),(R (R Z6740 u71 71) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3441,(R (R Z7659 u35 35) u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3747,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1167,(R Z4773 u8 8),Z1167,Z1167⟩,⟨(R u10 Z2136 10),(R Z5798 u56 56),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2936 121),(R Z6938 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z560,(R Z4024 u8 8),Z560,Z560⟩,⟨(R u91 Z1379 91),(R Z4901 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,(R Z6108 u71 71),Z2345,Z2345⟩,⟨Z3174,(R Z7116 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z724,Z4276,Z724,Z724⟩,⟨Z1525,(R Z5179 u56 56),Z1525,Z1525⟩,⟨Z2465,Z6552,Z2465,Z2465⟩,⟨Z3302,Z7383,Z3302,Z3302⟩⟩,⟨⟨(R u82 Z922 82),Z4544,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1760,Z5493,Z1760,Z1760⟩,⟨Z2771,Z6783,Z2771,Z2771⟩,⟨Z3530,(R (R (R Z7699 u35 35) u94 94) u99 99),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R Z7720 u94 94),(R u1 Z4 1)⟩,⟨(R u82 Z928 82),Z4564,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u52 Z1830 52),(R Z5505 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6790,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3756,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1176 85),(R Z4781 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2148,(R Z5848 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2941 121),(R Z6971 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4036 u8 8) u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1384 91),(R Z4917 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),(R (R (R Z6133 u35 35) u71 71) u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3180,(R (R Z7126 u71 71) u94 94),Z3180,Z3180⟩⟩,⟨⟨Z733,Z4296,Z733,Z733⟩,⟨(R u27 Z1559 27),(R Z5188 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2474 108),(R (R Z6577 u35 35) u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3307,(R Z7426 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7760,(R u1 Z36 1)⟩,⟨(R u91 Z980 91),Z4628,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),(R Z5659 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2803,Z6843,Z2803,Z2803⟩⟩,⟨⟨(R Z323 u8 8),Z3818,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1229,(R Z4816 u8 8),Z1229,Z1229⟩,⟨(R u108 Z2253 108),Z5956,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2975 121),Z6998,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z645,Z4104,Z645,Z645⟩,⟨(R u27 Z1403 27),(R Z5069 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2381,(R (R Z6260 u35 35) u99 99),Z2381,Z2381⟩,⟨(R Z3210 u94 94),(R (R Z7150 u71 71) u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z776 u71 71),Z4364,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1597 91),(R Z5294 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2577 82),(R Z6608 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3339,(R (R Z7459 u35 35) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R (R Z7795 u35 35) u99 99),(R u65 Z116 65)⟩,⟨(R Z1040 u116 116),Z4688,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1961 37),Z5736,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2849,Z6875,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1246,(R Z4852 u8 8),Z1246,Z1246⟩,⟨(R u108 Z2269 108),Z6010,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3052,Z7025,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z676 10),Z4168,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1487 85),Z5105,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2416,Z6453,Z2416,Z2416⟩,⟨Z3260,(R (R Z7334 u35 35) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z805,Z4436,Z805,Z805⟩,⟨Z1630,(R Z5399 u56 56),Z1630,Z1630⟩,⟨(R u52 Z2651 52),(R Z6723 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3388,(R (R Z7643 u35 35) u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z181,Z3713,Z181,Z181⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4752 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u121 Z2093 121),(R Z5775 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6921 u94 94),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z522 27),(R Z3984 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,(R (R Z4885 u8 8) u56 56),Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6063,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3142 121),(R (R Z7074 u71 71) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z695,Z4232,Z695,Z695⟩,⟨Z1513,Z5147,Z1513,Z1513⟩,⟨Z2445,(R Z6512 u94 94),Z2445,Z2445⟩,⟨Z3291,(R (R (R Z7362 u35 35) u99 99) u104 104),Z3291,Z3291⟩⟩,⟨⟨Z822,(R Z4500 u56 56),Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5460 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),(R Z6747 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3460,Z7673,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R (R Z7738 u35 35) u99 99),(R u1 Z9 1)⟩,⟨(R u82 (R Z932 u81 81) 82),Z4580,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u108 Z1859 108),(R Z5528 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2790,(R (R Z6820 u35 35) u99 99),Z2790,Z2790⟩⟩,⟨⟨Z287,Z3760,Z287,Z287⟩,⟨(R u85 Z1187 85),(R Z4787 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2160,Z5852,Z2160,Z2160⟩,⟨(R u121 Z2945 121),Z6976,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z608,Z4052,Z608,Z608⟩,⟨(R u91 Z1389 91),Z4980,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2362,(R Z6146 u71 71),Z2362,Z2362⟩,⟨Z3186,(R Z7132 u71 71),Z3186,Z3186⟩⟩,⟨⟨Z749,Z4312,Z749,Z749⟩,⟨(R u27 Z1566 27),Z5214,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),(R (R Z6582 u35 35) u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3311,(R (R (R Z7435 u35 35) u94 94) u99 99),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R (R (R Z7771 u35 35) u99 99) u104 104),(R u1 Z42 1)⟩,⟨(R u52 Z999 52),Z4648,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1899 101),(R Z5689 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,(R (R Z6851 u35 35) u99 99),Z2821,Z2821⟩⟩,⟨⟨Z391,Z3830,Z391,Z391⟩,⟨Z1234,(R Z4827 u8 8),Z1234,Z1234⟩,⟨(R u108 Z2257 108),(R Z5985 u94 94),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2979 121),(R (R Z7003 u35 35) u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z654,Z4120,Z654,Z654⟩,⟨(R u91 Z1423 91),Z5082,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,Z6282,Z2389,Z2389⟩,⟨Z3233,(R Z7161 u71 71),Z3233,Z3233⟩⟩,⟨⟨Z783,Z4384,Z783,Z783⟩,⟨Z1616,(R Z5309 u56 56),Z1616,Z1616⟩,⟨(R u82 Z2587 82),(R Z6622 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3353,(R Z7465 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3641,(R Z7806 u104 104),(R Z162 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4704,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1974 37),(R Z5749 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2854,(R Z6886 u71 71),Z2854,Z2854⟩⟩,⟨⟨(R u10 Z471 10),Z3876,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1250,(R Z4858 u8 8),Z1250,Z1250⟩,⟨(R u108 Z2273 108),Z6027,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3097 108),Z7030,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z680,Z4184,Z680,Z680⟩,⟨Z1501,Z5116,Z1501,Z1501⟩,⟨Z2429,(R (R Z6458 u35 35) u99 99),Z2429,Z2429⟩,⟨Z3265,Z7341,Z3265,Z3265⟩⟩,⟨⟨Z809,Z4452,Z809,Z809⟩,⟨Z1642,Z5405,Z1642,Z1642⟩,⟨(R u52 Z2661 52),Z6729,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3415,Z7649,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z187,Z3719,Z187,Z187⟩,⟨(R u82 Z1134 82),(R Z4762 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u121 Z2106 121),Z5780,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),Z6926,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4000 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1363 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2320 101),(R Z6070 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3155,(R Z7080 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z712,Z4244,Z712,Z712⟩,⟨Z1517,Z5154,Z1517,Z1517⟩,⟨Z2455,(R (R Z6534 u35 35) u99 99),Z2455,Z2455⟩,⟨Z3295,(R (R Z7368 u35 35) u99 99),Z3295,Z3295⟩⟩,⟨⟨Z826,Z4520,Z826,Z826⟩,⟨(R Z1733 u38 38),(R Z5469 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 Z2740 101),(R Z6771 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3470,Z7680,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R Z7743 u104 104),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4596,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z5599,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2794,(R Z6829 u94 94),Z2794,Z2794⟩⟩,⟨⟨(R Z294 u69 69),Z3794,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1202,(R Z4797 u8 8),Z1202,Z1202⟩,⟨(R (R Z2195 u35 35) u44 44),(R Z5858 u56 56),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u57 Z2949 57),(R Z6982 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4072,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1393 91),(R Z5008 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2369,(R Z6166 u71 71),Z2369,Z2369⟩,⟨Z3196,(R (R (R Z7139 u35 35) u71 71) u99 99),Z3196,Z3196⟩⟩,⟨⟨Z757,Z4332,Z757,Z757⟩,⟨(R u91 Z1580 91),Z5221,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2537 u81 81),(R (R Z6593 u35 35) u99 99),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3315,(R Z7445 u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R (R Z7782 u35 35) u99 99),(R u65 Z65 65)⟩,⟨(R Z1010 u18 18),(R Z4659 u56 56),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1937 101),Z5715,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2830 u56 56),(R Z6857 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3854,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1238,(R Z4838 u8 8),Z1238,Z1238⟩,⟨(R u108 Z2261 108),(R (R Z5993 u35 35) u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7008 u35 35) u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4136,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1427 91),Z5089,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2398,(R (R Z6314 u35 35) u99 99),Z2398,Z2398⟩,⟨Z3241,(R Z7170 u71 71),Z3241,Z3241⟩⟩,⟨⟨Z790,Z4404,Z790,Z790⟩,⟨Z1621,Z5366,Z1621,Z1621⟩,⟨Z2633,Z6662,Z2633,Z2633⟩,⟨Z3375,Z7477,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3668,(R Z7811 u104 104),(R Z167 u8 8)⟩,⟨Z1109,(R Z4720 u56 56),Z1109,Z1109⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5757 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2858,(R (R (R Z6892 u35 35) u71 71) u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u10 Z478 10),Z3882,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1254,(R Z4863 u8 8),Z1254,Z1254⟩,⟨(R u37 Z2278 37),Z6040,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3112 57),(R (R (R Z7059 u35 35) u71 71) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z684 10),Z4200,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1505,Z5127,Z1505,Z1505⟩,⟨Z2433,Z6473,Z2433,Z2433⟩,⟨Z3271,(R Z7347 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z814,Z4468,Z814,Z814⟩,⟨(R Z1653 u94 94),(R Z5413 u56 56),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z6737 u71 71) u94 94),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3433,(R (R Z7655 u35 35) u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z191,Z3743,Z191,Z191⟩,⟨Z1154,(R Z4767 u8 8),Z1154,Z1154⟩,⟨(R u10 Z2124 10),(R Z5785 u56 56),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2933 121),(R Z6935 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4015 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1376 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2336,Z6084,Z2336,Z2336⟩,⟨Z3169,(R (R Z7110 u71 71) u104 104),Z3169,Z3169⟩⟩,⟨⟨(R Z721 u94 94),Z4260,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1521,(R Z5168 u56 56),Z1521,Z1521⟩,⟨(R Z2461 u44 44),(R Z6540 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3299,(R Z7374 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4536,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R Z1737 u38 38),(R Z5484 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,Z6777,Z2753,Z2753⟩,⟨Z3483,(R Z7695 u94 94),Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,Z7754,(R u65 Z27 65)⟩,⟨(R u91 Z967 91),Z4612,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1889 101),(R Z5613 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2798,(R Z6837 u94 94),Z2798,Z2798⟩⟩,⟨⟨(R Z298 u69 69),Z3813,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4802 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2222 u99 99),(R Z5870 u56 56),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z2953 57),(R (R Z6992 u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,Z4088,Z639,Z639⟩,⟨(R u27 Z1399 27),(R Z5047 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2377,(R Z6252 u94 94),Z2377,Z2377⟩,⟨(R Z3206 u94 94),(R (R (R Z7144 u35 35) u71 71) u99 99),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z772 u71 71),Z4352,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1590 91),Z5261,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2555 52),(R (R Z6598 u35 35) u99 99),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3321,(R (R (R Z7453 u35 35) u99 99) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R (R Z7788 u35 35) u99 99),Z88⟩,⟨(R u82 Z1026 82),Z4672,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1941 101),Z5724,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2839,(R Z6862 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨Z1242,(R Z4846 u8 8),Z1242,Z1242⟩,⟨(R u108 Z2265 108),(R Z5997 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7014 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4152,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1446,Z5093,Z1446,Z1446⟩,⟨Z2406,(R Z6320 u104 104),Z2406,Z2406⟩,⟨Z3251,(R Z7299 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R Z799 u8 8),Z4420,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1626,Z5377,Z1626,Z1626⟩,⟨(R (R Z2645 u99 99) u116 116),Z6716,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3382,Z7488,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z175,Z3691,Z7848,Z175⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4733 u8 8),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5771,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2900,(R Z6898 u71 71),Z2900,Z2900⟩⟩,⟨⟨(R u10 Z484 10),Z3888,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4867 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6058 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3132 121),(R Z7070 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4216,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1509,Z5138,Z1509,Z1509⟩,⟨Z2438,(R Z6496 u94 94),Z2438,Z2438⟩,⟨Z3280,Z7356,Z3280,Z3280⟩⟩,⟨⟨Z818,Z4484,Z818,Z818⟩,⟨Z1657,Z5432,Z1657,Z1657⟩,⟨(R u37 Z2706 37),(R Z6742 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3443,(R Z7661 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3749,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1168,(R Z4774 u8 8),Z1168,Z1168⟩,⟨(R u10 Z2137 10),(R Z5819 u56 56),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2937 121),Z6940,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z565,(R Z4028 u8 8),Z565,Z565⟩,⟨(R u91 Z1380 91),(R Z4902 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,(R Z6122 u71 71),Z2348,Z2348⟩,⟨Z3175,(R (R Z7118 u71 71) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z726,Z4280,Z726,Z726⟩,⟨Z1526,Z5180,Z1526,Z1526⟩,⟨(R u108 Z2467 108),(R (R (R Z6569 u35 35) u99 99) u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3303,Z7387,Z3303,Z3303⟩⟩,⟨⟨(R u82 Z924 82),Z4548,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1761,(R Z5495 u56 56),Z1761,Z1761⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6784 u35 35) u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3536,(R (R (R Z7700 u35 35) u94 94) u99 99),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R (R (R Z7733 u35 35) u99 99) u104 104),(R u1 Z5 1)⟩,⟨(R u82 Z929 82),Z4568,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1831,Z5506,Z1831,Z1831⟩,⟨Z2780,Z6791,Z2780,Z2780⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3757,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),(R Z4783 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2154 108),(R Z5849 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2942 121),Z6972,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,(R Z4040 u8 8),Z596,Z596⟩,⟨(R u91 Z1385 91),(R Z4948 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2355 u38 38),(R (R (R Z6134 u35 35) u71 71) u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3181,(R (R (R Z7128 u35 35) u71 71) u99 99),Z3181,Z3181⟩⟩,⟨⟨Z735,(R Z4300 u56 56),Z735,Z735⟩,⟨(R u27 Z1560 27),(R Z5189 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2477,(R (R Z6578 u35 35) u99 99),Z2477,Z2477⟩,⟨Z3308,Z7431,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3591,Z7761,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z982 91),Z4632,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),Z5671,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,Z6846,Z2804,Z2804⟩⟩,⟨⟨(R Z324 u8 8),Z3823,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1230,(R Z4820 u8 8),Z1230,Z1230⟩,⟨(R u108 Z2254 108),(R Z5958 u71 71),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2976 121),Z6999,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z647,(R Z4108 u56 56),Z647,Z647⟩,⟨(R u27 Z1404 27),Z5071,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,(R Z6262 u104 104),Z2382,Z2382⟩,⟨Z3211,(R (R Z7151 u71 71) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z777,Z4372,Z777,Z777⟩,⟨(R u91 Z1598 91),Z5297,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,(R Z6610 u104 104),Z2584,Z2584⟩,⟨Z3341,(R (R Z7460 u35 35) u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R (R Z7796 u35 35) u99 99),(R u65 Z117 65)⟩,⟨(R u85 Z1070 85),Z4692,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1962 37),Z5737,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2850,Z6876,Z2850,Z2850⟩⟩,⟨⟨(R Z455 u74 74),Z3873,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1247,(R (R Z4855 u8 8) u56 56),Z1247,Z1247⟩,⟨(R u108 Z2270 108),Z6018,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3075 u44 44),Z7026,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u10 Z677 10),Z4172,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1489,Z5107,Z1489,Z1489⟩,⟨Z2417,Z6454,Z2417,Z2417⟩,⟨Z3262,(R Z7335 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z806,Z4440,Z806,Z806⟩,⟨Z1631,Z5401,Z1631,Z1631⟩,⟨(R u52 Z2655 52),Z6725,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3390,(R Z7644 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z184,Z3715,Z184,Z184⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4757 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u121 Z2096 121),Z5776,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6922,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z531 27),(R Z3988 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u10 Z1319 10),(R Z4886 u8 8),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u101 Z2313 101),(R (R Z6065 u35 35) u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),(R Z7076 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z699,Z4236,Z699,Z699⟩,⟨Z1514,Z5151,Z1514,Z1514⟩,⟨Z2449,(R Z6522 u94 94),Z2449,Z2449⟩,⟨Z3292,(R (R Z7364 u35 35) u99 99),Z3292,Z3292⟩⟩,⟨⟨Z823,Z4504,Z823,Z823⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5461,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),(R Z6768 u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3463,Z7675,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R (R Z7739 u35 35) u99 99),(R u1 Z11 1)⟩,⟨(R u82 (R Z933 u81 81) 82),Z4584,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5529,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2791,(R Z6821 u104 104),Z2791,Z2791⟩⟩,⟨⟨Z288,Z3762,Z288,Z288⟩,⟨(R u85 Z1189 85),(R Z4789 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2168 u74 74),(R Z5853 u56 56),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2946,Z6977,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z609 108),Z4056,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1390 91),Z4981,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,(R Z6150 u71 71),Z2365,Z2365⟩,⟨Z3187,(R Z7134 u71 71),Z3187,Z3187⟩⟩,⟨⟨Z751,Z4320,Z751,Z751⟩,⟨(R u27 Z1570 27),Z5215,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),(R (R Z6584 u35 35) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3312,(R Z7438 u94 94),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3596,(R (R (R Z7773 u35 35) u99 99) u104 104),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u52 Z1007 52),Z4652,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1901 101),(R Z5694 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R (R Z6853 u35 35) u99 99),Z2824,Z2824⟩⟩,⟨⟨Z393,Z3835,Z393,Z393⟩,⟨Z1235,(R Z4828 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2258 108),(R Z5986 u94 94),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2980 121),(R (R Z7004 u35 35) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z663,Z4124,Z663,Z663⟩,⟨(R u91 Z1424 91),Z5083,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,Z6284,Z2392,Z2392⟩,⟨Z3234,(R Z7164 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z784,Z4388,Z784,Z784⟩,⟨Z1617,(R Z5323 u56 56),Z1617,Z1617⟩,⟨(R Z2588 u116 116),(R Z6624 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3359,(R Z7466 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3661,(R Z7807 u104 104),(R Z163 u8 8)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4708,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 Z1998 101),Z5750,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,(R Z6889 u71 71),Z2855,Z2855⟩⟩,⟨⟨(R u10 Z472 10),Z3879,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1251,(R Z4860 u8 8),Z1251,Z1251⟩,⟨(R u108 Z2274 108),(R Z6030 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3100 u116 116),(R Z7056 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z681,Z4188,Z681,Z681⟩,⟨Z1502,Z5117,Z1502,Z1502⟩,⟨Z2430,(R (R Z6459 u35 35) u99 99),Z2430,Z2430⟩,⟨Z3267,(R Z7343 u94 94),Z3267,Z3267⟩⟩,⟨⟨Z811,(R Z4456 u56 56),Z811,Z811⟩,⟨Z1649,(R Z5408 u56 56),Z1649,Z1649⟩,⟨(R u52 Z2662 52),Z6730,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3417,Z7650,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z188,Z3722,Z188,Z188⟩,⟨Z1137,(R (R Z4764 u8 8) u56 56),Z1137,Z1137⟩,⟨Z2112,Z5782,Z2112,Z2112⟩,⟨(R u121 Z2930 121),Z6927,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4004 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1372 27),(R Z4891 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2322 101),(R Z6072 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3158,(R Z7081 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4248,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1518,Z5155,Z1518,Z1518⟩,⟨(R Z2457 u44 44),(R (R Z6535 u35 35) u99 99),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3296,(R (R Z7369 u35 35) u99 99),Z3296,Z3296⟩⟩,⟨⟨Z827,Z4524,Z827,Z827⟩,⟨(R Z1734 u38 38),Z5472,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6773,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3472,(R (R (R Z7688 u35 35) u94 94) u99 99),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R Z7745 u104 104),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),Z4600,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1881 37),(R Z5604 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2795,(R (R (R Z6830 u35 35) u94 94) u99 99),Z2795,Z2795⟩⟩,⟨⟨(R Z295 u69 69),Z3799,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1203,(R Z4798 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2197 108),(R Z5863 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2950 57),(R (R (R Z6983 u35 35) u94 94) u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,⟨(R u27 Z1395 27),(R Z5017 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,Z6246,Z2371,Z2371⟩,⟨Z3198,(R (R (R Z7140 u35 35) u71 71) u99 99),Z3198,Z3198⟩⟩,⟨⟨Z760,Z4336,Z760,Z760⟩,⟨(R u91 Z1584 91),(R Z5231 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,(R (R Z6594 u35 35) u99 99),Z2541,Z2541⟩,⟨Z3316,Z7447,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3614,(R (R Z7784 u35 35) u99 99),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1016 82),(R Z4660 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1938 101),Z5716,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2831 u56 56),(R Z6858 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3858,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1239,(R Z4839 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2262 108),(R (R Z5994 u35 35) u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7010 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4140,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1428 91),Z5090,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R (R Z6315 u35 35) u99 99),Z2401,Z2401⟩,⟨Z3245,(R Z7172 u71 71),Z3245,Z3245⟩⟩,⟨⟨Z793,(R Z4408 u56 56),Z793,Z793⟩,⟨Z1622,Z5370,Z1622,Z1622⟩,⟨(R (R Z2641 u99 99) u116 116),Z6678,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3376,Z7478,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z172,Z3670,(R Z7815 u104 104),Z172⟩,⟨Z1110,Z4724,Z1110,Z1110⟩,⟨(R (R Z2033 u8 8) u38 38),Z5760,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2887,(R (R Z6893 u71 71) u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u10 Z480 10),Z3883,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4864 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2281 37),Z6044,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3116 57),(R (R Z7060 u71 71) u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z685,Z4204,Z685,Z685⟩,⟨Z1506,Z5128,Z1506,Z1506⟩,⟨Z2434,Z6474,Z2434,Z2434⟩,⟨Z3274,(R Z7351 u94 94),Z3274,Z3274⟩⟩,⟨⟨Z815,Z4472,Z815,Z815⟩,⟨(R Z1654 u94 94),Z5415,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6738 u71 71),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3434,(R (R Z7657 u35 35) u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z192,Z3745,Z192,Z192⟩,⟨Z1156,(R Z4768 u8 8),Z1156,Z1156⟩,⟨(R u10 Z2126 10),Z5787,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2934 121),Z6936,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4016 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z6090,Z2341,Z2341⟩,⟨Z3172,(R Z7112 u71 71),Z3172,Z3172⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4264,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1523,(R Z5174 u56 56),Z1523,Z1523⟩,⟨(R u108 Z2462 108),Z6546,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3300,(R Z7375 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u82 Z920 82),(R Z4539 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1752,Z5487,Z1752,Z1752⟩,⟨Z2758,Z6778,Z2758,Z2758⟩,⟨Z3512,(R Z7696 u94 94),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3577,Z7756,(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z4616,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1890 101),Z5616,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,(R (R Z6839 u35 35) u99 99),Z2800,Z2800⟩⟩,⟨⟨Z320,Z3814,Z320,Z320⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4803 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),(R Z5871 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2955 57),(R Z6993 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z640,Z4092,Z640,Z640⟩,⟨(R u27 Z1400 27),(R Z5053 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2378,Z6254,Z2378,Z2378⟩,⟨(R Z3207 u94 94),(R (R Z7146 u71 71) u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z773,(R Z4355 u56 56),Z773,Z773⟩,⟨(R u91 Z1591 91),(R Z5264 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2566 u18 18),(R (R Z6599 u35 35) u99 99),(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3322,(R (R Z7455 u35 35) u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R (R Z7789 u35 35) u99 99),(R u1 Z89 1)⟩,⟨(R u82 Z1027 82),Z4676,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1957 u104 104),(R Z5728 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2840,Z6869,Z2840,Z2840⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3863,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1243,(R Z4847 u8 8),Z1243,Z1243⟩,⟨(R u108 Z2266 108),(R Z5998 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7015 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z673,Z4156,Z673,Z673⟩,⟨Z1447,Z5095,Z1447,Z1447⟩,⟨Z2407,Z6328,Z2407,Z2407⟩,⟨Z3257,Z7301,Z3257,Z3257⟩⟩,⟨⟨(R Z801 u8 8),Z4424,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1627,(R Z5378 u56 56),Z1627,Z1627⟩,⟨(R Z2646 u99 99),(R Z6720 u94 94),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3384,(R Z7633 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z176,Z3692,Z176,Z176⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4734 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z2064,Z5772,Z2064,Z2064⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6899 u71 71),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z485 10),Z3891,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4869 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6060 u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3136 121),(R (R Z7071 u71 71) u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4220,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1510,Z5139,Z1510,Z1510⟩,⟨Z2439,(R (R (R Z6497 u35 35) u94 94) u99 99),Z2439,Z2439⟩,⟨Z3283,Z7357,Z3283,Z3283⟩⟩,⟨⟨Z819,Z4488,Z819,Z819⟩,⟨(R Z1658 u94 94),(R Z5439 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u37 Z2708 37),(R Z6743 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3446,(R Z7662 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3750,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1169 u21 21),(R Z4776 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2138 u44 44),Z5829,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2938 121),Z6941,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4032 u8 8),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1381 91),(R Z4903 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),(R Z6124 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3176,(R (R (R (R Z7119 u35 35) u71 71) u94 94) u99 99),Z3176,Z3176⟩⟩,⟨⟨Z728,Z4284,Z728,Z728⟩,⟨Z1553,(R Z5183 u56 56),Z1553,Z1553⟩,⟨(R u108 Z2468 108),(R (R (R Z6570 u35 35) u99 99) u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3304,Z7390,Z3304,Z3304⟩⟩,⟨⟨(R u82 Z925 82),Z4552,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1762,(R Z5499 u56 56),Z1762,Z1762⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6785 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3538,(R (R (R Z7702 u35 35) u94 94) u99 99),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R (R Z7735 u35 35) u99 99),(R u1 Z7 1)⟩,⟨(R u82 (R Z930 u81 81) 82),Z4572,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u52 Z1834 52),Z5507,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2781,Z6792,Z2781,Z2781⟩⟩,⟨⟨(R Z272 u38 38),Z3758,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1181,(R Z4784 u8 8),Z1181,Z1181⟩,⟨(R u108 Z2155 108),Z5850,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2943 121),(R (R Z6973 u35 35) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4044 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),(R Z4962 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2358,(R (R (R Z6136 u35 35) u71 71) u99 99),Z2358,Z2358⟩,⟨Z3182,(R (R Z7129 u71 71) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z739,Z4304,Z739,Z739⟩,⟨(R u27 Z1564 27),Z5191,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2480 108),(R (R Z6580 u35 35) u99 99),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3309,Z7432,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,Z7762,(R u1 Z39 1)⟩,⟨(R Z985 u81 81),(R Z4636 u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1896 101),Z5674,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2805,(R (R (R Z6848 u35 35) u99 99) u104 104),Z2805,Z2805⟩⟩,⟨⟨Z326,Z3824,Z326,Z326⟩,⟨Z1232,(R (R Z4822 u8 8) u56 56),Z1232,Z1232⟩,⟨(R u108 Z2255 108),Z5966,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2977 121),Z7000,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,⟨(R u91 Z1421 91),Z5072,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2385,(R Z6264 u104 104),Z2385,Z2385⟩,⟨Z3219,(R Z7158 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z778,Z4376,Z778,Z778⟩,⟨Z1606,(R Z5299 u56 56),Z1606,Z1606⟩,⟨(R u82 Z2585 82),(R Z6612 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3351,(R Z7462 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3637,(R Z7803 u104 104),(R (R Z139 u71 71) u99 99)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4696 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1972 37),(R Z5747 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2852,Z6877,Z2852,Z2852⟩⟩,⟨⟨(R u10 Z463 10),Z3874,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1248,(R Z4856 u8 8),Z1248,Z1248⟩,⟨(R u108 Z2271 108),Z6022,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3090 108),Z7028,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4176 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u85 Z1493 85),(R Z5111 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2418,Z6455,Z2418,Z2418⟩,⟨Z3263,Z7337,Z3263,Z3263⟩⟩,⟨⟨Z807,Z4444,Z807,Z807⟩,⟨Z1632,Z5403,Z1632,Z1632⟩,⟨(R u52 Z2656 52),Z6726,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3412,Z7646,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z185,Z3716,Z185,Z185⟩,⟨(R u85 Z1131 85),(R Z4759 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2100 121),Z5778,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2915 57),(R (R Z6923 u35 35) u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z3992 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1329 u18 18),(R Z4887 u8 8),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u101 Z2316 101),(R (R Z6066 u35 35) u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),(R Z7077 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z701,(R Z4239 u56 56),Z701,Z701⟩,⟨Z1515,Z5152,Z1515,Z1515⟩,⟨Z2450,(R Z6524 u94 94),Z2450,Z2450⟩,⟨Z3293,(R (R Z7365 u35 35) u99 99),Z3293,Z3293⟩⟩,⟨⟨Z824,Z4512,Z824,Z824⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6769,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3465,Z7676,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R (R Z7740 u35 35) u99 99),(R u1 Z16 1)⟩,⟨(R u82 (R Z934 u81 81) 82),Z4588,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u37 Z1878 37),Z5550,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2792,Z6823,Z2792,Z2792⟩⟩,⟨⟨Z289,Z3763,Z289,Z289⟩,⟨(R Z1199 u71 71),(R (R Z4795 u8 8) u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2193 u44 44),Z5854,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2947 57),Z6979,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4060,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1391 91),Z4988,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,(R Z6158 u71 71),Z2367,Z2367⟩,⟨Z3192,(R Z7135 u71 71),Z3192,Z3192⟩⟩,⟨⟨Z753,Z4324,Z753,Z753⟩,⟨(R u27 Z1571 27),(R Z5218 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),(R (R Z6590 u35 35) u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3313,(R Z7442 u94 94),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R (R (R Z7774 u35 35) u99 99) u104 104),(R u65 Z62 65)⟩,⟨(R u52 Z1008 52),Z4656,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5713 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2827 u56 56),(R (R Z6854 u35 35) u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z396,Z3837,Z396,Z396⟩,⟨Z1236,(R (R Z4834 u8 8) u56 56),Z1236,Z1236⟩,⟨(R u108 Z2259 108),(R Z5987 u94 94),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2981 121),(R (R Z7006 u35 35) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4128,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5084 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2394,(R Z6308 u94 94),Z2394,Z2394⟩,⟨Z3239,(R Z7165 u71 71),Z3239,Z3239⟩⟩,⟨⟨Z787,Z4396,Z787,Z787⟩,⟨Z1618,Z5341,Z1618,Z1618⟩,⟨Z2594,(R Z6626 u104 104),Z2594,Z2594⟩,⟨Z3372,(R Z7467 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3663,(R Z7809 u104 104),(R Z164 u8 8)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4712 u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),Z5751,(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨Z2856,(R (R Z6890 u71 71) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u10 Z473 10),Z3880,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨Z1252,(R Z4861 u8 8),Z1252,Z1252⟩,⟨(R u108 Z2275 108),(R Z6032 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3105,(R (R Z7057 u71 71) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u10 Z682 10),Z4192,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1503,(R Z5123 u56 56),Z1503,Z1503⟩,⟨Z2431,(R (R Z6460 u35 35) u99 99),Z2431,Z2431⟩,⟨Z3268,(R (R (R Z7344 u35 35) u94 94) u99 99),Z3268,Z3268⟩⟩,⟨⟨Z812,Z4460,Z812,Z812⟩,⟨Z1651,Z5409,Z1651,Z1651⟩,⟨(R u52 Z2663 52),(R Z6732 u71 71),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3420,(R (R (R Z7652 u35 35) u99 99) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z189,Z3724,Z189,Z189⟩,⟨(R u82 Z1140 82),(R Z4765 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2117,(R Z5783 u56 56),Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z6931,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4008 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1373 27),(R Z4892 u8 8),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨Z3160,(R Z7108 u71 71),Z3160,Z3160⟩⟩,⟨⟨(R Z719 u74 74),Z4252,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1519,Z5156,Z1519,Z1519⟩,⟨(R Z2458 u44 44),(R (R Z6536 u35 35) u99 99),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3297,(R Z7371 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z828,Z4528,Z828,Z828⟩,⟨(R Z1735 u38 38),(R Z5477 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6774,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3475,(R Z7691 u94 94),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7746 u104 104),(R u65 Z23 65)⟩,⟨(R u27 Z947 27),Z4604,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1885 37),Z5606,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2796,(R Z6833 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R Z296 u69 69),Z3810,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1206,(R Z4800 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2203 108),(R Z5864 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2951 57),(R Z6986 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,⟨(R u27 Z1397 27),Z5020,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,Z6248,Z2374,Z2374⟩,⟨Z3201,(R (R (R Z7142 u35 35) u71 71) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z766,Z4344,Z766,Z766⟩,⟨(R u91 Z1585 91),(R Z5243 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2544 52),(R (R Z6596 u35 35) u99 99),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3317,Z7448,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R (R Z7785 u35 35) u99 99),(R u65 Z68 65)⟩,⟨(R u82 Z1018 82),Z4664,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1939 101),(R Z5721 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2834,(R Z6860 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3859,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1240,(R Z4842 u8 8),Z1240,Z1240⟩,⟨(R u108 Z2263 108),(R (R Z5995 u35 35) u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7011 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4144,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1429 91),Z5091,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,(R (R Z6316 u35 35) u99 99),Z2403,Z2403⟩,⟨Z3246,(R Z7296 u94 94),Z3246,Z3246⟩⟩,⟨⟨Z796,Z4412,Z796,Z796⟩,⟨Z1623,Z5372,Z1623,Z1623⟩,⟨(R Z2642 u116 116),(R Z6713 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3378,Z7481,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z173,Z3689,Z7835,Z173⟩,⟨Z1111,Z4728,Z1111,Z1111⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5767,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2889,(R Z6895 u71 71),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z481 10),Z3885,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4865 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z6056,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3117 57),(R Z7065 u71 71),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z686,Z4208,Z686,Z686⟩,⟨Z1507,(R Z5134 u56 56),Z1507,Z1507⟩,⟨Z2435,Z6476,Z2435,Z2435⟩,⟨Z3276,(R (R Z7353 u35 35) u99 99),Z3276,Z3276⟩⟩,⟨⟨Z816,Z4476,Z816,Z816⟩,⟨(R Z1655 u94 94),Z5417,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,(R (R (R Z6739 u35 35) u71 71) u99 99),Z2700,Z2700⟩,⟨Z3437,(R (R Z7658 u35 35) u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z193,Z3746,Z193,Z193⟩,⟨Z1158,(R Z4772 u8 8),Z1158,Z1158⟩,⟨(R u10 Z2135 10),Z5788,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2935 121),(R (R Z6937 u35 35) u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4020 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z6094,Z2342,Z2342⟩,⟨Z3173,(R Z7115 u71 71),Z3173,Z3173⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4272,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1524,Z5178,Z1524,Z1524⟩,⟨Z2464,Z6550,Z2464,Z2464⟩,⟨Z3301,(R Z7376 u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u82 Z921 82),(R Z4540 u56 56),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1759,(R Z5490 u56 56),Z1759,Z1759⟩,⟨Z2762,(R Z6782 u94 94),Z2762,Z2762⟩,⟨Z3527,(R (R (R (R Z7697 u35 35) u94 94) u99 99) u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3578,Z7757,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u91 Z971 91),Z4620,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),(R Z5634 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2801,(R Z6840 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z321 u8 8),Z3816,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4808 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2251 108),(R (R Z5918 u35 35) u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2973 121),Z6995,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z642,Z4096,Z642,Z642⟩,⟨(R u27 Z1401 27),Z5060,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2379,(R (R Z6257 u35 35) u99 99),Z2379,Z2379⟩,⟨(R Z3208 u94 94),(R (R Z7147 u71 71) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4356 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1592 91),Z5276,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2573,(R (R Z6600 u35 35) u99 99),Z2573,Z2573⟩,⟨Z3326,(R (R Z7456 u35 35) u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R (R Z7790 u35 35) u99 99),(R u1 Z99 1)⟩,⟨(R u82 Z1029 82),(R Z4680 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1958,(R Z5734 u56 56),Z1958,Z1958⟩,⟨Z2841,Z6871,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z443 65),Z3864,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1244,(R Z4848 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2267 108),(R Z6000 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7022,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z674,Z4160,Z674,Z674⟩,⟨(R Z1469 u21 21),(R Z5098 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2411,Z6332,Z2411,Z2411⟩,⟨Z3258,(R Z7332 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R Z803 u8 8),Z4428,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1628,Z5379,Z1628,Z1628⟩,⟨(R u52 Z2649 52),Z6721,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3385,(R (R (R Z7634 u35 35) u94 94) u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z177,Z3694,Z177,Z177⟩,⟨(R u85 Z1124 85),(R (R Z4747 u8 8) u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u57 Z2067 57),Z5773,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6917,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z512,(R Z3976 u8 8),Z512,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4872 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),Z6061,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3137 121),(R Z7072 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4224,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1511,(R Z5144 u56 56),Z1511,Z1511⟩,⟨Z2443,(R (R (R Z6498 u35 35) u94 94) u99 99),Z2443,Z2443⟩,⟨(R Z3288 u56 56),Z7359,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z820,Z4492,Z820,Z820⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5441,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2714 37),(R Z6745 u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3449,(R Z7664 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z247,Z3752,Z247,Z247⟩,⟨(R Z1170 u21 21),(R Z4777 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2144 108),(R Z5839 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),Z6943,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4033 u8 8) u56 56),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1382 91),Z4910,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),(R (R Z6126 u71 71) u94 94),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3178,(R (R Z7122 u71 71) u94 94),Z3178,Z3178⟩⟩,⟨⟨Z729,Z4288,Z729,Z729⟩,⟨(R u27 Z1554 27),Z5184,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2471,(R (R (R Z6571 u35 35) u99 99) u104 104),Z2471,Z2471⟩,⟨Z3305,Z7424,Z3305,Z3305⟩⟩,⟨⟨(R u82 Z926 82),Z4556,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1763,(R Z5503 u56 56),Z1763,Z1763⟩,⟨(R (R Z2777 u38 38) u56 56),Z6787,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3540,(R (R (R Z7703 u35 35) u94 94) u99 99),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39093 ok39093)
