import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s25575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 89462576903014139050622984) (lf 9298059818845317169180) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535120437257) (lf 17181016192) (lf 44535120437257) (lf 44535120437257)) (lf 132507192107185)) (node (node (lf 900812293645844612) (lf 878300893584719896) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622121) (lf 108863664783430) (lf 35737416622121) (lf 35737416622121)) (node (lf 2007253) (lf 87970862596116) (lf 2007253) (lf 2007253)) (lf 8389615707)) (node (node (lf 18143619768329) (lf 1135014320561684532) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120705081) (lf 6936615357632695353352) (lf 8120705081) (lf 8120705081)) (node (lf 52232909938719) (lf 1153009474127659040) (lf 52232909938719) (lf 52232909938719)) (lf 141304358904033)) (node (node (lf 35736342749209) (lf 95667712540696) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325103) (lf 846754804666957838) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 8781532987974186729532) (lf 131407143526599) (lf 131407143526599)) (lf 3178801))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 828759099802157192) (lf 139654084264062) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679557) (lf 7231844330904412749838) (lf 1679557) (lf 1679557)) (lf 2023651)) (node (node (lf 113260302033030) (lf 1008913529518686238) (lf 113260302033030) (lf 113260302033030)) (node (lf 8855301943827497320616) (lf 792721503333777440) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430036119) (lf 882786896194338836) (lf 14430036119) (lf 14430036119)) (lf 14020102025499227619388)) (node (node (lf 12416393353) (lf 1116999922857476160) (lf 12416393353) (lf 12416393353)) (node (lf 16845873339) (lf 6051252706886319079432) (lf 16845873339) (lf 16845873339)) (node (lf 53332689952801) (lf 8191237164420267802660) (lf 53332689952801) (lf 53332689952801)) (lf 3195139)) (node (node (lf 106113677893785) (lf 13423181896) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744829) (lf 882793497290637344) (lf 141300197744829) (lf 141300197744829)) (node (lf 16846266603) (lf 13153992772) (lf 16846266603) (lf 16846266603)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 1080981571198697536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731087) (lf 8191147080333092323342) (lf 7449731087) (lf 7449731087)) (lf 7852564565)) (node (node (lf 46732801122323) (lf 1116999921246863400) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447589) (lf 16577495108) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711852185) (lf 9445804903823055896596) (lf 16711852185) (lf 16711852185)) (lf 70927023726687)) (node (node (lf 12684861589) (lf 131955624009812) (lf 12684861589) (lf 12684861589)) (node (lf 106115557187765) (lf 8191147077034557440008) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772459235) (lf 8781650068370359042084) (lf 15772459235) (lf 15772459235)) (lf 3293455)) (node (node (lf 10773132748219717271556) (lf 123158724870216) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9445602264933327044768) (lf 96766419140656) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127590605) (lf 9445732873716808532038) (lf 139104127590605) (lf 139104127590605)) (lf 3162439))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 76974941724680) (lf 61027123585039) (lf 61027123585039)) (node (lf 5704933395) (lf 8781541969884674048014) (lf 5704933395) (lf 5704933395)) (lf 974951)) (node (node (lf 7822230220957683957892) (lf 954870335063883822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 720652915320291336) (lf 1564851) (lf 1564851)) (node (lf 15101173917) (lf 882793493264105504) (lf 15101173917) (lf 15101173917)) (lf 70927023841345)) (node (node (lf 52229017165839) (lf 131956697751652) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401632412) (lf 999873890375827464) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 108863462883376) (lf 130307497681061) (lf 130307497681061)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 1080969473886257176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 999907978323411014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192090799) (lf 129757271130206) (lf 132507192090799) (lf 132507192090799)) (lf 3539285)))) (node (node (node (node (lf 548871) (lf 3506535) (lf 548871) (lf 548871)) (node (lf 97318121824421) (lf 1080987066475216926) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514207752328) (lf 6493920524759159963662) (lf 110514207752328) (lf 110514207752328)) (lf 132507124990128)) (node (node (lf 94568470126724) (lf 1026927927625547800) (lf 94568470126724) (lf 94568470126724)) (node (lf 1369129474381430824) (lf 1466508) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14295802005) (lf 8191093040436098662420) (lf 14295802005) (lf 14295802005)) (lf 8255135803)) (node (node (lf 10330428900450345598996) (lf 954870335869190202) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526453) (lf 78074452492296) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 129753110380576) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224686305)) (node (node (lf 53328528777241) (lf 105563585773596) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 999877191997833230) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 8781541995173441486908) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326257))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 163834346553378) (lf 7379562419573154644020) (lf 163834346553378) (lf 163834346553378)) (node (lf 1679501) (lf 8707583856803861233678) (lf 1679501) (lf 1679501)) (lf 2056371)) (node (node (lf 1204243) (lf 107213927809064) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 891800695136108576) (lf 483379) (lf 483379)) (node (lf 16711868629) (lf 108861583835156) (lf 16711868629) (lf 16711868629)) (lf 139105067180221)) (node (node (lf 10604478610) (lf 963880284506996808) (lf 10604478610) (lf 10604478610)) (node (lf 35738222026781) (lf 87970057289736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 891802891542118436) (lf 1843423) (lf 1843423)) (lf 3514795)) (node (node (lf 1008911880453079196) (lf 105564793733166) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171361) (lf 1062937482385784864) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941613) (lf 8781650085962545086532) (lf 1941613) (lf 1941613)) (lf 3326269))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 1144046259633373248) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 7231970431693979353102) (lf 16040845519) (lf 16040845519)) (lf 16712114405)) (node (node (lf 46732801155093) (lf 107214464712756) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 1112511167039520838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711753881) (lf 8191093047033168429088) (lf 16711753881) (lf 16711753881)) (lf 141304358887647)) (node (node (lf 1548445) (lf 1008923977362178134) (lf 1548445) (lf 1548445)) (node (lf 103916399665325) (lf 7305757404690416893960) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 8781713118765142343716) (lf 1876069) (lf 1876069)) (lf 3227925)) (node (node (lf 99517413499043) (lf 16107864148) (lf 99517413499043) (lf 99517413499043)) (node (lf 680003) (lf 1071953477733564464) (lf 680003) (lf 680003)) (node (lf 8855504637150434525356) (lf 8781713137456840015942) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 9127223304) (lf 105015240155279) (lf 105015240155279)) (node (lf 963886882651390098) (lf 1062927584633421838) (lf 963886882651390098) (lf 963886882651390098)) (lf 2023655)) (node (node (lf 5838675991) (lf 131954482987054) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 882782501905924104) (lf 2023615) (lf 2023615)) (node (lf 123159531061404) (lf 8781532972581023940640) (lf 123159531061404) (lf 123159531061404)) (lf 70926889590881)) (node (node (lf 10805829783) (lf 131956831969382) (lf 10805829783) (lf 10805829783)) (node (lf 4362592287) (lf 1152996279988125704) (lf 4362592287) (lf 4362592287)) (node (lf 130307497435301) (lf 999895880608383024) (lf 130307497435301) (lf 130307497435301)) (lf 3309861)) (node (node (lf 6912598055) (lf 7084261378811794538524) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768226848834) (lf 1153030365654286406) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140203773485287) (lf 130857722298476) (lf 140203773485287) (lf 140203773485287)) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 7379535391378320605224) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486246157188972610) (lf 8191020979543525720078) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1007735)) (node (node (lf 918828892453707908) (lf 1144021517937393688) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030849709) (lf 135799216144398) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 7305703368091958116372) (lf 52232641372183) (lf 52232641372183)) (lf 17114816747)) (node (node (lf 10805780631) (lf 1135014320964337722) (lf 10805780631) (lf 10805780631)) (node (lf 12953526441) (lf 5903624711100845686792) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 792723699739787300) (lf 140202699579551) (lf 140202699579551)) (lf 141303419248833)) (node (node (lf 10625756950164884652056) (lf 95668786282536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862583841) (lf 1152999579328708622) (lf 70922862583841) (lf 70922862583841)) (node (lf 7449976939) (lf 129754989428796) (lf 7449976939) (lf 7449976939)) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 9371810779537410097204) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 7231862345302922264590) (lf 6376005711) (lf 6376005711)) (lf 2007157)) (node (node (lf 1220755) (lf 878307491728326696) (lf 1220755) (lf 1220755)) (node (lf 1532083) (lf 1071944680231256096) (lf 1532083) (lf 1532083)) (node (lf 15101255833) (lf 1071938082557263892) (lf 15101255833) (lf 15101255833)) (lf 141304224653501)) (node (node (lf 1286173) (lf 131954818703432) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 6936714436824497684488) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321377) (lf 8781541981979301953572) (lf 15101321377) (lf 15101321377)) (lf 3211529)) (node (node (lf 303139) (lf 109963242962996) (lf 303139) (lf 303139)) (node (lf 106115288670369) (lf 882795696313892900) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399517284) (lf 140750642741316) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522881))) (node (node (node (lf 1543626759) (lf 3211649) (lf 1543626759) (lf 1543626759)) (node (lf 26941189316623) (lf 1080987070233313366) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 8191237152325639897102) (lf 53331750412361) (lf 53331750412361)) (lf 16980549845)) (node (node (lf 83418980840614172431630340) (lf 123158389948512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 466967) (lf 122057803939920) (lf 466967) (lf 466967)) (node (lf 1117010369560772760) (lf 792721500716531744) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445881521099734106334)) (node (node (lf 12684894365) (lf 1144031966183538774) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472885) (lf 882780299124572168) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918533) (lf 103365904662576) (lf 64328745918533) (lf 64328745918533)) (lf 3408153)) (node (node (lf 125905692598437) (lf 16107995236) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 1071960074803331132) (lf 1859779) (lf 1859779)) (node (lf 1957999) (lf 1062971565098647632) (lf 1957999) (lf 1957999)) (lf 3211601))) (node (node (node (lf 9740205143286557491204) (lf 15436636262) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131404458745999) (lf 78074721230862) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287650685304900) (lf 8707863079980758712334) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 13872528070710259515448)) (node (node (lf 14429659287) (lf 878304193998700596) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 9396355080) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 108862389141536) (lf 1826911) (lf 1826911)) (lf 14167680482238421270592)) (node (node (lf 88521357582479) (lf 136355549569144) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 9445732839631948070920) (lf 8523341883) (lf 8523341883)) (node (lf 1062975421309026468) (lf 122057602613296) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457321)) (node (node (lf 15503581351) (lf 7084360458003596869660) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 130851279847504) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140203773255855) (lf 3277151)))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 828759099802173604) (lf 131955623821396) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695939) (lf 9445399576558056931342) (lf 1695939) (lf 1695939)) (lf 111830139851395718072385586)) (node (node (lf 1216014783430770703) (lf 954870333855924252) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751766697) (lf 882803943187972116) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038163) (lf 8781442893991406600212) (lf 14967038163) (lf 14967038163)) (lf 2072701)) (node (node (lf 10268876937) (lf 1008913531800387648) (lf 10268876937) (lf 10268876937)) (node (lf 16711622825) (lf 7305577260705321746440) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621381278) (lf 7231970443788607258660) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 9482770506746634698944)) (node (node (lf 10625756967207516209176) (lf 16107503656) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862469153) (lf 9933258772) (lf 70922862469153) (lf 70922862469153)) (node (lf 8255299691) (lf 8191246189211708604484) (lf 8255299691) (lf 8255299691)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 1080987068354265146) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731143) (lf 8781388847497343172622) (lf 7449731143) (lf 7449731143)) (lf 8121131061)) (node (node (lf 1220629) (lf 1008913530189774888) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 16577331248) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950549) (lf 129752305074196) (lf 16711950549) (lf 16711950549)) (lf 16980549821)) (node (node (lf 10805813389) (lf 963886881576763476) (lf 10805813389) (lf 10805813389)) (node (lf 68723570810909) (lf 90169080578056) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821409) (lf 1071946878650286116) (lf 17248821409) (lf 17248821409)) (lf 3162383)) (node (node (lf 1017911383462019235) (lf 16107700288) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7121298999747529801888) (lf 11007000612) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127639725) (lf 1062958370958999622) (lf 139104127639725) (lf 139104127639725)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 13087522846) (lf 9597689991) (lf 9597689991)) (node (lf 4228243471) (lf 1135043461646352504) (lf 4228243471) (lf 4228243471)) (node (lf 184724396580942) (lf 9445615749340171108366) (lf 184724396580942) (lf 184724396580942)) (lf 16443416757)) (node (node (lf 6641530511650192507012) (lf 138551552737404) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564857) (lf 130853897093200) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 8781442900588476366880) (lf 8255168603) (lf 8255168603)) (lf 9408965512754617893054)) (node (node (lf 12684861581) (lf 1117015865977405536) (lf 12684861581) (lf 12684861581)) (node (lf 103915996946589) (lf 9445615746041636225032) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134604257418382426180) (lf 107763951239216) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440927)) (node (node (lf 6641602578041397330052) (lf 138555109113976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 1062957273595084868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503516619794991923246) (lf 15972810832) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342673))) (node (node (node (lf 110512261111941) (lf 17047249022) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176731410574) (lf 135800693030948) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916693) (lf 130851414065166) (lf 14295916693) (lf 14295916693)) (lf 17249018041)) (node (node (lf 14429708439) (lf 1008913530995081268) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 5460875831733246869512) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 999887084515360800) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002337)) (node (node (lf 12819095695) (lf 1144050657881211000) (lf 12819095695) (lf 12819095695)) (node (lf 12953575611) (lf 8781713103371979554824) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 130853695766576) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 26940786663433) (lf 1080969474154692636) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1071978766501003358) (lf 1646665) (lf 1646665)) (lf 9372026984762365821102) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 10920724719606218145828) (lf 1080987066340999196) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512069) (lf 1071986463082397804) (lf 13490512069) (lf 13490512069)) (lf 141303419363505)) (node (node (lf 7379454317793297612932) (lf 900827138058944536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381430824) (lf 12013633616) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1745045) (lf 8781370836397368541204) (lf 1745045) (lf 1745045)) (lf 8389615675)) (node (node (lf 18143619751945) (lf 1144021519816441908) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825541145) (lf 7231763262812585050120) (lf 3825541145) (lf 3825541145)) (node (lf 69825364451359) (lf 122056528871456) (lf 69825364451359) (lf 69825364451359)) (lf 141304358904001)) (node (node (lf 53328528793625) (lf 123155503644696) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325087) (lf 882783601685987342) (lf 12819325087) (lf 12819325087)) (node (lf 127008828350631) (lf 8191246184813662093372) (lf 127008828350631) (lf 127008828350631)) (lf 3211569))) (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 163831125229602) (lf 1080969475362652206) (lf 163831125229602) (lf 163831125229602)) (node (lf 15906480325) (lf 7305631307199385174030) (lf 15906480325) (lf 15906480325)) (lf 2023603)) (node (node (lf 113261375774854) (lf 1026927928028200990) (lf 113261375774854) (lf 113261375774854)) (node (lf 1080969475564880040) (lf 882793492458659872) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9076798001593970114710) (lf 107762072190996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050875)) (node (node (lf 6789122479188201341064) (lf 1135014321366990912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004373065261234) (lf 6493974564656153624584) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329633) (lf 107763145932836) (lf 70925010329633) (lf 70925010329633)) (lf 3227907)) (node (node (lf 123708011454621) (lf 15033794656) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 87970326118432) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040943843) (lf 1153029265336959044) (lf 16040943843) (lf 16040943843)) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877965025420) (lf 1080987068756918336) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972615) (lf 96766553096206) (lf 14966972615) (lf 14966972615)) (lf 7852564533)) (node (node (lf 29139004497941) (lf 1135014319756378152) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1112518863486812228) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950537) (lf 6493992592248802672672) (lf 16711950537) (lf 16711950537)) (lf 115457138711704186634747966)) (node (node (lf 1286293) (lf 1117009268907638868) (lf 1286293) (lf 1286293)) (node (lf 106115557187757) (lf 96766150443016) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789603) (lf 129753378816036) (lf 15369789603) (lf 15369789603)) (lf 3326223)) (node (node (lf 10773348921001831055364) (lf 125357748158536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9445602263833815416992) (lf 999895883695505456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590573) (lf 129755660517446) (lf 139104127590573) (lf 139104127590573)) (lf 3211591))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 135799082385416) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 9445624756539425865742) (lf 6107619411) (lf 6107619411)) (lf 974935)) (node (node (lf 7822230220957885309060) (lf 1008913530592428078) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466535) (lf 738667313829806088) (lf 1466535) (lf 1466535)) (node (lf 16980385949) (lf 8191237162221244547104) (lf 16980385949) (lf 16980385949)) (lf 70927023808609)) (node (node (lf 52228882882575) (lf 1117018065000661092) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298010295745849426076) (lf 9127460872) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 125909316706469) (lf 8707755012281399296048) (lf 125909316706469) (lf 125909316706469)) (lf 3195173)) (node (node (lf 8412526040113757855876) (lf 9298023787849274884120) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172895966150788) (lf 13288702022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735783) (lf 130856782774366) (lf 140203907735783) (lf 140203907735783)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3539303) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 1144046257351671838) (lf 92919941079177) (lf 92919941079177)) (node (lf 647235) (lf 6936642382528994508814) (lf 647235) (lf 647235)) (lf 1153054011731837104)) (node (node (lf 112160656171140) (lf 131954482806808) (lf 112160656171140) (lf 112160656171140)) (node (lf 167130062790696) (lf 1146999) (lf 167130062790696) (lf 167130062790696)) (node (lf 16443416725) (lf 90169885884436) (lf 16443416725) (lf 16443416725)) (lf 17114833147)) (node (node (lf 10330428896601853558792) (lf 1008913531397734458) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622761) (lf 8707502788712033533960) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 130852622024736) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224686273)) (node (node (lf 53330676293661) (lf 16107405340) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325151) (lf 9530605582) (lf 17114325151) (lf 17114325151)) (node (lf 1108012517094375590) (lf 9445624781828193304636) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3473779) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 1080969475765305396) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480269) (lf 8781370833098833657870) (lf 15906480269) (lf 15906480269)) (lf 1859795)) (node (node (lf 1543675923) (lf 878297596123529256) (lf 1543675923) (lf 1543675923)) (node (lf 417827) (lf 10737836064) (lf 417827) (lf 417827)) (node (lf 14430150809) (lf 8707754996888236507156) (lf 14430150809) (lf 14430150809)) (lf 16980598973)) (node (node (lf 12483543196) (lf 1008916280780783688) (lf 12483543196) (lf 12483543196)) (node (lf 68723839311931) (lf 8707583853505326350344) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 8191246171619522560036) (lf 17248821471) (lf 17248821471)) (lf 3547567)) (node (node (lf 1008911880453079192) (lf 117659421818926) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728441) (lf 1071944681640542240) (lf 141300197728441) (lf 141300197728441)) (node (lf 1639378441399517284) (lf 9445732872617296904260) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 4228259887) (lf 9372081002112122585152) (lf 4228259887) (lf 4228259887)) (node (lf 14966972559) (lf 7305757407988951777294) (lf 14966972559) (lf 14966972559)) (lf 16712114389)) (node (node (lf 46732801187861) (lf 107215270019136) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 13289021510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867253227720) (lf 90170691190816) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304358887615)) (node (node (lf 10805813397) (lf 1026938375871692886) (lf 10805813397) (lf 10805813397)) (node (lf 139100906021045) (lf 103363220307976) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520133) (lf 9445795905419894161444) (lf 59930162520133) (lf 59930162520133)) (lf 3277077)) (node (node (lf 125906229436579) (lf 16107880534) (lf 125906229436579) (lf 125906229436579)) (node (lf 1614019) (lf 882808890453426236) (lf 1614019) (lf 1614019)) (node (lf 9298240007368015970476) (lf 9445795924111591833670) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3293515))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (node (lf 131404458762415) (lf 12013600776) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 1071934784022380558) (lf 1744981) (lf 1744981)) (lf 2023639)) (node (node (lf 5838725143) (lf 1116999921649516590) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 891789701160681480) (lf 1368215) (lf 1368215)) (node (lf 138553499222172) (lf 9445615759235775758368) (lf 138553499222172) (lf 138553499222172)) (lf 70926889590849)) (node (node (lf 10805829775) (lf 1117019164512288870) (lf 10805829775) (lf 10805829775)) (node (lf 8523358271) (lf 122054918258696) (lf 8523358271) (lf 8523358271)) (node (lf 134705543946405) (lf 11811815472) (lf 134705543946405) (lf 134705543946405)) (lf 3326245)) (node (node (lf 11745435815) (lf 7379454319987958022172) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 122055186694224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994799) (lf 140753327095916) (lf 131407411994799) (lf 131407411994799)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 7379562412976084877352) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695949) (lf 81373390077966) (lf 1695949) (lf 1695949)) (lf 974947)) (node (node (lf 1171471) (lf 107213927710748) (lf 1171471) (lf 1171471)) (node (lf 106114751783081) (lf 999877188910473230) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104422856248672278) (lf 792714903646765076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816699)) (node (node (lf 10268893321) (lf 1144021520219095098) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 6051198663690790535176) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621446862) (lf 8191147092427720228900) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 9482770506747171700960)) (node (node (lf 87046201075363972919820312) (lf 109962437656616) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738221944865) (lf 792714907673296916) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255283307) (lf 130854501072956) (lf 8255283307) (lf 8255283307)) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 130304812916909) (lf 1080987067951611956) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449747535) (lf 8191093037137563779086) (lf 7449747535) (lf 7449747535)) (lf 8389599349)) (node (node (lf 14161191059) (lf 900827139132686376) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 882803944261713956) (lf 1466531) (lf 1466531)) (node (lf 14430052505) (lf 1153002877057892372) (lf 14430052505) (lf 14430052505)) (lf 17249050813)) (node (node (lf 33537319477269) (lf 1117002671837872200) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977629) (lf 7305649318299359805448) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490593) (lf 9445624768634053771300) (lf 141302345490593) (lf 141302345490593)) (lf 3227913)) (node (node (lf 319523) (lf 16107601972) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 891802895568650276) (lf 141300197695665) (lf 141300197695665)) (node (lf 200119438647396) (lf 9445804930211334963268) (lf 200119438647396) (lf 200119438647396)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3309953) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 1117024664016584800) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791076936) (lf 107761669537806) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549813)) (node (node (lf 83418980840616371656237060) (lf 125357413204068) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516119) (lf 135804584968272) (lf 516119) (lf 516119)) (node (lf 1117015867253129368) (lf 8191147090228696973344) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881521099734106302)) (node (node (lf 103914386137229) (lf 1026943873429831776) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557073053) (lf 8191237149027105013768) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918501) (lf 7305793455477668479024) (lf 64328745918501) (lf 64328745918501)) (lf 3490073)) (node (node (lf 125906229469349) (lf 16644964472) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 891820487754694724) (lf 1613893) (lf 1613893)) (node (lf 61030076833839) (lf 1071978764487606352) (lf 61030076833839) (lf 61030076833839)) (lf 3244369))) (node (node (node (lf 9740205152082650513412) (lf 1966275) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855780697969049742) (lf 78074721787918) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1531287650685304852) (lf 8781650056275731136526) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1693419988264583224)) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 1062926487001071624) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 8707755003485306273824) (lf 53332690034775) (lf 53332690034775)) (lf 14167680482238152835136)) (node (node (lf 105014166282383) (lf 138554572824700) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 129751499767816) (lf 4228243487) (lf 4228243487)) (node (lf 1099004218327990436) (lf 8707863098672456384560) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506473)) (node (node (lf 8486285992611741450374) (lf 7379508363183486566428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 140746884644944) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9372026984762366017742) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 792726454291169416) (lf 131956429127776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925327) (lf 6051252710184853962766) (lf 1925327) (lf 1925327)) (lf 2056437)) (node (node (lf 9961593105864873598982) (lf 963877533110681628) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030833321) (lf 1112496870032703508) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134471) (lf 9445525680646158417940) (lf 14430134471) (lf 14430134471)) (lf 70926889607277)) (node (node (lf 101715631349897) (lf 1026927930309902400) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 666607517010395144) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915261587614) (lf 103365099356196) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 9482770504547611443392)) (node (node (lf 106113677910173) (lf 11678351406) (lf 106113677910173) (lf 106113677910173)) (node (lf 96716463925156082222497824) (lf 1071938084570775572) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 909419) (lf 108864805060676) (lf 909419) (lf 909419)) (lf 3473719))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 1080973874617188416) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 7231916388498450808846) (lf 5302181903) (lf 5302181903)) (lf 8389566565)) (node (node (lf 15944596496403) (lf 1026927928699289640) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337380) (lf 1153018270220443696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239449) (lf 130851816718356) (lf 15101239449) (lf 15101239449)) (lf 16980484285)) (node (node (lf 12684894365) (lf 1008922877850550356) (lf 12684894365) (lf 12684894365)) (node (lf 11658900736126696767540) (lf 8707601867903835865096) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 17248821409) (lf 1153011673150914596) (lf 17248821409) (lf 17248821409)) (lf 3211535)) (node (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 1062939681409040420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091621) (lf 1153030364848586822) (lf 139104396091621) (lf 139104396091621)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 13087604776) (lf 10134560903) (lf 10134560903)) (node (lf 7449600047) (lf 1144050660901109880) (lf 7449600047) (lf 7449600047)) (node (lf 184724396580936) (lf 8191246159524894654478) (lf 184724396580936) (lf 184724396580936)) (lf 9298276040562678857908)) (node (node (lf 7822122132367603810436) (lf 139651064365182) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515687) (lf 16577708126) (lf 1515687) (lf 1515687)) (node (lf 15101239501) (lf 7231970441589584003104) (lf 15101239501) (lf 15101239501)) (lf 2105473)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 8191246156226359771144) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426148) (lf 8707746005082144538672) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211553)) (node (node (lf 8412526040113757855906) (lf 139654620758136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910645915652) (lf 1071964472849842244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503584176538449985582) (lf 17180917840) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3375445))) (node (node (node (lf 110512261243017) (lf 878287699444989976) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715618958) (lf 96766418903088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 140747018862606) (lf 14295916741) (lf 14295916741)) (lf 1153058410315284664)) (node (node (lf 14429642887) (lf 1026927929504596020) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 5903597689503081414664) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 10738073632) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002305)) (node (node (lf 14966579343) (lf 1144052856904466556) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 720654015100354574) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365639) (lf 140749300564016) (lf 61029808365639) (lf 61029808365639)) (lf 3309867)) (node (node (lf 26940786647049) (lf 9150449837458353291292) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 1153043559793819742) (lf 44535120453701) (lf 44535120453701)) (lf 9372026984762097385646) (lf 3391845))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (node (lf 10920724715757726105608) (lf 1144046257217454108) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512009) (lf 5903624714399380570126) (lf 13490512009) (lf 13490512009)) (lf 141303419347121)) (node (node (lf 900812294652502150) (lf 954870333587488792) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 167129056133160) (lf 135804585345118) (lf 167129056133160) (lf 167129056133160)) (node (lf 16443416773) (lf 7305649324896429572116) (lf 16443416773) (lf 16443416773)) (lf 8523833435)) (node (node (lf 31338296188937) (lf 878307492936286266) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639529) (lf 7305550239107557474312) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 8781650066171335786528) (lf 69825364418591) (lf 69825364418591)) (lf 141304224751857)) (node (node (lf 53330676293663) (lf 95667980976156) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325179) (lf 891790800940744718) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 108864268189756) (lf 131407143297191) (lf 131407143297191)) (lf 3244337))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 163834346455074) (lf 1080987067548958766) (lf 163834346455074) (lf 163834346455074)) (node (lf 13758931085) (lf 720654011073822734) (lf 13758931085) (lf 13758931085)) (lf 2056419)) (node (node (lf 113261375897743) (lf 131954482855966) (lf 113261375897743) (lf 113261375897743)) (node (lf 1080969475564863656) (lf 882793495881351200) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101255893) (lf 8781532965983954173972) (lf 15101255893) (lf 15101255893)) (lf 141304224768189)) (node (node (lf 10671595667) (lf 1144021520621748288) (lf 10671595667) (lf 10671595667)) (node (lf 1548349) (lf 6936696422425988169736) (lf 1548349) (lf 1548349)) (node (lf 70925010214945) (lf 8781532974780047196196) (lf 70925010214945) (lf 70925010214945)) (lf 3318163)) (node (node (lf 1008894837821505688) (lf 15302230116) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744817) (lf 999887087602483232) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846282987) (lf 122058944790596) (lf 16846282987) (lf 16846282987)) (lf 3195197))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763625100) (lf 1117024661869101120) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714439) (lf 8707655914397899292686) (lf 16040714439) (lf 16040714439)) (lf 7852433461)) (node (node (lf 46731190542357) (lf 1144021519011135528) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 1112519962998456388) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101141145) (lf 7231862355198526914592) (lf 15101141145) (lf 15101141145)) (lf 115457138711704186634616894)) (node (node (lf 12684861581) (lf 1135023667417153620) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187741) (lf 8781442887394336833544) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772475619) (lf 130852890460196) (lf 15772475619) (lf 15772475619)) (lf 3522835)) (node (node (lf 10773348927598900822020) (lf 16107765832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 11812306992) (lf 565315) (lf 565315)) (node (lf 9298240007368016167116) (lf 130855172161606) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227975))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 1112497968739041288) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 999877188910710798) (lf 6107586579) (lf 6107586579)) (lf 2040055)) (node (node (lf 1677910035) (lf 1026927929101942830) (lf 1677910035) (lf 1677910035)) (node (lf 1564839) (lf 792710509358350344) (lf 1564839) (lf 1564839)) (node (lf 16980287645) (lf 107762877497376) (lf 16980287645) (lf 16980287645)) (lf 70927023808577)) (node (node (lf 52231030431759) (lf 1135032463510175844) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592315) (lf 1062924286098538504) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079493) (lf 8781541988576371720240) (lf 134706081079493) (lf 134706081079493)) (lf 3227941)) (node (node (lf 3154452519) (lf 1080987066072563736) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 1062958373106712646) (lf 1630279) (lf 1630279)) (node (lf 132507192058031) (lf 8781713150650979549278) (lf 132507192058031) (lf 132507192058031)) (lf 3408215)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824393) (lf 131952939434024) (lf 97318121824393) (lf 97318121824393)) (node (lf 876623) (lf 7305577264003856629774) (lf 876623) (lf 876623)) (lf 140753663541424)) (node (node (lf 112161729912964) (lf 1116999920173121560) (lf 112161729912964) (lf 112161729912964)) (node (lf 97318524526761) (lf 2023564) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 8707601874500905631764) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 10330428900450345598984) (lf 1026927929907249210) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622745) (lf 8781289765007005958152) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 140748226822176) (lf 140202833862871) (lf 140202833862871)) (lf 141303956250849)) (node (node (lf 53330676293657) (lf 16107421726) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 1062927586781134862) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 12617121852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3506547) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 9150449850652492824628) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 6493992582353198022670) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 10109185075051545919507) (lf 810740296400142376) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 417811) (lf 10738393120) (lf 417811) (lf 417811)) (node (lf 15101255881) (lf 999880487445594132) (lf 15101255881) (lf 15101255881)) (lf 17249050869)) (node (node (lf 12483526802) (lf 1026930679290298440) (lf 12483526802) (lf 12483526802)) (node (lf 33539064504349) (lf 8781370829800298774536) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321377) (lf 108862657576996) (lf 15101321377) (lf 15101321377)) (lf 3383707)) (node (node (lf 1008911880453062808) (lf 123156980039726) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557105825) (lf 1153009474933358624) (lf 106115557105825) (lf 106115557105825)) (node (lf 200118431989860) (lf 129755526299716) (lf 200118431989860) (lf 200118431989860)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 3288719375) (lf 1080989268317077576) (lf 3288719375) (lf 3288719375)) (node (lf 16040714383) (lf 8781496933888400261134) (lf 16040714383) (lf 16040714383)) (lf 16712114357)) (node (node (lf 83417800140907063963435012) (lf 109964250415176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 16577511494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008923978503880856) (lf 8781388857392947822624) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140204578824415)) (node (node (lf 103914654638221) (lf 131955758227542) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021037) (lf 8781496930589865377800) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162520101) (lf 7231970450385677025328) (lf 59930162520101) (lf 59930162520101)) (lf 3227927)) (node (node (lf 99517413531813) (lf 16107962464) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 891816089708183612) (lf 1630403) (lf 1630403)) (node (lf 9298226494919463764140) (lf 9445804931310846591046) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221903) (lf 16577003528) (lf 131403519221903) (lf 131403519221903)) (node (lf 46734814781461) (lf 1152999578523009038) (lf 46734814781461) (lf 46734814781461)) (lf 2039929)) (node (node (lf 84023517438318590189256710) (lf 1135014320159031342) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2023591) (lf 76974941405192) (lf 2023591) (lf 2023591)) (node (lf 138553499156636) (lf 891800692518862880) (lf 138553499156636) (lf 138553499156636)) (lf 70926889394241)) (node (node (lf 12819112095) (lf 1135033563021803622) (lf 12819112095) (lf 12819112095)) (node (lf 4228341807) (lf 8707863076682223829000) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260036) (lf 1062946276331094064) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375401)) (node (node (lf 15503532199) (lf 864785696924631068) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 1146960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773485231) (lf 140753461313646) (lf 140203773485231) (lf 140203773485231)) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 101716705222793) (lf 900818893063913524) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679555) (lf 8707529813608332689422) (lf 1679555) (lf 1679555)) (lf 974931)) (node (node (lf 1216014782356905990) (lf 878297595318222876) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 132503030849705) (lf 999877190588547086) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104419007622332438) (lf 8191147083631627206676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16846250171)) (node (node (lf 88520954912905) (lf 900827140743299136) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688377) (lf 6493920521460625080328) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926440472734) (lf 96768029491236) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 9482770506747171700928)) (node (node (lf 10625756967207516225564) (lf 123156577386536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567473) (lf 81373256351764) (lf 70922862567473) (lf 70922862567473)) (node (lf 893035) (lf 140750105870396) (lf 893035) (lf 893035)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 1144046258828066868) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465167) (lf 90169483231246) (lf 5436465167) (lf 5436465167)) (lf 8121131109)) (node (node (lf 1237139) (lf 954870334661230632) (lf 1237139) (lf 1237139)) (node (lf 1466515) (lf 98417297195044) (lf 1466515) (lf 1466515)) (node (lf 16711868569) (lf 122055723565076) (lf 16711868569) (lf 16711868569)) (lf 16980549869)) (node (node (lf 1279055281669775380) (lf 1135017070347386952) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 68723839311925) (lf 738665111048454152) (lf 68723839311925) (lf 68723839311925)) (node (lf 2105569) (lf 999889283538616356) (lf 2105569) (lf 2105569)) (lf 3293449)) (node (node (lf 11208532131) (lf 16107651130) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695649) (lf 90169349373988) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091627) (lf 999907975236288582) (lf 139104396091627) (lf 139104396091627)) (lf 3178821))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (node (lf 3154436111) (lf 1135039062526099552) (lf 3154436111) (lf 3154436111)) (node (lf 1513262256791076936) (lf 8707745986390446866446) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443547861)) (node (node (lf 99516339658901) (lf 126456924831846) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123072213014) (lf 1466448) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867118911640) (lf 96767761055776) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445881521099733975230)) (node (node (lf 10537312397) (lf 1035951072684589152) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472877) (lf 107761266884616) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162274341) (lf 882802289357127728) (lf 59930162274341) (lf 59930162274341)) (lf 3522841)) (node (node (lf 125906229502117) (lf 16913399932) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 999906878811783236) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291503) (lf 1153043558988234832) (lf 69826438291503) (lf 69826438291503)) (lf 3260753))) (node (node (node (lf 9740205152083657170950) (lf 16644595832) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176731410598) (lf 87970325880864) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1745107) (lf 9445732842930482954254) (lf 1745107) (lf 1745107)) (lf 1693423836756623416)) (node (node (lf 14429642899) (lf 900827139937992756) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 1071933686255829000) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701915) (lf 8781541979780278698016) (lf 69825498701915) (lf 69825498701915)) (lf 141304359002361)) (node (node (lf 122606352326799) (lf 139654084452478) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 130851011411976) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 8781650074967428808752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162411)) (node (node (lf 1384489) (lf 8264952078723155656732) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 14899314782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9372026984762366017710) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 131956697563236) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925315) (lf 6493974567954688507918) (lf 1925315) (lf 1925315)) (lf 2007267)) (node (node (lf 113811198828687) (lf 1116999920441557020) (lf 113811198828687) (lf 113811198828687)) (node (lf 132504104607917) (lf 9932529684) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038151) (lf 7231970434992514236436) (lf 14967038151) (lf 14967038151)) (lf 68727732019261)) (node (node (lf 10805780617) (lf 1035935129564659776) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 81372987424776) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 7305793448880598712356) (lf 1843297) (lf 1843297)) (lf 9482761497348356702400)) (node (node (lf 106113677910169) (lf 12081004596) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 1153002877863591956) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 8781541999571487998020) (lf 16040960235) (lf 16040960235)) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 9298059838636526469184) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449862223) (lf 7305703364793423233038) (lf 7449862223) (lf 7449862223)) (lf 8389566549)) (node (node (lf 29138736029715) (lf 1035935127954047016) (lf 29138736029715) (lf 29138736029715)) (node (lf 93091568025198314593337364) (lf 1112497972765573188) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711852233) (lf 8781713109969049321492) (lf 16711852233) (lf 16711852233)) (lf 9445872513900345131196)) (node (node (lf 1319069) (lf 1026937276360065108) (lf 1319069) (lf 1319069)) (node (lf 11658900736126696767516) (lf 8781388844198808289288) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6913040483) (lf 122056797306916) (lf 6913040483) (lf 6913040483)) (lf 3244303)) (node (node (lf 55528088969251) (lf 138551351017536) (lf 55528088969251) (lf 55528088969251)) (node (lf 9445602264933595545760) (lf 882802293383659568) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057823917) (lf 122059079008326) (lf 132507057823917) (lf 132507057823917)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 1597612) (lf 11208302727) (lf 11208302727)) (node (lf 7449468943) (lf 1144052859924365436) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 108861181181966) (lf 5839167571) (lf 5839167571)) (lf 991351)) (node (node (lf 7822230220957885309074) (lf 878300895061114926) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515671) (lf 639588122027474952) (lf 1515671) (lf 1515671)) (node (lf 16980386005) (lf 103364830920736) (lf 16980386005) (lf 16980386005)) (lf 70927023841401)) (node (node (lf 18144022421519) (lf 1144037463741677664) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971869) (lf 108860778528776) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604253569890156580) (lf 8781532981377116962864) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277089)) (node (node (lf 8412490009117514285188) (lf 139654889193596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 1153029266142658628) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503584176538181550126) (lf 1071986461069115472) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391829))) (node (node (node (lf 756688309476966532) (lf 878294296514854936) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664227982) (lf 96766419460144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 9445804900524521013262) (lf 14295916693) (lf 14295916693)) (lf 2056315)) (node (node (lf 1253401) (lf 131954483036212) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 6051171642093026263048) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 1062937480238071840) (lf 69825498701855) (lf 69825498701855)) (lf 141304358969585)) (node (node (lf 8191210140627843072142) (lf 85772107743256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 738668413609869326) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219110) (lf 7305793462074738245692) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326251)) (node (node (lf 31338833158153) (lf 9298023790048298139676) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 15838838892) (lf 40136939708425) (lf 40136939708425)) (lf 9372022478413690945710) (lf 3457381))))) (node (node (node (node (node (lf 286727) (lf 3457383) (lf 286727) (lf 286727)) (node (lf 10920724719606218145800) (lf 1080969474288910366) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490495625) (lf 6051198666989325418510) (lf 13490495625) (lf 13490495625)) (lf 140753663541484)) (node (node (lf 900812294652502148) (lf 1008913529116033048) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 167130062790702) (lf 1146931) (lf 167130062790702) (lf 167130062790702)) (node (lf 16443416773) (lf 738671708118220820) (lf 16443416773) (lf 16443416773)) (lf 8523833403)) (node (node (lf 10330320810210796666888) (lf 900827140340645946) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639513) (lf 8190993954647226564616) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186958) (lf 9445732852826087604256) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224751809)) (node (node (lf 35736342732825) (lf 98966515908636) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 78074721468430) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846534) (lf 8707755018878469062716) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 163834346553390) (lf 1144046258425413678) (lf 163834346553390) (lf 163834346553390)) (node (lf 1941709) (lf 87970459942926) (lf 1941709) (lf 1941709)) (lf 2056403)) (node (node (lf 927837191354310790) (lf 1144021518340046878) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 434227) (lf 1112496870838009888) (lf 434227) (lf 434227)) (node (lf 14430150857) (lf 9445615752638705991700) (lf 14430150857) (lf 14430150857)) (lf 16980599021)) (node (node (lf 12550660253) (lf 954873085252239432) (lf 12550660253) (lf 12550660253)) (node (lf 35738222026805) (lf 720650712538939400) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585337444088922144) (lf 9445615761434799013924) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3326211)) (node (node (lf 8265006124671624773784) (lf 1966252) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 10738565152) (lf 141300197744801) (lf 141300197744801)) (node (lf 1126030764565946594) (lf 8707863109667572662340) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3277117))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 1135039060378615872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893165199) (lf 8781442890692871716878) (lf 13893165199) (lf 13893165199)) (lf 16980582645)) (node (node (lf 29138736029701) (lf 107214062059566) (lf 29138736029701) (lf 29138736029701)) (node (lf 6936804533563976614036) (lf 135802974240838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950489) (lf 738678305187987488) (lf 16711950489) (lf 16711950489)) (lf 141304358985951)) (node (node (lf 1286285) (lf 1144030866671910996) (lf 1286285) (lf 1286285)) (node (lf 139101174472891) (lf 7231970428395444469768) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 140748495257636) (lf 15504007331) (lf 15504007331)) (lf 3195157)) (node (node (lf 95119098552483) (lf 139651399532616) (lf 95119098552483) (lf 95119098552483)) (node (lf 581699) (lf 1062946278478807088) (lf 581699) (lf 581699)) (node (lf 9298240007368016167084) (lf 140750776959046) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162443))) (node (node (node (lf 13355901063) (lf 13423370312) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 135798813491208) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 9530114062) (lf 14430150867) (lf 14430150867)) (lf 2089207)) (node (node (lf 2080579607) (lf 1035935128356700206) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 846753704886894600) (lf 1564823) (lf 1564823)) (node (lf 138553499222220) (lf 8707745996286051516448) (lf 138553499222220) (lf 138553499222220)) (lf 70927023611969)) (node (node (lf 10551960982613844549654) (lf 1144039662764933220) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4362592303) (lf 1071931485487497224) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079461) (lf 9445624775231123537968) (lf 134706081079461) (lf 134706081079461)) (lf 3260709)) (node (node (lf 6912548903) (lf 1144046256949018648) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 1071965572361470022) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735727) (lf 9445804944504986124382) (lf 140203907735727) (lf 140203907735727)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 101716705222821) (lf 7379508369780556333096) (lf 101716705222821) (lf 101716705222821)) (node (lf 876635) (lf 666610815545278478) (lf 876635) (lf 876635)) (lf 140753663525040)) (node (node (lf 112161730035853) (lf 1135014318682636312) (lf 112161730035853) (lf 112161730035853)) (node (lf 106114751783085) (lf 98415820800014) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470535) (lf 7231916391796985692180) (lf 52232641470535) (lf 52232641470535)) (lf 16980598971)) (node (node (lf 10330428900450345582600) (lf 131954483085370) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16711622837) (lf 9445372551661757775880) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 7305703376888051138596) (lf 140202833862815) (lf 140202833862815)) (lf 141303956250817)) (node (node (lf 10625612834976808796184) (lf 11544100904) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738356162593) (lf 1071934786035892238) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925227) (lf 122058407919676) (lf 1925227) (lf 1925227)) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 9298023803242437673012) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 6936714440123032567822) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450)) (node (node (lf 10134659219) (lf 878300894658461736) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 1071944679626792992) (lf 1482931) (lf 1482931)) (node (lf 16711950551) (lf 9932767252) (lf 16711950551) (lf 16711950551)) (lf 17249050861)) (node (node (lf 12483543186) (lf 1035937878545055816) (lf 12483543186) (lf 12483543186)) (node (lf 68723570860085) (lf 6493992579054663139336) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821471) (lf 8707755005684329529380) (lf 17248821471) (lf 17248821471)) (lf 3178761)) (node (node (lf 1335331) (lf 16107552814) (lf 1335331) (lf 1335331)) (node (lf 141300197728417) (lf 846766899294863396) (lf 141300197728417) (lf 141300197728417)) (node (lf 200119438647402) (lf 130855037943876) (lf 200119438647402) (lf 200119438647402)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 7449485359) (lf 1080987070099095636) (lf 7449485359) (lf 7449485359)) (node (lf 1071978770998018190) (lf 7305793436785970806798) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980549861)) (node (node (lf 83418980732527781374738436) (lf 116561320181844) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 1153030368271532102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867253227672) (lf 7231916398394055458848) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140203773386943)) (node (node (lf 10805813389) (lf 1135024766928781398) (lf 10805813389) (lf 10805813389)) (node (lf 106115557138589) (lf 7305793433487435923464) (lf 106115557138589) (lf 106115557138589)) (node (lf 55531981545509) (lf 7305757426680649449520) (lf 55531981545509) (lf 55531981545509)) (lf 3375385)) (node (node (lf 95119098552453) (lf 136354475212896) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 12617613372) (lf 1728707) (lf 1728707)) (node (lf 9298240007367613317292) (lf 14898937936) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3178833))) (node (node (node (lf 9740061028098481635332) (lf 15302418532) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384938639) (lf 1112519958971924488) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 122055320911886) (lf 64327135043605) (lf 64327135043605)) (lf 1693423836756623476)) (node (node (lf 10671562903) (lf 1144021519413788718) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 999876092217769992) (lf 2023575) (lf 2023575)) (node (lf 138552693850268) (lf 8191246169420499304480) (lf 138552693850268) (lf 138552693850268)) (lf 70926620958785)) (node (node (lf 14966595743) (lf 1144040762276560998) (lf 14966595743) (lf 14966595743)) (node (lf 4228341791) (lf 8781650052977196253192) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260004) (lf 1071953475720052784) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408169)) (node (node (lf 15503515811) (lf 7084333436405832597532) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093634) (lf 129751768203344) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203773452463) (lf 9445804952201567518828) (lf 140203773452463) (lf 140203773452463)) (lf 3162463)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 131954281644096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925325) (lf 8781316789903305113614) (lf 1925325) (lf 1925325)) (lf 811091)) (node (node (lf 1216014783430647814) (lf 878307490923020316) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132504104607919) (lf 792714901700608020) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248573974) (lf 96766955749396) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1144052860663447738)) (node (node (lf 10805780629) (lf 954870336271843392) (lf 10805780629) (lf 10805780629)) (node (lf 12416524441) (lf 7231790284410349322248) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621446814) (lf 8781442902787499622436) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9482770506747171569856)) (node (node (lf 10625756967207516225560) (lf 125355600674856) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862567457) (lf 999880490532716564) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449960547) (lf 891820483728162884) (lf 7449960547) (lf 7449960547)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 1080969476167958586) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 8707601871202370748430) (lf 6375989319) (lf 6375989319)) (lf 8121131093)) (node (node (lf 1728659) (lf 963877533915988008) (lf 1728659) (lf 1728659)) (node (lf 1482805) (lf 1112496871911751728) (lf 1482805) (lf 1482805)) (node (lf 15101239497) (lf 8707863083279293595668) (lf 15101239497) (lf 15101239497)) (lf 139104664527037)) (node (node (lf 10805813397) (lf 1144024269602144328) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311901) (lf 8191093033839028895752) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843361) (lf 11006509092) (lf 1843361) (lf 1843361)) (lf 3326217)) (node (node (lf 15235063971) (lf 123158187999296) (lf 15235063971) (lf 15235063971)) (node (lf 141300197630113) (lf 999889286625738788) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127639781) (lf 13288210502) (lf 139104127639781) (lf 139104127639781)) (lf 3195205))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (node (lf 7449468967) (lf 1144046261780856928) (lf 7449468967) (lf 7449468967)) (node (lf 184723389923400) (lf 8781532962685419290638) (lf 184723389923400) (lf 184723389923400)) (lf 16443547829)) (node (node (lf 117110136316053) (lf 136352529481848) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515699) (lf 2023504) (lf 1515699) (lf 1515699)) (node (lf 6376087635) (lf 8707655924293503942688) (lf 6376087635) (lf 6376087635)) (lf 9445881518900173848766)) (node (node (lf 12684861589) (lf 131956429316192) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472861) (lf 8781532959386884407304) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328208785445) (lf 8191237171017337569328) (lf 64328208785445) (lf 64328208785445)) (lf 3490077)) (node (node (lf 125906229436549) (lf 17047617662) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953868501719538221060) (lf 13154484292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503584176538450182222) (lf 15838576720) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293521))) (node (node (node (lf 9740205152083657170948) (lf 16913031292) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071953480082833550) (lf 87970326437920) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295916741) (lf 129751902421006) (lf 14295916741) (lf 14295916741)) (lf 16712114361)) (node (node (lf 10671546503) (lf 954870335466537012) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 1152998479548645384) (lf 3825639465) (lf 3825639465)) (node (lf 53332690034719) (lf 9445624766435030515744) (lf 53332690034719) (lf 53332690034719)) (lf 141304359002353)) (node (node (lf 10671546511) (lf 1135043458626453624) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 140746616209416) (lf 8523341855) (lf 8523341855)) (node (lf 1099008066820014244) (lf 129754184122416) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195179)) (node (node (lf 22542605918217) (lf 7379562406379015110684) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 1062971567246245982) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8855513644349823500462) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 828759099802173576) (lf 136355549380728) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128656686547138) (lf 6936696425724523053070) (lf 128656686547138) (lf 128656686547138)) (lf 2007219)) (node (node (lf 95668115988614) (lf 954870333990141982) (lf 95668115988614) (lf 95668115988614)) (node (lf 132504104607913) (lf 9933086740) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038103) (lf 7305793440084505690132) (lf 14967038103) (lf 14967038103)) (lf 70926889492541)) (node (node (lf 12416458905) (lf 131954483134528) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751533025091634) (lf 8781316786604770230280) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010329681) (lf 882795692287361060) (lf 70925010329681) (lf 70925010329681)) (lf 3162371)) (node (node (lf 123708011454623) (lf 12886310976) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 792721504743063584) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906726115) (lf 9445624786226239815748) (lf 15906726115) (lf 15906726115)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877965025444) (lf 1080980471687053376) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989263) (lf 792711605111881742) (lf 6375989263) (lf 6375989263)) (lf 8389566517)) (node (node (lf 46730922074131) (lf 131954482937896) (lf 46730922074131) (lf 46730922074131)) (node (lf 93091568007182266614972436) (lf 13154803780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295834777) (lf 9445795896623801139220) (lf 14295834777) (lf 14295834777)) (lf 2089087)) (node (node (lf 10537312397) (lf 1035944475614822484) (lf 10537312397) (lf 10537312397)) (node (lf 11658900736126696718364) (lf 792708306576998408) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15504023779) (lf 8707863092075386617892) (lf 15504023779) (lf 15504023779)) (lf 3260687)) (node (node (lf 55528894308389) (lf 139650862661696) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595480224) (lf 891809492638416944) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091565) (lf 8707863110767084290118) (lf 139104396091565) (lf 139104396091565)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 13087653934) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 76974941167624) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107603027) (lf 8707754993589701623822) (lf 6107603027) (lf 6107603027)) (lf 1040503)) (node (node (lf 7822230218758660702340) (lf 878307492130979886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023609) (lf 666609719791747080) (lf 2023609) (lf 2023609)) (node (lf 15101239453) (lf 8781496943784004911136) (lf 15101239453) (lf 15101239453)) (lf 70927023841377)) (node (node (lf 34636831121423) (lf 1035953271707844708) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905906333) (lf 8707754990291166740488) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681093) (lf 8191246178216592326704) (lf 130307497681093) (lf 130307497681093)) (lf 3326241)) (node (node (lf 8412526037914533249156) (lf 131952939302936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 108861047046214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507192090855) (lf 1153052355081388112) (lf 132507192090855) (lf 132507192090855)) (lf 3490133))) (node (node (node (lf 900803497552822404) (lf 878297595049787416) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 135802840514628) (lf 1450033) (lf 1450033)) (node (lf 1745093) (lf 7231844334202947633172) (lf 1745093) (lf 1745093)) (lf 8523849851)) (node (node (lf 18143619768341) (lf 1116999922052169780) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543129) (lf 6493893499862860808200) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451415) (lf 1071944679627030560) (lf 69825364451415) (lf 69825364451415)) (lf 141304358969537)) (node (node (lf 1318945) (lf 11543969816) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 792711609138413582) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238163494748198) (lf 107764756545596) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440943)) (node (node (lf 31339370061833) (lf 9371810766343270563868) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453641) (lf 15973056622) (lf 44535120453641) (lf 44535120453641)) (lf 141303419363565) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p25575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b2768c68f06453b3e1e8862e9d8700cc0454ebd828e04aa6e6c13902511e9642187a49b173aac0d54cf39c462032631c42d1b0d312e0b58ecc9847090c4d34c0d8116023c01e823e90a3051c04547b980b2028a228c17b0141102e0bd8e36867720743d340c7881a10d44288cf318be312c2d784350862316c063816f1845031e409881d0f4e203c421875b086a10c462d815b07262e14063813102663034058803b1b0604b4631831d0a4a0cec0cb82b701fa0362063c435102620745c284290862316c1c987a7102220c43dc880f10861d6c0ad840b031e065419f851d08a214946318d83181a032406383d7189e051c6c4c47f09d1360e21481550a563a22679ccf319ef10c46de4cf382f621423aec81d0eb933be3c1828697671dd44208780959f003c00c8ece90a310d462e843310a210c42168acf1b06362c5f28d88959f2b3c219843110a22eca630c8051072213a5d9c42d1b0e2f9c5f48be517c12b3e2188dbd19e20e4c219885118c210b42068429176637346e585af101e210c3c182870492029c00b801b083e169475e8acf0d9e0c8c0974bb3885a2ecc3648dc498c310b463083931d86210c3c18ec898c310c4219842d19ee33bc67a8be58d922ece295851890a310345f285af0db610c42198435085a2ecc6798c6118b6312c1ca88511da2308a428c4350862316c407884310a210b429286f10d7e3af2768c5310852053c28c84e909da1b34765c6510d7933ce6c2840d17ca16bc40788430f0610b41ca8ec8976710d45c2842d17663b345754bb3881a2f942d78813103a1e9c40788430f0609fc2168bcd072a0a2c14381f503f609245d980a7002e003c00c8ed097cb10d42168c5f17ca33cc6c3c0a1001e3b1a679cd87072a3b2c36d827f077e33cc29289b69da33b3c09881289d9f0cfc15b824303b13b3602c80a09d9710c42948dbe9d930a1c12480a49d8f10a4762c14f01153b0e407840d0b5e2f92760c45b05163afe3c387d69d7b14a428c4ebb8cd6199c28d4eb98cd6199c2894eb785c618b42c44eb588260282759c6090e393ac60bd85189d5f120c0ab84ea9d5b1b2428c4eab874e0ed41784ea9856a0acc0114ea78d3216ba3c3c7f30f0d3a960ba85149d47004421580909d4305c40b982f09d3f079c0e748158fe6205274ec4250121393620d85148dab199c1c28e4c8693199c36a42c9869a1a3c35e41c985620d2416582c90082072405880229d370abc06a830d05951ce639c88410e5d3a6629684ec8f9b1f342084e978f6e1f4274ac53709d91cce41887329d2711ac2734e918e763a3e421880e9d1b192c33d484d86fe1c0c1e0431f85520c7a425c84d10953a2e17383c08f6f210c3db4e89890613a2743c7c510621cf2742c0c905791e8642687a08ceb197433a4e83870e09ca740cd6b1ac20fec6ac41ed83da162a73dc37b1cf539fe0648ca29cfb03ac22e84948a1b199c28686d505ce128a73dc1eb052609ca725c6651c9539e624e85149cef04740d34e7588ea18ba739c3890bce07ac13e4e718cca0c647254e558c9e3952737c2e505b2087a736c31106fe0a7c1dd4e6b85ca086233dc665063219ea730c6650cf5381e06b84e88fc739843f1479384060b54703876c8e571cac3c942bd854e0af2734c6670d161b42733c8350fbb211c3ee4e659cbe042a731c2af06a20c2432982ca9c9f19a47274e61909a20ca72dc3050cba396a3b8c8230ee11ebe3d78837907220da72fc72910790b3e15782ce9cbb1a2c35e4e5b840e19cc72cc771104620ea72bc2af06120b2a72ac5bb0d791ec639587b09ca701f420447e98fd2201e41188069ca319943248e4f05b619ea412c6650c9a0c3c33d472d8e5a209430c474f9c7e1d3a727c53f0b151e36423878c9c9b1a4c36a47958e5a1e5416a4801909a200258ec06d1639392e323867a8f5b195c166439b8f5a0e6a3a9c11d01051ca639487529c930ac433386930c5d391e15782c8859b0abc1664e458232020a721c801109a1db2720c5950b5d38fe42687e29c7b1a2c369427995da2ba41fd8aea84ef09dc17282789c7714dc08b8e39829606b252dc1b503e51d2e40e874a858f0abc16345778c4a15ba2b8c66903de151c2c443c38ae218742bb43bf87860b641df4a59948a29643708a5a9c6f02c40944e35829e0ece01f808a874b0ecc1d282f09c6712741f84e31847610ac01e808c9c5f2044716c8310f7138ae17283ba892f198c24b4df3885200ec0aa808a8eff00fc6f9426384c60b543bf88390f310fce1e683f29c5300fc212808c844308b4046421b84360b6c1104e2783e214fc2c44e258142028c040807f01f20e1c18b8df69c4721043ba4e21878a15541ec477b878a155401883d88e4b1c943bd4e1f8b3a107a70ec031078a0f640e28e1b8f7a1da63f987688eef210c3bb4e1984a6025a70bc0971bf737ec3bb4e15806207ec1fe8e13809e01ca708c59b049e0892707c3170431383642388268f8321043e04e0b8b2a16b2704c2d50f16381e42687949c0b08440404e0380aa025a37cc38b0d161be2700c0971bff10341124dfd90821ce26fdc8430e751d9641887649bf3117424946f98cce143c37c86d49bef19a40f682f09beb11340534df3884a0f822f7c6670bde16360f8858c9be314f42ad41cf8a7a15f20e3c1c7039e008a337c65d0cdd) (q (ReplayFast.packedGroup 6 0x1e6c16a47458f320b52390c79705a903b63a680ec815b1d14056400d8e420032393c72700191c8e391800c8e3f1c7c0064e038876380a0f6c66903d938f63338e3c9cdb1c0c7364e278cd2389a1fbc3cd07ed0fbe1e683ee8da3199c36846d98cce1b62369c6670da511a61e7846887bf0f2c1ef46d78cce1b5a165c2af0595162e334858a8b1b19a42c645878cd2161a2c4c6690b110fd61e683f487e30f341f843dd87960f721f1c3cb07c50f861e583e083730acc0dc44a38cd6128a75bc3cb1e19360e2268d828c47188c75b47058e0a39c23bfc3cb0efd207623584e88fe320743f84f11880a01fa787c7b70e613c360228421090e15ac1f14f0b8a6e3622784c445083d36262108d889cf3110c73c4f07882613a252dc26514b53c160b581290352005c05a83a30762027c781c26505e1207e3f9881e9e03108477fc3cb08fe0f8a77ec6c10bb53a96225852d1d493bee08e81ac9df300e421083cb08fe101c1ef4edf822a3b7a77bc3b11de13bd6398873b00e2025407e815b03493bc602d8ef09de70e8c13582a29de301741784edf9dbe036a777c3030f253bae224852d0a293b7e00b807c9db7390c1014ec99c5e16b2744c429029e3b0a266c46b091a03f429b84cc8e6f1eac39b4e35884238d2706c48d01fa13326efc3ff08ad021e28f8458810b021400780869bab193c35e4dc98796108423f804507bd078e16a86191c1a1e5a0edc1e30026076a6c1c06304de028a67cc17705e133be0018cad800e01ba3cfc2d50f661e7a634c17b09c131961e7841e98c70f2c02283e097cb0e646ca4acf92322494371892089c31384094499f82d638da3bac99f0ee926de02c803500f9204e76884ec901f051c2744437937e26dc37189ba867b0e4c14340c7818e10bc6c680c7067a10da402c11d035510de217843b18cd0cf619e816b067a318c21b47a79072201221bc33d02d6031c7798437085e1e9c4078beb17de10b45f28bf3085a103434f85af102e204c3c4c7ab0f11204e09882870492029c00b8128901f0e546328bea8f4f10b476680c7085e2bb40638c69085e10dc6e7842f1de610b45f28bef085e09fc216840d195a16bc4078813108620743c187a7050e0a2c12481f503f6029c5678bb4995b10bc34f8bf298d3031c7798437085e2fac1ca842f18cb10b45f28bf297bf04f42754ad388ce18ba50bc5291d110cf6063842f067a3632413c8270c3127b601d813f016203823adc01903b917b600c81d88bc304bc270c01701410cf6063843b086e10bc216840d067a147427084290bc217b46ea8dd118ca33e434f83950b5e203c421875b0f063b240ad8195026204cc65680b10076120c096809109de038432982c88bdb14a419e45e18a6a0cf2270c43b085e2e1c2178bef085e10e477b852b17460e4c13f842d02f60efc05284e1026204cc71b8b9489c317b41218a17119627b42f084e1083d17b66ef860b0d3e27e42718a46867b031c21d842f04fe10345ef83bf19de10a42f68c69184a31b41c9869f0b5e204c40e87a7067a04c409984ed09d2303c32880b115231af4547c68f02590cf6217843b087231ac5478a91085210b419e831d1b0517b6677842904fe0efc21b842f081a17b46ea8dd119f21a7c1ca85af102620743d38ad3026204cc7778cad007602c42748091025a19441644ad3886e10e42178dd3085a0cf418e8ad315a210a46c1c14713fa225c09684e9083e02dc3288eac8bdb33bc13f83bf085e360c67e8393085e10e46ee8429085a05ec28c80a50bce17b448f841e9b0733bc216840d1b060e4c77885af101e210c3c18ede9b0710bc67d4cef887610bc77b8b87085e2e8c5f7817b072609fc21c842f085a103405285190492360c34f85af101e210c6774d83877e3b6c6ef4bdf818e10e421d8437085e10b46c18dd118d22f7c6ee4d83818e10e421d8437085e10b42068dc90b5e204c40e87a71dea10a47758a91151e31946358c250726360c6078133067a0c740a3812d09da007c05b86ad1dc13bae77c8eea9d930e4c7644ef9881a16bc40788430f063be41c9842d1dbd3be621c842f085a2f7c67f4ef5818e10ec2178ef71dea2e1a77bc437085e2faa77ac0c71de610b45ef4ef3887210bc5f84dc99b923bc634c8eec9ddf04c42764eed88523b8a6e4cdc9018d3bae21b842f1b9d37262178bec9b77203c42187d09b7311ac27740c7818e36123a3c4211b7101de421874680eb01dc00080749b730f2c2738487106f11ec770474990621d223fac8370fe9267e42087b48fcf20e43f3432385620c8a063c0c7133e37246dc869f1dd636ea606c429181937264cf8431018e37246df84310d3e3704775c4290d323ba60a38ee78a6a13b2772c1990fb21d7e3d5875e9dc7051c2764ee1883e3ab62d285a30c5d37264cf8429018e1a640a3852909d933de1c9819498bf1a645f4c13d09d9267e67b899f1b6e14b413f842d086a10cc5f48c5f1b9205d405285190bce308a5f4c43518ba031c34f8433085a05d45f48ead17cd2f7e0bd8be4933f267c21a8db6933f33dc5ef8c5d086609fc2168cf107262f9c0bd8be5077e090c4cf4edf850e09240bd80a49dbb0b0c1784cf799ee36da76dc5e70486285a76cc14b09d130360a78c0c818f031c6db4ed7803e107a76ac0fd01b53ab62998eac8d9f1b3c28c4ed38162) (ReplayFast.packedGroup 6 0x405629a9014a07b1a642734f7b82723dea81dc147011d088601e82208f4f1e9c3f3857d0c2e124a81cc41b1c9b3934289838b0da540de0d981e9044940be79088229fbb3f7471b455b840640bc2ad50359f2604a2819c17503553c1609e8f04a06304f4274502f8fe61dba816c52b202d40ae01d815501213e360138f8ca05311d42408f7ca04f04fc71b5025a03211527c3c14f1f0d408e18e812c8223047c08882f09ef705bc0d24f3d9e7a1cba2e4c5cf0b921a347bd5021889605d40504f818d5e3e0280fc1b10019407679e87cea0371d0c3ec476b8ed6205a80cc7370fb1405e36484490a25405635784e6838706c40e150138f8a1f4a7b7c59d0c0209b42268d831ede1722808c44b0a29403e0ba8ddea01b0a1404c900b9bfa1e02804c52b09d9401e21f8161013140161268dfd1c463864801c0071fdd3b861e68ee08eeb00c43ba8e209e2737f404c41d58cae07523cccf130f3140061ec87bd0f7e1da439b81c31c37001c03949b7823226da1b6ce1b0385098e1b682629ee310e47b84fff806215541ed4ffd8b2a1e5a7fdc055087602527fcc4a107e13b5601583d700e211ac76a4a1782aa285a7fbc2eb02f907560ea8e469feb16542084ff39d9a0e1c3dc4ee1888a3b827f8c25301313fbe2ca82249f2304b47c881289fdb10147f5c44700be0fcc41583f09fd3017c1e68405103138662208e189fcf10a44284fe585f619c27f1c25d1c05162624e8589083e3f862a283f68b1312742c483f69f7b3ef40944fdf89da13a4328868d0c5d17a624e852907ee17a428943858d260e143694fdd870604b27edc23501193f667478f989faf3c7c6fd8e029fab11fc20183de9fa715547cc4fd18a52139a7e7c12102260bc27e6c64f0add3c0e0508f0301453f2e18682ca9f930e041914fc782323f1602c8f0c9f8714a42744f03870e3c0a7e0c03700b238127dfc1431da53ef60bc841f025a1a5419141cb8396008a7ddc53509cd3ee613880a49f6f166c1124cf982f233e27cac0b11f2a38da7dac7df0f8d3ece7be841e9f2b04b40bc8f948fcb117424984730fba1f927d8c0b31f353ebe420812e9f5b00640ef42078f2a1db41034fab9bf602627c4c3cd1f113ea60ad80949f4f1d7439f4e45806a3912429c14310a53e9601b807e9f4701a41784fa1887e058404a4f9f816200d4241811901b53e761c183229f3712642344f998b2216b2245c4270d6a122c2774f978b3a3cca7cac7b309dd3e4e277812d1f230e0c3d94f699ed218ba7c7c04900e13e3608180709c0309340d88e00817b06c40e080bd0e453e2e215823b007a02427c4c59d1e113e1e2158235011d3e1606c865901b53e0e2268d831d423b327c0c53909d938ce2268e329eff04747864f7d8b423dee2cf862e9ef3036406d86591c8d3dde0ad81289eeb0fb412485790bed3c7e2cd81b11e3d038e07181c09ee718bc2d0841e9ee3166c2084f6f9c9e17da7b6c46b0a6e13a2631c42318c51ce639c806e9ed713040d64f69816611a27b3c01d03b9318e2b48c6281c70adc06ec0e3002203727b2c11f03593d8e353862e9ec3109c2e28f5f8d6a31963538c650c5d3d162ce822f1e893d766fe8f4c9e0301142b48f009eb711347664f59880e01fa7abc2351c513d5638e871b0d161b627a9c3850d261b627a8c53f0b113d3e2ad87fd0f353d361268e029e971104634c25d18d13d26209841b0b911d36403874c80c3028403082f09e8f16747a2c6010b913c8e2208f229e873c3c1eb4f41823a01f2242c477090a18ba79fc46b019d3cf66fe80949e7705b40968f398f663a5279bc09b1bf6089277fc03f08523bfa79ac1b104493cce224841e9e6319542b74f2f80be008a796cf0f07b1211e1268e17108d3cae209808a9e5304740424f259e4a0892793cef100f93c963be87cc876710941d94f2380923862790c7fb10053c7e12e82249e3b111c0328249014d3c6e0da80229e330edc30182a29e2f158c2b5862e9e2b192429f856e8f631ec430c4f13903e1762786c037042201f277bc3a31ded3b463568eac9d3f108473ec04309120f8a719c26d0145389602480949bf311141f84ddf84da11340524c698092025a4cfc44700ca029a429c0b101b5211e2ca824d044d210e28c88418d260e14191483984a6380a418c59104a6176a417c20d042a0bc2416c44700ca0282409c2b1102520ae02c8e24905310bc6ef46cf88921b3a413c6631cf9208e3308e9e9033110c71941cf8cc2073a2bfc6610afd15f6330857c87af0f141eb43db878a0f6a1ecc3c507b1124e33184928fef198c6fc46718cba19c2339c65d0ce5125633184948d8b197c36246c38cbe1b0a1f4c3c707d10fb61e383ec85770a9c15d42bf854e0afa1f5c3c707d504de09b899e8f670ac476847ab889631a2056c7b301591d563d987548f3b20e43ce474590721d12393c7ab0e4d1ea63d587a88efb1eac3be476b8f561daa3a1c7ab0e8510464218410801b210c006476390861d8a3f5c7f70fd51f7e3fb87de8eaf1fdc3ab47fd90461ff23fdc847104d1fce42387fa8fdf1fcc42940ed906203b2391c8310e451f1641887c48f2f21043cb471f90821c7a3e5c84110311f2642087ee8c3320bc30c47c7905a18623cec8290c311e6e415861888231f2420847998f9610423cbc7c708210b563ce82d48e9b))) (q (ReplayFast.packedGroup 6 0x115c39387d89d3b00fc74e51ab855a0a9c8d4c103019938de0a18e36a34f013c85751a5885e0ffc87851a3884e1aec8d0c14909dd467e74b84529fe708f40464e05806e381276fc0351dbd3cae02c803301163cac2098ff2a33b110c20f519b87f61dea8ccc7cf1bfa1f443bb824d2006443a8cbc7650ef13bd60248ef4a303109c2744f1b8862460276ecf1b1db9409e0248fa09dab050c76a4ecf879e3b3a7dec011002a3ef27c9c42902aa02c47c99026a32b013c7c65193a1f220a28c8c02903f6445a41bc3cb106d463e2a48f98a31b019440c518b8a1e0d228c4c13d1e153f562108fd4901f10a4407436d86da0f628c3c1fb009200a47008072a30b1ddc7f7518383f644628c0c52108a941be1fe906ea2ff00fc23f90eaa2fb10fc04a517b828e3a8c0944e018e5e37f439887771c0137fe1268dff221d17ee02c8e328beb17ec20d85f49e370f340348f1a86c31b5c36a837f06c145e634186a0a2ef190c15e4fcb89f6043a06bc65901ae3f2a862c30721890e061c08272a2eb18fc15e5173861245c63298e46a2df1e8418f516d82a242da8b5c683063d45a61c486d6a2cf1b84362c67f0d893eae2208fab1e3d459674b8458a2c71a9c88647af8c661eba8b0c54908d60f6a85bc6b309d91a1e34386c48e8b180485b41d38616195c0e982cc80a301440298744a2bf0df41de515d861e0b2a8adc30f0c9a391a7bac43b1ee945661ad84eea2af212c3b651558d76172a8a9c86d00453ad60b581391b9a022c00b8eb4a0ef0e1c83b515186a60efa8a7c09920160a1a7adc16b1eb5453614282fd050d452e0a38090a29306c470851478d7218ba870c04b21c145160328022a28712842c282f0a2733c8c1299138a283443c89fcdfd214544f6126913ba21e44e68058284a26f18bc75683d11e653b960818ee4a26b00f411b808ca26710742fe505f8b36417a898d01908b5445e02783ff222e20a26c3c44b02ea361a897c30d058d43b608190eca25b0a143c187870eee1f5c112840d08ad442e03287d72216207c20785d6a25712748745129802204b2893c4ef096e13b2892c26d20a5448e028815d01293cf679e80708eb7003c3ad51218e82207c2ed511f803215c41f9511d8efa208288dc05f07e5446621a804908ae445e80c8072a22b1c9411451138852051c7614169816a05a40945111858a0762887c24d012d44362b385610c5d442e22387d70f9e207c3e485090a0e056c24680a707ee09242bc85dca21310c422c436f85520dbc3cf510783ce14f42bf510582be3892881c43308b13b5e1908ed68a2b10ec28a51018b2216647a7484f909e1b127bac0551bfa1f047ba80969c4300c471087bd0e4a20542aa81b10b2a387483685b1056e0c7434c8362a1ff10ac11e808ea1fb0e4c14550fb8b2a116487ccdbb0b5943de015840107ad43d63dc8ff39fe641da2c9c53d0b263c840e745158f8237f402a906f012a123428a50f3a06e073a2dac4270b6a13ba878c04f07d936e634c8db8a1df382482750ed83f601d2826c175105920661e68403103140561e688189f47109c80a426384c608a2168c2f92099043e07587f6820f043c168810680cf019c7d150eb884a0f7a41fc83f0ce543a62218512a1cf00fc1f150e5809210d4812d02500e1438e02783fd00e1438602687949cb3080c72c8672a1bf11742394f09879a3c220f1c53d03c54376032844707e1436e18983bc9daf3b5c09643dd88060f7286cc40108a93eb60078faca1af10cc22b50d588420f8a7cec12d1f3a04a2869c01d03bd434621d906ea19f10d422a50cd88420f72865c429029e023a864c6bb0d7215b2863c15701b9431631b8670a187143c860c38b0dad42fe61a8c530aaa31da85ec42902b2024285dc9b313720c9c4da50b9808a0f8a85bc22f208d42d61fd8acca16700ac79690aea1631ab42b750af880200ac03850ad886a025a855ca6b08022afa854c151214f1acc27550a5826213aa851c7cf08ad42862aa8bd6a13f1f4422b509d8bfe411a07ac0f50045426e0798022a1332ee42aa8bfca12f10d404c409b80aa10ec04d50959d2e115a849c02f07ad424622b802f20d13f9631c8fe4a11f10bc22b508d8cd2199c2f9508b805242260248072a10f010406c5085850e402c70150838b2210cc3cb450b82b61234285451582b61452840c03300fd41fe2148bb89df70edc77d507d89520fc283dc05507d941e61c382749c1f01fc04081eb1c1d41de03f808103d63f3a7edc0331fb541d60ac90738462023a10ec317043941c609e8128a0df01541f54f3b9e7604a2836c595045141ae02783eaa0d33a5c1eb5067801e005c0a3812d025202442768383069a1eca832c07f010203bc4174f2b80663cac3dc479b8ee21e6a7edc42b1fb5418e0f382048b9f20940ec45c78b8e105c2e7506180da396a361c1eb04311a36346841e86eb0dd4361505f849e089a82ec3fb08a9416e1e58421083d4166214814f09d1415e31c8672a0ab068c1a783bca0a7019422380a2a0a319fc361504f8c7a0bfc19a8e848def1bdc1c485e71c79397e31b81091cbe19c21cec6e106d60e7274dc35d1d35413606481088f5f1bac18086710f5e0e72825c40d0fa6115a824c43508ae406c04b50478b3a172a822c68b0691410e8098828a08308b4048503f8d82295a36cc38b0db1) (q (ReplayFast.packedGroup 6 0x92e5438a8b037601ac40f87b70eee3a3c1e285951c1610442d7824b049e418c70885db000e2b5627f83ea84971a042a5855104960f5c00083eb07da1e762318f2121e5092e340845f0ff61e7439688030f461f6c879847307da001c7f7906d04960c7c0998cf684e301641e6827100663aa47f6482b8b2a3cd22f5c77b00621554716904b1d91135e2c88ec884e32a242028271088e17ac5dc4271888e0f348938271080a20aa138cbc509ae2ea422380590bbe10147f483f317ee15e42188f1b0fae207c1388c03158f166c7954271888e016420283f30b0a0fc425083cd224e00dc6798083042637dc67c827094cf056c78e4a65858a431a138c271133d1e660a18e37016203840bb81791db9135e26b87d715a9135e26b8405088e01641f985791fd201ac5458a8717ea1e645ff44d7888e016420283f30b0a1e1c40a83cd224e00dc7f483c50b2a382c2d78a8b174e2a1c5fa8ad50aa2152c21887cf0f2e135c26c8cf30e5a020c42281f521fa0a2c1cc86a08bbf177c85a91f714ca299c1fe8ac694cb10041fd8a64a3ef111c8fb50b58bbe2b5c335866907f201641fa90b4a2af205470545e1889605ec2f0507b8d3e16ba831c591103e1e1c40a824f0b5e176c2ec8285050e453483d915720c542ae1fd8be295ab2e9c7f4910917e9177e2ef8ad507a60fec8558acb00b20f347548033151145663b585b08a37146c25885189f27093c2ed47a98f52205a4f6c9ed027e10a481591591f25483624191731f25206e40d85350d461ab473a880ea417120c7c9514b8852452a410c595104148161cc85230329429e0a48535214d441e294842902b213a2410c82120f1390e127879921f60a148a691071c86418a900c42923df051c2774fb9828a08fa774c133033133ce0908fcf19f23ee2410ccf31e69206e2148ee88f33093c2c883c5087a1e642ec84d709b2206c4108e8f0eee1e247e985ad1c22453414285510a9606cc3cd8204a3d714d440750798aaa16b27f5cfdf083d20b6416907920a53cae12785d88bbf0fe42ef8447089611347f58bed21ea051c7954125824a008a7f5c60907f20f1420083fb23de2d745f18dc31b7a371402c80331e561484881807f139a04c43e787d901fa12c4841875f032214044e545df8bbe0fe47f58bed105643d66db83fd16c53fae1fc840107f62d745f1882b80b200cc87a45df87f201941f883f30bbe3fac5f6882b0376086c1e983c31bae35ac5b1855503f6265a7f5c06507f210042f58b73165247ac2aa92088bd706ec03283f307e220ac5d38bfd21323fa490245dfa402177c1fc806507e6414c416838703e209d42f5920317d9177e1fc806507e60fc42008feb0bbe2bc27f5c06507e60fc47f5882b143300dc5dc45df87f210045b98b2923d610c429090fb07aa286430485df2405286650d84a51431482621892078a4243ea902c59517ea43e687c9108a4030fe403283f3105a414c0f8838704ea17ac90292010486480e2148f08a4034804200920315e148069008beca40b01941f983f11fd620ac01b8240a40708dc59c5201846e34da8ffc3970329449e02c80371d51075e20991268397075c0e54f6780223d9a8fec2af056607828fdc3cd0812219a8fcc065105a05c478151f78cd219ac03283f68b6b109c2e385b50b993ce60b5813d025204ac00b8f3923eb09a40b9809ea3e701e404251f1885e10c45ad51c78466471a84dc6bb09d915c633483f680f3414c134882d088e17ec02c82150ae201e41f983f10c4603e46fb4571842a414c1348265105a111c1e685fb00b23aa47f591c307ee19a42b8909aa3df0fec67851ed846645527dbc1b11f6d3dce2138f72a3d740545b551e9884e139a4eec41313b9479e21c906aa37b46f478d51e582063e3400280cc8583083c1604363855e0ac41b151e3856a0ac409651e1886632ea00ec4010082076c0f081f5003a421c07080fd08d601d478790f6a3bf0fec22b51dd8f6604b2847c3fb211d476e09e8e94a3b314742744451889611428ebc51d1d25138609e816b09c14756109807c828302c40a08041058a0382884c5212211474e21386bb02a23a528e8c3d71d2f3a5c22d477d8efa1f628e7c44b02ea02928e6c015004207628e5c16b10590b0616081da9c8f104c20d85cc8caf195c72351c98c3618942b940619d4201828e3c6bb0b8d471623a84eea38719ac07c82f0a1b7109c35d81511d313bf621e8efc854b436c152509b80b220bc03c909aa3571b044eb436d80620db2415c03310550d8673483609f5709747d550678852419a859c40121653e062138f809cbf0c1c72f45e9888617a28b3c027235541be21d906ea0ab0c2482a40ad855a02b27f9c42b1fe541ee1b591668d0f10ec83d437186e21a1a854c539215141d62149074a0af0bec82b4a178852285a764cec907b140ae214902aa2e710a489a435186a245ca875c03f21d5439e21290e69d37194c74d51c18c9219ea4eec41b0b9508a62cd822893b7147427649bf93b626fc37589dca37f46f422b5155884e45528dcc59b237146f674b83d8a37709740b08faaa3730aa415582289f3f050c7cf51b78d3213ba8dac399050d46ce1bd827aa3631c8c39e51af8cae15b28d6c16d074606a288fc3cd0162447c0114e45880a3912888c04122211c9e21a83c5055a0aac02484010056) (ReplayFast.packedGroup 6 0xf6423586411a5e418c06390d90a3a203a831c46b20c606c40e080c10e3e013c8838dbea0c7441c69f505f9e36435c6fa84571b7e441c0634d2f83f607e469781b5085e43c2825ce1501fa040c646902b02aa211411f835b01b938568d3807503f634ba6a5c02b0fa21edc87b846b209632e4815823f205605643e987330fae1e1c3e88763197e01d4039828b01fa001c1cc80dd056e0d6c0e084eb0a6a352a646cc8d1c2a32aa825c7d30e66040c81bc075197f07ec6a146a1997e000c350845b0a3a10a40a3880f200713b4235869921ee38bc72046a1997e1a84001418f82063e3403a80071fde0924140818f133d1a863e88e8f1c821a643db86a121ed3ee690185a3103510361e6840c9ccf3a3c7208699108937d6217804f1f7137be34c8e408367013c0d94cf78b2a3fbc2d7824905021a646fa818f82b6065c0c7851d214932fe67b8cbf21ae37a265fc00300561f443db83d921ee190423587d30e661ddc8b98def197e1b6c1cc85250c160efc5218a3b098612b42628a451482278418386731cce437a65fc9ed197d3ed61c986109bdf45cc0818f8d000e203c29a860b077e37bc1cc89e1098a28ea6f7ce111bdd3b4e294880e997f47ac65f4ec98932405a67bc00319ee3c6c8b98457018e01946f085e9879a17a267bc7d10f6e43dc8b98cf708d627b465c4cf78fb21d7c3e987330fae1e1c0818f8d008e36441c98133031e056c6fa8249050d29de2318f2080072ca40018b730bd62ce253ac5351435298622e83319f6a437a001cb730662000c86b8b7494bf16442d748498d323f42001c7d10f6e1ddc424846b21260f5c0018e1120da2c7c18e8fbe909316543e88e8f107720ec2d7433186623c6c22b842922e6031c03283cd081a2daa198c33116e520ee34c9200866320ec00187d10eee41b43e88e8f0b2a16bc34c831d0fb21d7c424833108523af40a3815b09da147467b4849a2e62d2a422c42902aa13ba41dc7d10b2a1edc1eb87b19d1e16bc34c86a188d64802308c24f050d17a6214840d8bd23cca1cec0bf0e3d04fe09f8ed2836710bc01587d10f9e1f4c3db87c10e6643dc1ec90f120d601cc32081e708ba164a0a0cbc5028206cc5fe438f900e20ea0d9c5df0bd62ee20a0c14103662eac2ef80ed15c22ff41e28a7514ee10cc86b87cf0fa23a3c3bb87d70f0e207c3db90f700560f64320854b04e31644127905f0f2e16bc143914d0bb61a0c195845f0f620e720d9c14117fa177c0d9802b17fe10cc86b87d10fae1f4c3db8787103e1ccc87b83d90c82152c113c5910f6e43dc3bb8e8f078a093c8dc8fef044e2b1c20885af229a0a1c81b80070d060d94330845f215e1fec0808720836705040dd8bfd01da177c5308a5f15ea435c3e787c10fae1f4421981b304e108162808410828305045d341ff8a96154401583c5105210bc88b87d10f9e3a3c3db84110f8216bc87b845f0d0240bc878414181da06ec5fe85df20960924578802b2006115c22d840d0a4a050476480410aa221140ff414188b6149422b840d005606ec7648551108a07fc10280071fde1de47118e2d0f0243dc19e846b02822f3a102cec90a9200ac8578073031a07d414382050f0606bc8c241ff8a4a41dc0038fef225a1de471181ff0e9220343c085af067a0a1c1c7818b1732459c8f282bb0f161cac87088490c221a82422c7310e6a3a3c3bb87870b5e089c19e828722f21a0c1c7916f1089400e3e887d30eee1ccc8318041200641de7c68b98a0c700ac3e887b707b215243eb87870fa61ccc3bb8fef050a001c0d781f51f1a08145cc504b81da11345fe85df20a6028c02385d1209617445f1842f1f71412e1e28a6114be2bac21791df0b2a1f443e787971d1e1ddc3e08e0b0b5e0fac1f685510a961a043ce4fb9805620a488b87d10f9e1f4c0fc87b70f821ccc1eb83d921e241ac7c68641039e437c795c7df101137c63e98f1a8ff319040dacdf1039e20043fc40eda2262a3407641b38f6e1dec1e2824f036503b688980ec824b06d40924eb38b223aca3bac7751055084e05582129e3b0d640ef40ed97da444c0764ec98b2a382c764880d00063b767118fee9d6700c42aa8ec89d5f131425f84e69c8710bc2188d5e95ab155468a4491839a0c2c1ac82c6849714d44e6408d806610a47618fb9011902260a98088842701f47e780ff855e0acc30f862d0ada077a076c24b17f902ae109820b05e1015e055805701fe1244076420583ba077c16282428367207c3c387771d1e16547f781b30822001c8318ad50bb506ce2ca8e0b1fde0a148a68007036608141f6876d100243ca6fbc0ef05e109c63c3843320c61484721424b978a09c412585df17722f8c3bd842f1c5a33ce3e991de8497092c5d34ba98d663aba125c27117c610bc8ef87d10fae092c5d4803704921e1c1438393179e0a140fa87771d1e16547058fef044e15240d7831d03ba077c1ac812a9753092c124827117c610bc8ef87d90ebe1f3c3e087d70f0e1f44544803700b2177c83b8285050e2ea40fa838d07260e6428e852100fa2f3c6008bf50966132435990171d65092e1388be3085e477c3ec875f0f9e1f043eb881f0fa201642ef83c519e602946fa844b17fe2fd42c885210496093c7b885030bb533ce5f1842f23be1f643af87cf0f821f443eb8ba90a4205ec5fa4ba982b6)))) (q (q (ReplayFast.packedGroup 6 0x126c7838469002e0fc279ec2110eb63dfa795c5910b553c960248f3c8beb199c2fa4cf78a6e33da790c01123b908963bb82249db70fec6964ebb84223ca275ac6650cce1c6a753c5950b611b2e222871d0e3219e4365806707e2450c1f94ea5827a06b273ac38b0e35399e83484569c73045471c4e43890239d271ec06507e1386e32f86610bad38560a484ec8287050c7ca4df5828613ba071c00701c5373602c811b1f05102e0a1840a9b1714ec38c4d67827a04aa6a7c3af0276069a3a8c537090613aa0d4c1a9068f0de41a387b2821304243a887dd08e50e761ce80709a9733e44cf4d49903e2b1a6a2c5230732065a69fc2af01bd16662cc84d90f2d34ce32785749a6310cc65f4d2f87f610045ae4d2b823207fa686c1190906135267bc15109d533d6292845a99bf019422383f3105b414c0f8882c950311ac7ff40ed888e3b32001c00301da2a040018eb501db03b45f64cbf8b221762076c00301da326e75a8a81802205ac6e649a588d614748cf90f68d9f14ec6c545df8786274224fc66b0cce145a1d4c1cd01b909be127859b03623c92076c00301da0fec8e58be281db2f14076800317fa09bc00b85de84df2694219842f086209bc5fc904d17cd09be218842f085a14dc5fa81751d4a3aec053849d093e1b3c13780c71502044417881510752069a4d2c4570fa21edc87b846b1d1e14dc4d24bdfa1be3cac41149a59c821a645ef45978b2e4402316c6fb1c79177e0b5907081db03b457840d781ae0b2c32984ea823700dc08d91d482e30dec1dd40ed81da05c412383d306db0f0c84c89a482e719942694171800614dc08e8151035a0ebc07683d30786183c84c89d081db000c0b8803707a62a34076861f0c5a15b412191fc81db04f4076417180b2000c08e803700fa082c29b83d302a206940b98171006e2a34544821282830dec13a40ed806e016429b811d034a01f40b981710155000e2ef80ed000605041b68d6a8b630f6471785b0815f02bc0114b23872a34021b6cb631bae0db469b8b15807a3f9a56ace111766184254bc0a91eed033e09980ce94cb21141eb47c78b2210e43cb47998b2210e4208436d80561dec2aa81fb0f7e0db439b8e1a88f30dfc36b427188f23ec20ffc48314c906ce020879882832fb4001c0ed0bbe050400181b303fe10cc6bc41ff88ae07fc00181b304e21f4474787b721ee11ac6bc86a18b2220ea2f4caaf0fa109c65918b450b2209c45a08f1b0fa21edc747877b165e10a49068147162a424c23591b70b5d09c6219909f0b221edc7478429142e2c54849846b109216ba0d9c00319aa000c0ff82710bd206cc0158ad5237a35c20d9c271000607fc2f481b323ee01948b983cd007a3aa46a8920d1f72051c64b8d7b077e183c099839713f106ce66a8e430ba206cc35087d10f6e1dec687802b0fa21edc1ec87d30e661f3c3e0804f21e2469c03981059046079c0828eda836717440d986a19e3635c20d9c7d10f6e43dc2358e430d4247ac3e787c10fa23a3c8b981b320d6353c55d8d66836700ac3e887b707b2152c2a890f708d60f14331845d0366326c86f87df1d1e16547fa84d9044e2a5c3e34c9b8fa21f4c3998e8f22e6040c8d38d4f1577165483d41b38fa21edc87b846b0fa61ccc7478d671576013c0d98f8d044e326a350c6a11abd323612485f495631a8c35691368bd32ac403285e8956309c40018cd5142e325c6b085290206469c3988aaf8f6e2aa687b884588d6203a138c003168507fe0018d76831f139c25487128007000c422818f0bd6332a001c845031e000c0ff827121ae342c21484570862019455442718006063c42291730fa21edc87b846b04e12aa62068d0284e310a47478e410d32139c29a8cdd0d3e34320ffc1ff105233c20ffc02b0fa21edc1ec854b0aa243dc3eb881f0f0e1ddc74787cf078a45cc06381ff155e2ac45548270956300ac3e887b707b2152c2a890f70f9e1f043eb881f0f0e1ddc74783c520d6198c5584271a37209c2558caab04e12abe01587d10f6e0f642a5855121ee1f3c3e08e8f15622abc67a8cdf0366445c83590f10b5e1174411869d1e4107fe2e8802b0fa21edc1ec8aab155a33c40d981fe908b063c68446a180561f443db83d921ee1f4c39987cf0f8210bc88b91a720d643c408087f70fd2208a0c7c6a1000632342f5818f1052435c78d845708b614944228d3d0bd601942148cbe908b10a469580c71a66056470a42279d4e21120c7c6a1191a1f4474787770f6e1f4c39987d90ebe089c0c780030fa21edc87b846b0bd6399c645418f800643dc235818e997f10346a2418f9c821a640c742278006323435087d10f6e43dc23585eb197e33dc01587d10f6e0f642a590f70c821f4c39987d7103e1e1c21782271be933de7338c84997f1f443db90f708d61f643af87d30e661ddc74785eb02063e348d38075000e011c67b8e111a6132363508c8d000532f670d81c0991b10a46a590d71e3632340328cbf1bc2103450b8cbc997f34bc87b846b197d34be08187bf0e6e40da65fc10300ca3c6c86b8429005632fc03a87310ec634bc69f81b103820ae46c84d3f9a92103469f4d2f9e36441c6f04c8d9a9634bc80487bf0e6e3234241904aa013352c87b846b20bd385635990089a5f3c6c86b802b078a040c70a87310e5e1d8c3db87c121ee) (q (ReplayFast.packedGroup 6 0x348c986890af6118c08080ad0aa618624e7c05707f629e44e78a1894f30fec4fa8eb3191528667598b1293eb013c41490191f19273e214814721ae1f4474787b714be36e484949b782421df478d41db88fa26744bf81da933b051c1d9497f88fa25f62148220803300641eb447d88fa2fb2421c0b720c50c36225884281af0c3406b479b85ee1e6a417c17b014d1ee620d8529093239323d4cf8d0e6633ca26cc4d909251d9e0bd90108827181420946238c0a142223ec057174e11f457846218842011486a8549207a16aa2fdc3f91b91142629a86af084e47a481485c4897f109c311447d87fe013c86b87d30e6641da216c47f1f45104e35785c6842704cc15c869f04250cee15c89f4854b015c57842a387fe36820edc1db17da10a46eb828d846a40ea134c475234109964ce912f12fd096e4c3912f12f9076e0ed825b1be62ed212dcda103b637cc02b825b15d9095e4eb90c31319076e6d081db04ae096c665425780ae2ca20edc1db1a6d08562148fe7028e3ef20edc057042a095c58d83fd03b5095e12b825b87fa3aca12bc0570362155401890751b1a04cc15c81c50ece1da419d87bd139e3ffc5b4822988d647aa10ac057172a2bb41fe804f0ef63c3c7c64213939e1ea42d9420d8a82169a0edceb3190d064e36089e680af3be40c980571581064e0c9805903b60f2c01c8ea883b7015c55f4193a226064a0ebc52508b1064e0ed819300b2075a0c9c05904ca09a401c84070325075e04f803903ad076e02b8bd683af05e4203906483273f3c03f4125919206fc46940cd805a04cc15c80cc824306c4114411385720712057cdbb1f310226118808880f33b6c69b4057a226015c1348265015e01e402c81d700fa2a240c9405780b2015c05780a308323aa404f807902f205dc089821114f220ba089c08100fa12fc262841907a63c1c7548bb9151a049410940af80f22862042c3fb1b8901e688985fb17fe021403c809d03b502160ed83f9010a0484089809d088e02ba0edc05702773acc5fe40578276015c7ed811d03b504ee1e980570376095c106821500b247d40b580a1013e0a3414a813b1e92277415a80b50c9e0bc4310857284af015c62583d300ae06ec02c8f41002204ee20d841300b247d40b5809f025e04ec8e4868f1c8e0a442e241db9f8a2ee20ebc211177106e62078508815f016454481d680af015c7ed8059015e1ee40508269136e05dc87040af80ae0f4c02c89b7041a06e413480ae8373015c01a8fc7136e016404f820d042a106475480b119f2008c31081b8815f00d420c8ea9042208541468295015d015e02b83f900b217ec0ed87b904ca09a412b90c708fa0fca12bcfdb0139076e02b8fdb088e02768558bec80af3f6c02c80571f8a00dc108822f1daa044c090809d03af2a34781409d9f823f1425f84c5045e08442138f071d5e3e8c35d8e9b03b616ec15182a480af3f6c5dc80590bf6015c3dc80a1049205ec7ed8bff174e2fb47db87250fae3c6c5fa40579fb60f4c02c8bed00ae0994134809d00220ad405a90e100fa064e5468fce80af112c22380590bf6027c0bc81771fb62e647ed842d174e06c4870815b00620f140eb8605215e1f443eb87cf0fa61f643bb87b70fde1d7c1ec83d70aae153c235846d17ea2f8c5438bff151630048d185210b32015c7db86c1179e186412d825702660e5c3cf8193060e1bca0ebc41b084e3f6c8f68bf517fe43d470a81d70a920204826912883af2fd4290841b084e43d40eb907b207d43d621385211c2a15242e284e3207f1abc36b903f1801385670e82b9179d027604e8269084e04a470a81490f660c8c8e4904d0522391a870ca89151a20ba863c40523e542d6219843117f142be22990af1e3614945fd50af975a3ee45d242a380b209a404f837d054542962e585c70b3e15ca267c66b099d427e29b8a568a871aec21385429f87109c7e14543a34212dc31140af88323d244ee864f0ae618842a180af05e1050e2418142a0f712dc26284ef1e4201f270ac09d025d175e3eb881f0bad1aae2418fa2827704bc094813b064511f6334847c8c471aec70a447d8c463f3a162c6ab228d02ce23e80b301b50076162801c9db3109c76c506980923e321acc35901bd418e23a84688b6b0f641eb854908d616d282ecfe91b853da6217905c84fb0a8416d827c93e70cd44f9427d85b209f2245c427091613bc3538f68a0bf109c7df8e37070641368e383230f6616842e2504b886631ca81bc43f1e493a5e74b83d8a0671aec21385cca0131aec2da4fcb82c23fea722c05f1c8932362bc8c8c9ecf1a1c8688ffb1c0607a40e787e91f9509ae1bf85f884cf099c1354d3f856a34fa76ac2af05660762135c26b05e1210e0bd88430bc1296e0588ed48fcb03a43f2479b8f36080a104c0650412161452d4e599c4a060c86741ff83fe03f48594d2f845605247b38128939f1a7c1cb833e893f03bc09144378d7e10dc37286e7139d0b0669790f482eb1a7c52f406384560b02030d1cf04d214c40ba849f2042018c225806087630c1472c4061822201841d890329e570f647178f2a8b6315542d84fb98a3e114a7d8cb7707fa371a7cac5551a8d3dfe0b78e788f77097477e474b8aaa41fa069c82503bd00663dd874b01a5004e00c801300fd3dde02f83f48d731aac35c862f08ea) (ReplayFast.packedGroup 6 0x332e01c8f5899173a1c8684c358f8243420eecf1d03b92ee62f383890da52ce652c8b3914bb1b9452e4b398dba291a52ec6eb14b91b0e1c391c282e30a4c1888170852b0a543614b13849a0a0e141910e827304e469b415382a643fa09cc1391672444c5dc47518d5e3b9a364c6570b89151e71d814b136e0d443a841398272332c3648b130fa61ccc3e887b71772151c691840100560f5c23589ed19163e34024804f186a34b40018cf3888e312e83a82148a8f00fc8bf847f1faa0fe44f68d2d232a322a09cc6c91a862c4c3e78dfd0a8e312c61a8049177204e452d910f1a2904e609c854720fe46648398d149897326c5dc46c99772312c691840100562c4c3e887b707ae11ac3648d3d028e33cc665853709d61abc6a3851f219616fc4e64cf396261f440a38c4b1a46100401587b707ae11ac3ec875f0d9234f483f852113da3e8c2778c8b1a8e1aec0818d1b02660e5c0cc4c4ba0fe11fc0a38bf7a1ce3a742e184ee873b009c1ce4b1397722c4c2008d2317670fe48bf4bb184da3c625cec53f07e52e561e6919c963747242e246c98d922ee2558c787050d204e2358fd08d931b2440987ab828a1eaa409c6c90a8e41fc61a814501163b0c04790ff00222ce41188d43025a012468a831d108d1b2683f8fe7028e00440968129070614a4409418f8a56405c36484991562063a40cc819001e3f52589c54708ad2bb66fe910e95cf093404c4ae39d1e390241fd19908ad1d5e1268f128d6308f4358909c8a8f151c61a84351a6d151e2a38d2d085e34da2a3c40b1a7a10c469b41ef83de151c2c5436f81ce0dbc41f4135857a04d43ab8790857f0be406482be95bf198429e902e937b1b744de4ac7897a41f254fc3cb08423cca54ec4270d5e427253cc44723f1299e01e904094b7051c21485371d8e13b48d68f20943314d485b4a15809245f24fad0432349276e1bf83790d2d273e032844707e526de0a5811701b926962bc8ac681bb120c06e49a1845e15ca0a6c14d21fd25fe20090d720363c8a424c04922810ace15982b5079a4512403c13d23c51ea62ce84271e651e6e019842b1d891e6602b80028e972ecc14246f1900e1e3a344c43523321162141d00b0505175e024910e8b570fec2f5457b80663fca2b7c24d1041135e1ff89f489430ffc7c6447da0160cf2237c555138511b61e5803f1d51044e0d8802d02250a9601982a488a30ae450a4439807e3f52205c06508a10e962138f8886c709b4226859d0c0217da198d1e3028e2a22152c2b3056a0f347974213828e478a0ffc14923c5076e0ac86bb047a0d8a0c9c4270b921ad42e3404d803a01345f141779d1e21242d541239d1e16ac34c8df4809b01345f68065088e16442199015093a14a41fc83f721d2115c2bc86bf0bad01365f6804d0ba2048c02b8af102ee1f44747848323ee3efc15881b314be3e6434c90a11bea1d2c5d841798012420a0bbd10921ae10045ea4123888e100c0328043223d0136026801d17c501360bb804d00ae2b7c02b8447080638f4250806507e616a42e8842108fe37248668ae30a9214fc7a8856f05b61924327812309aa468429a8ae704262bda0bbc065009a20640bb8bed009a019422384330b52100c1f98579172e1484884910b0d822e7482d842108fe372429a8545219a42c42734177809a2fb4081805700ca111c20183f30af238f425085a90ba2108423f8dc9219a3d4429f856f05b61924327812309aa1474277813122061f5c3ec875f103e06445338d30827701147ea404d854a2f5c5f684330b2216a400e85d100ae09fc1e28401005604ec22b8be317322a2c5dc87d10fa6019408187b70e6601d487b83d903ea11ac237846d0a92152c208804d02662f3c0318d2f214e05dc228812302f2181c60086d703262fd2026c43308ae1f4c39987d100ee3a3c026868114bd01367c6804d020601d48f291670f35050e25884ea820302a479f40ad8936210a038c3a51ea900760388ba700e20072044c3970de10076152801d00e337cc056401d803a2fb40568101084639f42b4804307fe013c2448bb900521aac6008cf50fa61ccc0448070820300745f680ad1d3e15245fe859b2325007600e8bd6811303f4429401d815a050c00e803b011100760a183fd015a10e45f6801d046600ac0ab84270d7616d471687d313b6436200ec1010456013c0ab801d0a9207fa0a1c0ad1be602b45f681db028604061fe80b902022eec7df840b063a26dc5fb41db809e0ff402090d70fa21f4c3db873314b5050e21381428203166c01583fd08720f1c26b90d70aa2152c3e887d70f9e3a3c3bb87b70f32207c3e08a5f237243dc70d91e70d02117c19840ad80ae02b4594847d03b602b42bd855307fe10e411a82310202267467341018852051c7f38011020115ee05680571652076c056847d07fe15ec7598619933a33922bdc97f015a332a2a9c42920750406096812907061ecc27789a509d902b60ed847d00ae02b4080855316aa3d5c5b9455387ca015c1e9840907f6015c4d0823516e5040608083ff07ca267420485531b5904061ff83e507a610240808cb90aa708d44d0410187fe013c21c87a8815b015c23e81db12fe273c056814707662d52056c591078e013c1ff882913ea1f443e787d319162a7454f87771ee21f043998029036241b48d291e700e2))) (q (q (ReplayFast.packedGroup 6 0x1ed43df8e2d17ea37f439b87d31d0e115457885251fd230045f190811e9a2f123eacb8b17da10d45d3813317ae0fe47e0901100be40547d28bf501fa14840b081910eba1f5422c4eb18ece3ac40bd84671c923dcc00f812e9a7f3d3439d87b707b509c6546856917ae2a242a48f9f15e200ac69f8ba722022fb48de8270a2033e7c2b48fc117ad09c61388bf49a7f159c2b08a8d0082045c241814b1a7d09c6241842704e2458c7e842b5856a02dc8864fb988623ee2727c1ef1c9e17ca234c011093611a27cdce431f3543fe6ae90f5849a315a265c6650995287e2718f909437287c51086e3143543a62dd90e78b86269a784cf0908110d6606f835922b50c5e2b9822f0ad90c3e18b830e8deb1a2c32386f50d794386064909aa19b0c4414f884c9d3b08dc74e405180a2297a476ccfb1a1220fc61348eb91da1bac47550c7860e399485b4eb188963ac285bc6370ce542c607383690f2942be1bd82930781395e1a78e569dab1c1c2ae42d181d20b42288c5950a210d6e1ad8ed4a15711fc27550a780aa2c4a852c1fb2143012421a913ca13b192c2ae44978cc60b543f58496a1370be48ba509581960314440508b906a415a369c6d30c361572841c0311ccd3f3e8088fce83df17cc0f885f8804707bc2c583d10045081e1b381e505fa081a56ac39515a9420635784270c0a08bc31185cb0ace3df423ac4751f4541fe1268d589c8f15cc72341738cd605ca187c1eb061d295611c85c694a7294c52a86eb148533de23f8cf6a0fb14e485b4feb880a160488d40099bfa16443cb80091c3111ee23d8feaa0f719ac33483eea08f1804823505b88f63ab482d4f6385ba0b640be42bd81960af269fcd3f084e02cc7b184ee9f8b1aec7e2435986b2036a83bc3090622077a804c5cb0d6f1aa435b8ece907f10d441f500188024002288c5110509400601590008597194c1654ecb82b24022259c68d1d950246214809081ab035489740f181e212ca839c7d10f9e10446fe84f701293f5e1be817c9eef079414082028f5f0d9c3d74f558d823bf42ee840f0af2141c2468f769e5b11ac6fa4e5f8522028a702c25d1fad1ff622487fc9bef07ec89c46ff886a100484a46d38dfe1b4a3fec3fb0f6a38b428a87d30a3a3da22c2c02b1e5a4222034c0690b0a0fca3a7c44d0e9d06d686b81b523491d2e3a591488fc7017c2028e048e9f137c27287468c7f167430091ec89b7121c26d410f8c6e043c3f1867085a7061c06286eb0f5e0b4c72f455d862a3982187c3871bed0aee31f833505750436074810c859b19348ae40fb8c9a0c3c16640f581f603d215fc641057e12562ae87fd0f1d042e074845d019212543a7810a9c3b3d6473485ca9343056484d484f82b243fa40bc01102511f364d085c48f130ff487845b18b2211043e642e3836215542ca877b0b6238743de832f1ea903fe17182d7043e03fa050c19f01410a1e8a487250e8220e20bcc401223101462198591101a1f2c70d88170f1237f412988311c320264143914d06d605e428180510d0a213a832c395050d418e7058e91221d413643c900b8dca21d26fdcdfb21593cd6701900b236914463c187771e690d26288838b01f20d2431384a29e430dcc07387948acb15947905043880234ba820c049216519d63748674a07f1a5c767503da14a0f0a735c29f1cd60f024c9c2a313253f167e29154a06f20cc81b503b86f60a5c1e05037860a19ca817c37f069140961bf86ff078134be21a8d2ea03b000c6ad5011813a2f5a3fac415083a17321bbc4fd06ee1b12293c7f50a4d3fc620c9132813f016404f4fed807a022a7eec5210d113f3e5d38bed17ea3c645f14fc780ae2e2a1d8c1e507613f1620b84ee821f14140874fc195e210045f64fb78cca199c38942a385823edc1518d9a9f7f0f2c7dec5bb0ad93ede1608b549f670de419144b389660fcc25141cb8396195a788c05f023a3c427d0c11d00be10148404f958bce09d27c4c0af21ad3dfe0b090369ee316742148147046a18047518f910b953dbe0b08d149ecf10d43da8e2d1bfa1f043e98f659ff6434427d84549dab073476a4f598d221b427aac5952229387e2268e1e9e9314e435784ea9e7f1b541c5817d01e604b265ec0290f061e143b187331979088e014806e8137026c6fd82228aef186c2bb45b1806216c2797c1bf02711dae17282d9042d070e0e1876b1c153c861e58fb29e3b3fec80d8f689e3301547544f1386fa0eea787c5311efd346e0278d1a9e073ab454f4edb89023f4276ac30b22e137ae6f58f951b611b0e0f586c296730df40cf817c94bb07348ad40cf8206033a52ccb3914b229745244ec580aa3e846fe87cf07f23c6a754cf1b20363e82743c1031f1d39f67d08e4da0364422709c02903f6384a71ec1fb027138ee2aa8138876b14ec1da4b398d7e2ce252dd07514b538561598fec94f347dc53c4831888220c26fac52d20b120de0588fdc857f191415f46b188561ac226dc4db106d164e2a885928b13110c2c44dbb887a442a144c38d05112896512916914ad36e66fe87c11ecd362e0ad90709a8f10d4024901d21b1350e27d8d8e876b0ed47b247c7878e1f1a69ec3b71b1534de01481fb00e534c60fd908a9a5f115c80c8f8e9a5b38cc0328f6e9a4710047594d1b885e0ffc8124d1588823fc267cc5e51c4d) (ReplayFast.packedGroup 6 0x16fc13a82db1c560f040ce8b551c7a08e442e419d802a1064766819d1e4d16fe14882768143006c20c80a08b1b0f441e685e50b19087e10f88648ab30a441e58d58862f079c72d421f85220f2c10f8d5885070a0c4bd86e712b50a0e37686e112b9087e2e080a7050215641c6829105060c5c46f821f1cbd0b9617289770dde256a18bc283079617041ca8d7f014e0a042ac8825062e16fc37685c8862f107420a83d10796172c2e28239062d172641286390b92218231cc4c70636238c730861b1771172641280a703ea0f2c00a801b0b9212f425c80831256221c0368b548b930f2c00a801f01be328c43480c910a90a0e2e08395079635fc0538559002a007c4098283063220942df86ed0dc2240c4ae84b9098e037c4a38e7f112116fe46c89010b7a08e479789648ab30a442e083cb15822afc6ac86b7072a35fa141c6e50506236a18cc9790dc225da141c6eb0dca25ec2df897483e343fc12e824f187505c60b88d4d0732336a0b8c395072e333a053c0a702e20a0c18c838d03e10c662e08e5f1dae22fa141c3cb157e2b0475841f1917e0c4448f417185220f2c6ac8abf158217040b881f10d6e16fc6bf8395119507c60b881f10fea0a0c14ad1c10b910a0e2e0887711960866375887483e305c405381f10b5217042de821906320c2c48e829512ee259448086390a7a0a0a14ac0a702e216f410c83190b820a54172892105e71ba448c42e58dd61bb44ac42958b8205c405385bd04320c6418582910796356414a83d1079e0e5449088f30dba0ce41978925112e241426f865b1c910a561e58d7f047a2f5a141c5590fe6422a10fc5e70c19086605382f303e20a441e58d590b52170445e86cd1162230c45d882506360e54376853d0c7622bc43e88b90ab212e43ff88b50e563a120b8c0a70622216a053c1f105220f2c6ac8abf1582170405386b71afe0e5410c85bf1152232c46a8e9502e239b46d788c70baa236a10cc5c105220f2c6ac8abf15821adc6bf8395123e0a4400f88aa814f07c414883cb1ab2170420e8415043e3cfc2e585c51512397c14182e50432029a141c291003e0f040d1819f833e04a210fc1f107962afc560829110b63e6c6d082951c9e0a0c0f5821f1f063e72141c38d07960f346cd842f1ab23f3c629805520fe0a0a14acf9b052a179c1e582911ab20f346cd8da1085e3f3c629805520fe44ea7e7c01b1f83106405142958796216c7cd8da103e20a446ac8abf158217047f8829503d6087c7ce8dcd19ca0e644324f9d84920f2c1e68d9b085e3564629805522753e6e148860c91570eec1be8379025d162e83f8c52814f22f41e5801b08320dec1bf837d115623147f880a70baa43d20f8c3d1079a07b42c581f111560f2c148801b083241fc0518c529ee7178c2c34e2b85b638aa7b0c3d1079a257c0f688ba8433074410c4ed786323cfa74bc6670d163b3a15dc2f505753a560b88e6d1fe1393e20e8419219a0c4481d85fc91bf23ac46f46cd9d2a230a33bc409098a01f22e4c3d10796008400a85cf062f19242b94291862e17241e583cd0522015c366840905462332148c3cb0cee2174148885e98cb132403e4317883a393c18b8c6508323d82727c3cb157d0c5e20e84150b82172418b85cb1d6231961e58ac08f9b47040ec431787a20f2c18b85c30c92397c3e68c6511d219de6d7825d18a5172674b85c1083a0f2c20c83cd0c0242342e48abf1ee63e6c7278eb10cee2a2472f861b205e0dfc76b4f9b87962afc20c841d0c0242347b0c3d11ec13dce1e585c9157e106420e8601211a170420a83d1079a0b6c2c585f71ebe1f3620e84150b960a3c72f4677883a10541e883cb1d9e1a2c3e685ca8b93106420e8601211a10541e883cb079a209430f8f3f05b60c6433b858b1d9e17242f9868b0f99172620a83d107960f3c8e685730b913cfe20e84151c96398432485c48c3f0b5c30f8e609daf14c41de4eb1883a10541e884191ebd3a5e119885c923b24744b64e9591621bac460491d92d61bac48e4e8b92da3a1e4a783e71b35399620a84c1098e139a4edc41d062a276c1de4e5f92e625c4375891e98cb006c20c828f01452a264ab89730dd225c2428c8f90dce240a409c9750dc225ca3eac021002a006c00f91528b831704600451b8832146a366c01b0832397a354c01f112e0ce47c889228b83105400a88508b6f482c6534569883a105411990088acb0f2c1e68561854647ea1eec4230ac90f6e07483071cca19c21b0c2dd1d150c863e78dfd056b097484b4271884211fc1ee42698ad20ad42b090c9084e2a34544854904e20c84134910c86430c8435485a10472109c8aa85b70d2e0f6c25f81490e0204ac76b8361089a3cfa1edc5b7174e109c3548bd7173200bc40986c70d9a30045ff8bed07b6149421991648b6f05442e042b58b6e2a3409e82b50b83109c3538e94856b0ad47ce45b78faa16dc5c586a7151a2a2488685690ac20ad47cd80ad1f9d16de3ea85b70b8209c45cc8ba70ad215842b3854917ae00bc5468a8917da1abc6328c01088e14948088e968fab2f3c13885690ac2159c2a487d517da2a345eb8a891d0e0fe480883cd088e437424d8f729d0f2e9c5cc802f151a2a248de8bf50a52112c2138eb109cd1f565f68569174e2f5c1388b99005e2a345448549171610d43ea83d9237a)) (q (ReplayFast.packedGroup 6 0x42c41cd435d814e0f541acc4c312610d2e07d82f38986219c25c80a710ba21a41ea886f05cb16f415f42bb91460f5444f42478716462a10cc96107aa250207dc2190b81038684a88f701862212053c0fb02620384053824684eb0a0c49289230dbe2462053c0e10cca0f441e7861f01c2191c07d8131014e007c5484247882a13b425c84ee848725cc376895683bb194c74b40e1803e03ec098812d01f604c413a80a70b820f2c00a801f05ca0bcc15d831903ba13740708247128623fc06583330486327215dc5c104ea0b9417980fb0262029c00a801f1242249436e892303ba137447980e105750bce37a8ace85cb09d42e083d1079e39241a5835905ca2484179892286b303ec09884150ca213a21a5c0fb0262007c096850f02510c6618c86eb0dca25ea194c6670d160cc476742bb8b8209d407d833102620f2c15d89250dc6246426e89170196090c3548c9c85771a2c3338131082a007c7678651057613a2123c5c107a21b9412384dd0dea199c34583311c85091e07d81310b8210541e584e90696091c64e839706660ca463f890311e214b436a42478262007c123434b882a04c4274801f0486091e12382bb8df204a2123c9470196240a121c3d107960f3c54d837a83bb194c347834b0d79074600f812c81f7077412380fb0376179413a80a70b820f441e582430ada186c3278e5f06b223fc4bb831905ea0aec5dc878f11d61dc47bb86cd03a2235a1acc0a70796170412183d10ada193c31c424383ba091c07d85e510ae09d405385c1004200540ef81e104860d6472f829b0c1d0d6637783cb09c60d7c4ab829b0fb635fa121c1dd01f6008400a81e103be091c2f28857014e17041e5835909c613941af89590c160a6c0b8905904850d661e883cd01f600540ee802103be07b4123896b12c614f447f8643037617944bb84950575077607d8857014e17041e58021002a36b41ac835d0d3e0ec40ee8d7e87630f441e591ae86bb091c053885706ba17921acc0a70b82091c42b85e506b203ec0e688d90dd6235a123c0fb014e008400a824701a60afe1e883cb0b91091e41285c1076217940fa872d238203ec0dd8857057e1bb412343b1876203ec2f285c1082a0f2c38288250cf6055c325829b09ce14dc0b843b18762215c07d80a707a20f2c01080150b9207721d8c0fb104a055c11580a70c1e47042f285c110ae1a6c07d8825057e1bb40dd824791fa255c4b086430576137c2578791128225343ef845d08e1055e01080150f9a078207dc857048e0ec48ad815701f50ec612385e510ae029c2e088750dd60d7643b83598b82138c1ae86531cba1bd2123c5e510ae09d405385c1079616fc1ac83b11cbe36b4314897711fe1a7c46b81491a3206fc12386cc8c53196c1d8c3590bca215c2e084e30762255c305c6ef12e10ec62e085e506b2215c27186f50cce13942df80a707a20f2c1e78331058a0ec437788ff0c1606fc31488d7048f0a6c123814f02e1182e20a83cb1a320e5c8188cc487630cc42e086f50cce1a2c76786310dee23e44ac88e30c1622e40df82810761182e37b88e30662199c3458ecf0c62029c1e883cd03da25540f4860a8fb70e546ac460b87a20f340f6895505ea19cc4198801039e1744468829b0c151bd637a895d0dca256237ac6ef0dce25e2314c8b90dde23021acc5e510ae029c2e0835909c6191c314869b0dea19ec45c86e711891cb673888be8d3719941e883cf0c3f187c162462986b2191c42b84e30b7e15242f280a70b820f2c34d862915661af41af81248d37191c33283d107960f3c1628ecf0dea1a3c42881bf1a320c9c48586e712250d662df85490d3624040ce86430bca0bd442b85c107a20f3c39684df128a1fcc40984af129e117423887e10e5623641ac8e651c92223c48883271d091cb620a8e8d09cd1a6e34d85c1014e0f2c6d6869f0b7e215c43083cb037e052468c469b8b7e18ec2f285c10dda215c34d88fd12ae12bc26f894d1282117423887e10e56413c263888a8d3716fc31d85e50b821bb442b80a7079636b434d87f3115e22e415384df095e22d445b866308ba11c43ed87e10e5a1cac2a682ba8fe7029c30786b7853621722dfc5e510ae029c2e086b707a20f2c27185bf1a66254c37789628b7f0f441e786650aea254c37385bf12cd1ade43780a70aea21d432dc5c10c73179437588768bcb09d443243598796005400f864b128a179444783591cfd17961e883cb079a132425a81ed1d1624d22bac3d1079615d215fc0a707a20f2c15f85c98c9215b215fc1bb0042005441281df07a20f2c1e6867b03da192c4b682bf099212d47438934857f259429e894512020afc44745758c9215d22dfc331058a1bd21bdca99058909ae20e841906f609aa2c5c29d077d143e28786d484eb09d42b0c85d06a6007c1a1812c84eb21cc13a829d10b915661e883cd1ee509d605382750523090c42e4275877e087e00a8ec6833b230c4b28f2f1201029e10f80a703ea0a441e5801500360f340ce8275077d06762e083cb043e15841bd819d157e2b0405381f505221adc43b88730bce21e436e8875062a15641e0456185220f2c00d84190146162c42f45598796005400d83cd04eb3d042b0419d833a15641e58daf04ea314c129885e84eb006c7e0819d87962afc560821f0ab2029c0fa829106f6) (ReplayFast.packedGroup 6 0x244c0ab83490cb2240c17d836f00f1055e14f83111cd6159c307412f80da03ec069819b10b6219c2ac837f0cce0cc405380210036055c18984b1207621340f9827f05e203bc43a8633097604bc0ce8e3f206d067672d83fd10d62164413886882af156443a8633060a055c0f2819d109a0efc18488550ce620d43c6832510c2217484d83530186215a0cec27f20c221520abc63302ae09fc14b887f11ce079c8304157860a18cc42683bf06120c940ab88dd10fe19cc41a88c70f1a0d4c84d80c31129055e42682db06fe3e5203cc4bb112101b60538079097201b4092c2950986042a036c079097203ec18a866501a6037c053806d13b60ef4170837f1d9e1924261834880db01e4261806c81b70494454406d80f212e407d80df014e0f340ab80db138e0d244a389032382394425784c7118a25bc4a8889105ee01b20abc0d301f601e418a90250cca029c198856909720afc085c86f10ce0f54434407981f6427403c810b1262034c07d831501be25d4812866506fe0ef41988569004206742ba822b238244440ab864907a20f3c00f8e491cae04b20cec219014d042e25e841509cd01e607d80d301be105403c810b037e271a085d0cd10ce0f2c00a801b079a1324729407981f60c541fc8079033a0a54198866501f6034c06f80a7083a0d24481864b021640fa0cec0fb01a610541bf83bd10c20d3c276407987f203ec18a80d3052a037c053807908d60f541a4884d053a234a03cc0fb01a6037c0ce82b707f20a5418a80a7004200541e6864b06922134866829d03be22d40928078833b157407d412f83ca079c47340d381f604bc069419b81be21e2097c1a3033d034e0ce80df079e10641e680d305ce0b841bf837d06f203841cf895d1226229c28c864d0946240c4a8832f1a85034e069819d062a0eec20a815109d9034e10f80df03c225d41d1819d0da607840ce841d082a10641e6812f051e17dc72885c5033a0f340f0841d083204bc14785f71ca2008414c83ad002a034c122412f875a037c00f88db108207440cd812e83a30eb406f81d083c30eb406f801f053a07440cd8faf11b507460e8884111b503ee07d8864833b03ec43285c110ea1ba401080150036007c8a985c10dd20674098819f803e067a0cec7d50346215a06fc0df10ee170436e887482170c241bc83410779038620e82e906f240fa06fc6bf0b82081c06f80e10216036e25c82af01b5042e2e080df01c212e44a080a7079a23f425784c3098e2534498888b04320be48e08e51117e25a4036c06d07ce042a070c9730dbe255a06fc41503c20a5406f819d1269037e14a8331040e1afc2e086df01c2254c25c80db098e0a5447d84c30972005400f80df097224f444480c9125a0f34257894b03c63d841f38ca883c7005400d81f501062c72070c41501c2078626181bf897a139a070c5c10dbe081c121824701c2427449d40e18662081c35f84b901b6131c25c88f7002a006c07081bb037e233c45a829d00fe086a070c4b9095e24e400a801f01be0a541e88021079a078c45a829f03da24fc1f38139195207840708899034645420f1c8f7004200540fa81e2848f24ac25c89268487170436f8207014e0f54121892a81b7199420e8015003e131c3268ecf0d2e0de41a0905501b60b32121c0a707aa18ec2638825095e220c47a89290192090c3f090de8487029c1ea872b0eaa438416888cd064a05fc2c542078d7e03ec05385c104ea12e448f8917052a130c48d83d5122903ee05385c1071a03ec35f86e104ea0c6440984c309720a5449a894507aa259207dc0fb10ed078e0ef8f2e833b20944b280a7004200541ea89450c9619ec0ef819c81f7170437680fb040e078c14182431772186c33d82e483c7081c07d80a70972091c15384c30b1a0d2425783890bce2ee486186d70c3619f434984f1098e19ec0f182bb06d20bf445a893f110a24e4154890885fb0f5445d895f1112252c48682a985fa079c07483e70552125a0f1c8b3124e24b44418929120e24bc17e81e70c7a03a4331845d05520d940f142a7848e029c10c8358848f17041e883cf079a47043248e51098e0a544098941117e222c4b484af1c9218f417e866103ce253448780e905520d9419587950f163a1441288fc840f03ec2e080a706960a9c25c835d040e204c26182950691081e053841d08320f34257850f2186091c33e84c70986081c72882950bed081e2e88207126222cc493892d1252241c2f1863d08ba0aa456f892e840f08642f1835f07aa239445d895f1112252c103890c86bf238445a893f110a24e448482078502198403680e9040d0d7605391c109860d24123861b0cf50d2649b896707aa251a153c5c10dda029c1e883cd0506238c1a483671292198c1ae91c1104a19ec0f6895311f2192c4aa82a705ea24ec0f483d51256132444380e921dd0d762e082e504850d2e07d85c10dda0d2c12188e311420d74172c35f12a60a561728294840f0aa4103435f8a9222e40108015104a077c79788f886bb0d9c2e086ed014e0f441e691c1104a19ec0f6895311f2192c4aa82a705ea24ec33081e907aa24ac264835f110d0d2e1a5835c86bf413c0738e0886bb03ec2e083d1079e204c47488a5097212bc1b38941129a198c1ae89612382192445f84c71c920bf40f282811116243c0c082a90656))))) (q (q (q (ReplayFast.packedGroup 6 0x2843728878804321d432080a1002a01b433988350f1a1f748bb8333048e138c44d401f90e601b41e88fbe80370054036870910e5005601188650042005400d801f22a601ec03680810dde049203dc06d01e2139443483d1079e170435686a30312218417a807b064e218c15881271c9218bc42c88790cd61994435810f10e901ee03686a30d5a1acc03d40f180da105442b84e90ca203c42e086b30d460624430833300f70cc403d418980da1a8c35686b307a20f3c157862f05be0b2c0c484830cca133a0c4c4151d36381a078c08110d9036e32988608143008c43240818046219403686e700ff0ca443c407b8042007c00a801b22a601b41e883cf08323a5c31788791d7201ec6c7402381b601b42b080230612020403f83ba810301b40118e63014220da011c56100da008c43480a101b6105400a808b083a0f44010801b0832007c26e91530102062417482e11ebe0a42040c021003e005400d806d004621a404084dd22a621840bf86db0df621e403d852701e106262b0806d004621a432880db0b820eec16b83151d2e21d43718878810301b401188690ca2028406d856107a20f3c0c4818b0c5e0b5c040418b85be0ba41dc40db80da01fc06d4189803e2a3a06dc06d066206243288e9710f2063420c8873053e0a74198806d0312194474b818b0b8200540508021003e1b8c43a8295098212a42e7851306a2036c06c885500f6218442b80c319110636436818b804601b426e88688313008c434418587fa2d82078c06d0b823f943838874814301b401184e510d1008e011806d014207440788872824b191c43a40f18ba201b4345866707a20f3c19885e30c5e21c432786470ca621bc43a886110460e3c82b40a190f221cc03683d1079602843278fbc814311ac05080f110da029c01181f50796005400d83cd0cee042a083c125014d03c62e0806d0dc6077c43a40a180da01fe385887280f701ec078402390b6008c439806d053e1c2c306402390b601b41e883cd00460cc40f6870b0e0a393c2e0887500fe041c74b407f90f23fc43718e7b014221b2011c85b004609ac0c2831100da10741e8801b08320f3437d90450782408473d807e830b10741e88419079a0a7c149807e820f01b4329864f07a20f340f681d11cda1bdc2e8832506ae0d5446a88c9118e224c46982fb03d2090c37881ce81030b841dc407b89e213e403d886a80db01b400a801b0aca01f404084151d5d03c627e88588047107400a801b0832007c1e681ef004617ca042c24f04ba30fa036c06d10e501fe0f685f680db01b443b407b879e0f3407c84a280db01fc0c281070d7e01b420a807b037e1c5a03dc107030a21941b5807f00f621541e583cd081201ac03686db051e107420a870d095a12dc43a886b10d218cc862821f07b620cc42b80b90192212c43090510922074c2e885cd0c1101fe08383d1079a07b419886bf083a0f2c00a801b08320f3443888670aca01fc0c480f1061e17f442f85d5010a36ba078c8710d7e0f3c00d8419079a216428d80f110d60f9c2828dbc83130f34335886b07ce2b320c2c1070cfe1afc03686db07a20f340f683310042005400d8419003e0c4438787110312159403f887110ea454c319866f1066212c103818510b2217c361830f10d6144c27c8ada831301b4388870f0622041c33f86db07a20f340f68331051e0f2c01080150036007c204807b00d621c443a915310aa0c1c33a8833107a212c3948207030a216442f837d0d8621ac27c810d06e205fc0c4886307720d1442b41858baa0dd2083c06d053207ac036828f020e21e437e87011ce6063403d886500da1b6c1e58021002a006c00f83cd10ce21d48a9885f060218cc0c2818b06ce3a04338885910ae0e4c41987a1024e45ac431407b87960f3403d418d8042005400d801f031901ee03d8408820f07ac43c806d07960f3437e87011ce60a5c204807b00d6008400a801b003e21d4432915310be215418087af0cea0c9419a883d10ba218439481cd06160b1c05c8106852f39cc03686fd002a006c2b2807f10ea219442f87af064a0cdc19a885d10ae21840e680d483d70a3c20c801b014607ac14b8878831b21948a9818d10a90a663818878851f0a3c35b8872851f0a3c1548874851f21dc147806d10b609fc336863305761c5414c82a68577216c13f83d1079a180c2c3856510e201ac18b428f85520a3c43a42a9802a006c2b28c6501010a3e42d827f0c662174147885f03ca0a9e72d806b0ac90a661e883cd03ca079c42f85ef10e1033e01380ce852f0e247ca42838056438a13ac15120f9091e31b90de848b08f476542438c8a0af2115c52b22d9087e19b82d28433015c5a542078dbe0dda0f9c4451fd5078e18390b683c314a473c41df8c8e3b52034c44500d107461bf862c80db1a6403641a39d6a1b2a05ec7650179067e2c88592833b10342c4419b8c4e1ee200cc02f0031055e20b8fde825f10845fb40fb804e46a2070c43303ad01360bf804c81bf10f42cc4085810a3762069c213103501e64038f0480db170403680790042005400d801f10ea1ba48a9407980f2131406f887901f621cc0698079219a0f2c00a801b079a394a03cc87300da03ec06980df014e0f441e68331025e0c4414f90cd03da42bc1e0897912de23bc1be837901c2197431981e9114e) (q (ReplayFast.packedGroup 6 0x1ad4183844b188e305c62682b9067e0e6463e43078a5210a475c82ad03363df200cc429039a0c1c11a80190d5e3e8c30285c70902099623f903c803308d429482ff142e13c400c8265003a3d5c6294265846a099429289a280330ffc21782d108aa14946ca8265003a306415c81330206211400c42659b2a330415c810304c90c1e0e68307061e3564188c1c91b5d0c3e2148eff08fe3f442e18e2886170c2c6bd8c8f1f1a406467a430b861214940e48db2861344c469b430789e20c16168882886031aec11e8ff302b200942da42ff8852268217ec2e710510b1e18482c683c7078c37942f98a42273217bc3d31c760f0c20489c285eb05141d942f38cc2198c1f442e787fe01547548029085e0f1c3e787d31bfa1f040c687331c06448c88291a520d6422433081e903fa1e7c40587ed0926185c23187c70af90b960818f7e85c320e4129847c85af093c7f742d5803a2de2082c3fb009e00ac68d91a500e604141ec42d3885608d469642d18056013c1fd842f0fa21f3c3e987b70f821ccc87b83d920d6469c7c685570fc90b361c98be4859709e48814015802a12ca07ac01501e9072e00a81ca857f005470f42bd802a3e5a15dc0150f510ac600a868c833b00540ce42af802a3cca156c015083d071e00a81c685573a3c2268e0b1c82152434c90d509b61d1a154c031085e45243bc87251c5a1f5c1eb91d708a507360e68ba683db16540f641cda226073206ac0d513610a4621a8290816f10a40a380b720690a9e01e914a85433b9c3518e4309d10a7e7f1829da036435a14cc25320910356167915b01aa120426a42978ffa466a14ac7d10f9e1ddc6fe8e11000e3862149c42f227e3d32148c8392036477a147c015084a387a141d1490efa477a13cc7d104d71ddc8a441cd839a2ca20fcc015084211341f083df0ac61d3c26d847a83db456408941cd974e33c40fc81cd15562ab41ff81ed03d6309a131c53504b311fc40741ed99e207e40e682591a1607b41ff806b089a098c71482310429098e2d481bb078610242378ce484b333c40fc81ed003a381461342478cd217d2103c231217907365d381cd1a123d5c0f641cd9a12005421481f9005207b46788235039a091c8238f470b3a18043d48a9d0d4e15241038ce4848f10bc1ff824708ad07360f68235205601ac204842903f206ec67883ff039a411c7a386bb0d6a15cc167853f06c630142288c1e839b07b40e68c2684ab00a43e887cf0fa61edc39983d907ae01cc0de839c840f0ffc1ec85850f6a07d41038f750be240bc15042478052013c21783ff078e1f443e787d30f6e37f43e0818d0e66380c7fd91a520d601cc0f4837301d619840fe82d50f3e1fac40582470ba61e5c23185010925091e674882307b1090e27d906a839b0734685421f8d6642aa0fcc1f9174d081e0278dfd0f8242b464691a481d310bc1ff83c7105227d48df8e67222e1f443e787d30a7a15444118ff50f821ccc401880908be41ac14187fb0fd603a426c41f983da10a40fc418f831e112475c41f9844204e20f6ccd519e246445d38cf103da07e410388290fa23a3c684918f1dfd081e09c917319e20ffc21788290f9e1f0483587d10eee3a3c4fa866103da0f1c5558d0919ba16547208e0b1fea18ec34e853d0f3907e60fc8ce50006423c3e78dfd1072309a0fcc42f07fe0f1c0fc8ce7154a2a8c41489f50fa21f3c74787770f8216547208e0b1fea43cc83586810c7614f453b41f987fe000c47641ed83da335206fc39d01be29820f6c1ed232233c20f6c1ed174d07de8df87f91ccd07be0d8859504c620aa0dac1f9036907b6718813883d7012421a8029223234bc22b904903ee07f43e887cf1d1e1ddc6fe809501ce0dcc39081b10b2a41b42d785ad0d0618ec2a687fb079200342328ff483bb09746fd8f1e815f02bc22b41d389aa04fc26941d1809210d43e787d31bfa1ccc04b809521123e3c12c825501ce3bba0e6c01d19e1072612781fb0e9506fe420871a831b0aac156871e827f195456940f782aa00ec81540d99aae000c620403b802a02c401d813f025220dc0be8f6301de03dc7c281c901b1062e37086e513b1062680d8f6e830b26d44c5832d1365049e00a83850f521b52092ce2b2365043e1ff8e12821b19e4778410b9c7a35c2083c3af0e3903c60ac8a1881b70ffc13c40c5885e145485140a78cd6132a050c42f1ed2404c1f640818e52043203fc02b208501ee0158e6680db0b7c17483ba804703a4863402180420fec2008b5a804306146da401f85be0ba41e0401b9ffe38bc83c401590e6006c00a82f3003e21a4198806d0ca23a5c050801b209a170200fc46b0036029c00f80150042131c011810a8043007c00a8021095e01ec011846b0142006c05385c110de0d241ea86e5126501ee00d801500da0f3c1e6868b0a19008e050801b0b82402c036864f00fd008600f846b10e6006c00a810709a1007e0508015098612b4262801f05fe0c04446401f80da008400f864f10dd007e05088730036170403683d10796007c3728fbd12c5007e198806d1d2e007c4b34021802a01b4010802301960324271887a8047008400a806d0046223406284e31139008e050801b0b821b94011833100da22040ee88908047005403680c509c6215a010c33100da008443a802301b63a5a011c01b0b82) (ReplayFast.packedGroup 6 0x10a40e68331011616a418781e300aa0a3c0a38305007e11fc86a8d8905ea13bc173c57705cd0c166d28ea91d860a8a169cdf31969078e0e6808b061e16a4214833102720a3c0f18317089a0d1401f847f21aa051c27782ad0b463f320f1cdf30b520ffc8c882d3007e11fc86a8577060a42f411881e31ae21ccc6f843058b5210a40a3880f09de0b9e29a8dd485a7314c1068d58851f10a415784490a523ae406a40bb85c6363a057c5251399022e0e68331011637cc05780bb197204e4016828f1df245fc23f8b7307f2040c7bf880f0a523782147c055051e369c7e5873d0e6612848898b72851f2b0c113c429055e14a406ac5a30b4a390c40740bb80aa0f1c198859d057604e411383351f961cec3a0873f1bfa1d8c3c3875d0f9e0a3c06a80ba851f1ac42ff86af0a6a3edc284842d0a92328c0898d7e8177148405d917f07f2116a05dc1610a420a3c05d803305a62d6205dc02d1fe60ca40ca81970176407a169cb43240a213c0998b46851f2c5c6478ca700663fcc64e824d20c9089e15d83ff0052089c7bf810319463b148bf42279b4a04be23f8147025d02be2e88139060a0572045c08b015e0c3418b9113051e2d52057c0af044e09662ce80d5846a18048aa8f70815f013c1ff81cd0272022c21780af1aee34dc39787c120d612346d6803f08fe43542bb80d51bc2148418440d5885214a48838fd1202e3752057c0af133a314a057c429057d022e0e68139066237cc04580d5015e089e1068c76815f10a47ed80ae841b113462540d581aa04060018c7681ab10a488980af857e2c22045c3fb07a61744214806b04ca14742928521020208340578e3320ea003c65c84091b22022c15c80d4841b0aec169831918e904062e882650a42147402783fb02020aec55787311f1a043c64a4101800602be19f8c14803300641a081cd015e04047028138820304e41838055085e0ffc17380291d5233d4867851d04b236a46d98a1701e232ec6c08f8d020604cc3988f2500ee056c08040af839a08342178227007e45fc23f90d507f215240574227839a083409c8227068b444c5aa4227a32220a426b87d1068a00741138c12868b325c41487d1044f3a3c2c88483044d083618381391be632ec2d4842f07fe013c0148f8d02061cbc68d87c10a3a14841f5848d068a00fc23f90d518f2378c2bb820d05510d1662b87671b510d0600c830f8b5604e200cc019050e37a402a81dd027104060a38529101e040409440f1885203c2182c3fb085e420c84783371b721f3a143c019060a04e41a082871fb63d5c5aa4287860e0a1c1874341839a04e41a4813902ba149428e84291bda1abc771415d87f6015475480311e3a3da4050815d0fa21f3c3db8dfd0f820f5c1ec8e0321a2153c0f487f70fd215f2182c01900aa10bc1e381cd07fe04e41828341068a0d2602a81dc868b08d48158f57005232947c6810303621cc4792800d028e2a5a1a0c3ff00aa07748c38d78860b0ffc02a8ea906090b5600e8002803300640e6813905aa31dc6f4801d06820c365b98ef91b590b5609c830d05aa31da141c42f05050b563cc82d4861b0c3419f8df318290c360019075003a099428e8521061a37921a0cde9039235da19fc03107f6013c7c681030e62346c3db851d15510b5616a8002866f10bc1fd8031237d0ca61668d7b072e3542193cc43229231e2154c42908960ab20f1c04f07fe043c7c68c968033073419881390032078c18c82a9064e0ca4290833596d63be46d2432986620c641838535062e0c3c19483f922fe2d54127803300b2383c4d6432984f2116a193c331063210bc0e683ff009e0c9c1948521039235c2194c33106321abc21483091ab211fc7dd4327863235e469b87330fa60bfc22a43198a6a1abc21482350c0a172c7db902909cd0aa601883fb0d5e10a40e68327063214841548d70864f0bfc18cc3fb0d5e10a47b487d10f6e0f5c2358fba85ff14846f141e383c60b2e11a855283c700640e6833103c60bfc16585250a4236ac77c8b7085970c1c165830f96863be46ac430ba23a3bf2183cb751df236ba17fc019085e0734183852505fe0a0c6bd430787f60cc40e6801903c63da43e887770f6e0c041df8319061e0c2c6a88397060d0c6618c830b1bd90c668898b4486170e64183c60d1371078e1ff804f060e078c29281c91af5078e1ff804f03c60c246bd41e387fe013c0f1842f19ea0c243e787d30f821ccc8358f8d091a0c2c77f847f192e2ae42af815509150c2e6f9830a860f35e417f830883c70ffc18383191ed2078c3e887b706010c66217852105a2477a0f1c02907fe10bc68d8f6902061f443eb87cf0fa60b443db87ef0f821ccc8de90f720d6043c2ab90df1aa235ec3ee83970d8220d40f1430784ca0bfe29285211bcd0996014804f07fe10bc68d80a11ed2040c3e887cf0fa60b443db87c10e6646f487b906b00e6155c5ef4019885207341988019062a0bfc11a83070d5e3e8c30282650b8d0c1e7ed8429062a0c1c2258b0885ff10a417f81470ea10bfe214831506620bfc183844b062f2c2477c8c52862b1ad476d42ff87f60bfc18a85251af609e486b431580620fec2948f690fa20c4e3db8a64861f45246bd42ff87f60cc417f87d11ed214946f642ff806214a417f8a1708521e943db83d708d63f0c7e881310d32))) (q (q (ReplayFast.packedGroup 6 0x166087805907ca07340848043003207a411782691e7a2bc20f4c0431e0206ac0e7c01917160a445eb41bd84d21d6a0d5c0191789059600890d282c71684156405980b20f940e6801917fe042600c83e5008601ac7808bd7081214dc01583ff085e435c73387cf0fa611ac3e0873320d638348d3405987ca01640e6409f8b363e4a02cc07b0662015c00c8bc5151a010c02c811b006e047429b830500fa423c0fa820b0fae3a843c3809f0356092414440e595ea015c5c740bf99163fea048c42f0e761f0c3e88f6480e714ec77d4061823a332a021c3e5008601cc09c8091066200640308b8b017e0a5c5eb407385260f9405f8043012200640bf813917ea2f5c0398b8b00f32a3429b8078817f0f948c4804280e700a402783ff085e0f1c7b383d9017e37f43e0818d0486380c7fd90f120d63da40b281630cc207a428087d10fa6104439985d300e6073c0fe874c817f0ffc0148f6707b243dc320804f078e1cbc8d3807303fa06f4187800d01ca02fc2308108848737f43e082431ff50a4e09c809100320a1c5788fc705262fd400c8297852e2ff41a482bb17fd0a5e1fd80191d660a5c5ff4293812200641fd8fc700620f940218f670ef60f5c5fe846b084e14dc818428f815241c2143c01906090a0e0088f90812300645e280910271081600c8bfc8123081404883fb0bd6006406f8af10122423c3e78dfd1e9a08141f2804300322ffc7ad8b8a840b0a0c048410f80322ffa048c01907ca010c045d18917ad02268c481cc80f72bc400cc429003208841f2804314b60066889801907f60ffc5d98b548033051c21483e500f607347f6801880f7024403d8c9b188501ee889814708523fb404583e500f6022421483e519360d0422782ad0a6e051c21484bf09da16e47518f9080f7267404583e500f6326c044408b8852051c7f683e5021e3a24045410f87ca043c64d808a821f267403d8429028e0f940218537097e13b41f28043028e03ae7c880111d8d01ee0488147085237cc1f280eb00f611ac2748537008501ee03d8c55021e00bc7a1407b885e0c5c147807b186103ae57c9191180d02460a383e5012216a47c580eb06a203ac0a380911f1616a41f2828701220d3c14981471f1601546f98f811af6081418c8341828e3e04214852d1d3237d486d816f0d4e04ac0938fb30a2e12ac0d34319878e344c64a8b411aae09541aa420581d6024c21483e509e2147c22782ad0b1e116c02a842f078e1f443e78dfd0f82025410290d081d7051c0488f8b07ca010c0a3809102fe0d3c21482bd0ba20a4c7c585a91be610bc1a983570632355c7b4834101d50d5e0a38f811af6147c7b48d5886ab423c22d851f1aad0d4e02a83c70fa21f3c6fe809502b604a4054813902ce325a1a8ce89050d0d3e0a380911f160f947858042869b1d041268ab08697163c41d4091828e10a47f68090868311ac8ec40eb9aae03ac3da90928123051c217805508ae1f3c6fe809502b604a4008809102560f9402184290a6e13b41a6823e862f16ac18b433f8f9e03ae6fe87c101d500660bf801885ef16a417b43378b46390a19ad01d18890c6664a8f87196d086610c8b00862f46445814167805a407a075cffb1c061a1c868837303d203ac0b387a70eb10c3e3e8908e861b3d340d891b085fb147c184401987ca00620dac02b0dfe3d3487b83d90e7a37f432087330f8a1f3c0da908885eb04541d48ede821f3114585810f186d02ee05d8c32851f2c0c2d58afc83ef11240fb40df805627d488b81fb01bd03a601580e883ef169415641e7851e2f62082c1050005063e01591bc81bf00ac1ff842f222e079c0fb4043839a006404480df031e16a409c830523222f1402182fd1715010e09c80df060a00a45eb847f04da0bd45fa85210086346a17ac44d08fe10847e88a9f0b463f3486a800f105d063e06f8139031e2ff45eb8b8b08fe0c141ff802905762fd47bf804381fa040c5cc804310a5063e5fe815d884e0afa06fc30f01bd041613f810481bf0cc45fe8139084e037c28e85250a4230045fa85ff031d037e21385d102ba0afc5c540898032073404480df02720bd417e830485eb037c5ff81391716013418291911789037e1fd80df053e2ffa06fc3fb0b522ffc16a8eb316f9022600c8bfd0032022406f81cd17ae11fc18282f50a4a3e8c60042f587fe11fc2138f1917ea14a47e88fa30d4e1aec6008cf5139a1f4c72a87331d3e41a45cc408981be006404481cc855738dc5c940a19c6e2e6a044cbfd00aa0fec7548bf5084e0fec02a842f066204e45ff8291066e15245468bc50a52188c600852519ea028484187d70f9e11ac3f78dfd09ce380c25f86990baa02245e740df81be073400c82ab027200645c5801905ea0c1e1ff830597ae3be457842f580322ffc00e8bc5039a2f5c5fa8ef90a422bc4027830881bf00645c581cd003204e415582f501be099602b8bc481bf00c41fd8019085e0f1c0e68265003a2f0c53e8a7b15ca3c6c8de804f0fa21f3c3e985570a9e1edc3e08733222e43dc83581bd01bd0bd600c813905062ffa168c5250a422fea132caf517f2148413242ab82720aac5c582d11df22f5a168cbff15e200740e48bc485570aac5c5805717fe0a0c5e242ab87f613c45ff8af105a2435a147c2d518050066045801883c7115c15587d08117) (ReplayFast.packedGroup 6 0x90e4dc89d30dca275a111ca3714560cbc523421f93fe27f436e89fa83d336c42008b76836b28044f989f6831726fc0c589bd137505760d28f13035904263358570817b019411189ce813710dc4eb4081874a06d409c83a501360aec084800d0b3a02f411e90bd2066009401f8549054602048f891bf169d02062ce823d2066152485e803f004a18fc35882bb02ba020410f91bf1aa6313c0f48d9e817b0e94084800d16ba00341d2809b0576057404081091ee2051c014821b1b0a31746b0804903f637cc65480a9057222b405e4223894e0fda10fcd990802316c8c38d5e841f0124754420580ca273c25683f68403354415c8c0883d3012417e41e7872a147c76041e38b7a09c20e7c48d0a0d04260ae8108836b00346db4109874a04220d5c4051bf1068e29a81a283373d8c8af41778572048e09989f0821f14942908dc0821300346db800d021215ec5f14109801a3174006810f0212073421a8d611b0a09341c982bb1b7a05848a7410f801a3f6c5f141098f36026e1d2800d17c50206218843518b500ee09e8f3a801b003412c8080805b148c8ff400d801a38c4040400d80320f94213800d057a0afc5c38147021202440168751047a00ec612808b077e363404d8c0e8213109c15f9113170d02a621382cf0cb21ad4277409b82662622048c147084e023a006c0c500320f94006821b011202040a383b3012100b60a380890436109c2ce853701b641648c484bf09da120478482a31b1a0b3c50789eb06660cb450983471421003677c8f9f0102051c09c8019001a00c40168ca0801b01541e381091ff61cec0d8824d001a026c0549022821301541e3815b025202a41864105847a455206dc53709063b6205ec1fb221e380405e873c818b00646b540bf869a443a05ec0bd0445022e0458d8c812310244c9408b86522c8c668408996c638f46b5408180322fb203dc535043d01662d08e42808735640018c42804711dc1ef40198112008c03d80810b22010c21083d300b20064578808b017e20a474f84890fa215240bb40818522010a03dcef9008501ce0ad82aa8087008c044801905120a7a011c08900e6164400c8023084201640218ef908fe372485c83f90a92435c3e88123017d01ce148802380322e2c0408023039e16a403d805902fe010c0dd801907f60b540018bf900e614840488f1a8047073c03d801900b205fc0408023003a2ffa011c07b003201640bf81e707f601ec02c80430032036c06280b90906046469586ab00d605fc168860d06520efc51f8a431476278425684c31482008c52240db87f601ec02c801907ca10244e2860d0a6a27042908bf4818b031421783fb084e01ec02c804301b61abc29a81051d264242082c0191731036e0bf860d01b603a619480df877e26e206dc6bb14a90316021801904d1022603d810e810301ec02c817f003202042d48bff17160b545eb4081803201ec02c817f06622e2c29481e70896109c18a8eb9055a3df423a819a80f7016400c808907a601ec040808b80aa2fd41838ea880f70064021807b01122ff42178b8b06622a3402281f907f2078a040c331008600645468081011300641f290110112016400c808b00aa3aa45fa40918fa21f3c3e987b70f821ccc082408980320f948088449011200641f290110117022c00c80911716015c21784570f9e1f0417985d100322a1c5eb80e915e102fe5cc84d715e1024600c8b8b00f600640f4408b80f60812044c5290189020675b8f030932210a03dc05900f6006415d80551cfa2fd203dc01902ba2e2a039c01d01c901660398829010201ec03983ff00b2174419f408180f6022402c83e5039a0064084900f17e901ee03983ff01be10bc1e3807b07ca073429b807307fe037c02180590ba20064040808b14e629c45c885951f7203a43e88b831d1e036a045c05907ca073422684e081030f940e680890662010c02c801901022e2a03dc09100f63fd2040cd831bbe180c1db853b1d6a2ec41078ea080e7006402183e5039a0164044808100e60cc42178537011600dc1088f411f8e115c3e78dfd0f823fec868815b091a20147758a851ded022e00c804307ca073402c8089010201cc57781ab08920312040c3f91b923aec045407b817e433c3e78dfd0f823fec28090d080e7022413f83e5039a010c0dd853700f601541218211023a01cc0da851f1f7241244ca89830f9e079418187c104024344040877280e704f4039424380f60a4c06f8091003210bc1e38ae91fea02fc8678f1d0f9e140461a40bf89ee13cc05f41b5803230020d5cadd201e2bba06fc01917fa01640218089084e1d148748f44811300645e283e50112006480880df107e037c02181bb03560ffc0da8089039f00645eb41ab850e423c3e78f5d01bf037c2d480890032090a06fc1ab00f6006404480590ba2037c5eb407b80f60cc40e7408987ca0222149c3d3050d0a4602180191e022ff2144c3e52021090e5c581e980062f5a0e7c0191716010c02c83e5039a00645468dcc81b711fc3104059803201645ff408b87ca036a02cc05907ca073402180190116073c5c5829f07f2372480841cf803210bc1f2805715e20ffc41491890fa21f3c3e98bd708121edc3e0873321ee41ac26691a68117010c00c808b17162f1402a81cf0bf60a62045c0190006022a084c0191715)) (q (ReplayFast.packedGroup 6 0x2f441cb802d032e04c409980fd1736028401a8f6320be02c40c9c1cb210e3de20c2c233029203b2077c03b06621b6c00681df0d8203bc5de8ccf156e061408283bf065205065248f5321863af2082c10502b208f48148fc481df003401d81df084e03bc00e828d0862147c0b58bd281df003401d851f03be1b0421383310db605047ed82352056387452b80ef0326090c1cb819b02b645ea121cc49168e32740b081031416279c7b1849e832708d40828207238e05647e2841b0b42167c007813f096e006472183f1157903be11a902b0d82109c19881cd154e31fc0a380ad1d46299c5028193025204b47b183830f5a05f451a80ef0186279a0a0c6c10862147c36d8b83174205840a08bcb072e052c0cd84792186281a0cdca0b033629220a0d1ed0b1e097489082b481cb024c218851f001a039486c818f02821f642a48bd10ebe0e5c82f8b9b0403040c77441e788020f1402490cf04aa051c5338ccc83bf109c5ed828d1ab9073e1df8329148506de006815d19b1061628f89cc8303295c0a586d71ea611e43688e69072e0e441c58a390cfa294c5048181063e00644f287a3096a13043f38a51104e293a0b5c459026b111c03286c10862147c09a415d8d8210c428f81cd00ca111c22c81358f9e04d46dd87c9049215e44cf850b07ed050602b800d238e15240c78b74826f058412b411b801a08cc06540eda38e45847e2407d9c86468a01dc07d1b9e109c03e803b001a326c09b90b517aa2e5c0768537206211ac84840ed82d6326c1fd840117c203b4577407d80fa057408d86c10db600348e98d8d072a0502040ce6905b202040ea85c4828309fc12781b722d22924715827f049e0504513415d82ba046c6b5415d8076474c2138f38826b111c032851f087a1b043eb87cf1b76207c3e485791dfa0fdc20781ce824b101466f411b801a046c03e40cb9c3a288203ec03b001a326c5ff403b80fa032c09281351ad21b6c568803b1a6a363c0068dd303622b5209ac0cb024a05345f54125819601f409a815d030a1b0404286db001a05346c68395036e45a40928a48836f289c23c8a22830b057409a80cb00fa1b6c1988d55187e00ec1e28d1100623a2459f8049187e10f404281b10b363c7c79b877902b60a3c391415d826a032c03e86db001a2b646b78c6b007610fc69c8e89029a2d9c6c6804903f60e545894135819601f409a86c1087a05740c2808500db166c0369148830b1b6c5da8a830075057603e80cb178104d6065800d17e1032e03e86db001a0cc401d813501963a240a68d8f02ba06141ca81b718a230cc583840103f60a2c75f90d6836f094c0db897f166e41941358782836f34846fb8b52830b344c62080b3168105766d48d751a8231cc5b780310802460a08ac277135d032e09a86db066200ec28f843101963a240a6811502ba06141ca84590fae1e1c3084185985e0724580415d8d8210c428f825308b21f5c40f859b0bb5045636d8331007604d40a68e89029e032c360851f085601f4006815d187630b457f84011f721f443bb87b721ee11ac090831d022a27b46b380a90402430c51a415d80fa1b6c198803b026a032c74484310a3e11643e78dfd01b631a459740db8b3609741858f1e819710c428f81350db60cc401d807d001a3a240ae80cb18ae30e45868031080207ec8e891bf08d6152412281e71899032e0068e8902ba053c0c281b703be147c29b80db01962c7c5a682b9072a28cc1638a4283bf0cc4006823d02a604147e280cb0b42167c5378e42836f3a242188b57009207ec89e41858862147c6928b3d0802012422d8aed0f9d057628f8d5d188e345c5a28d4702b638dc0654135826a2fd20a5ca5708f2290a09ac00d17fe046e21386c10a3e1b6c29b811594ae39a45f440cb8862147c1e28401009243641848255193101f67c38bed001a1b6c198803b00f902ce02481dc80fb109c36d807d17ea147c5ff86c1213d01f67ac86d11cd22c6a036d11d0bb500ee718806d007600dc78882be80db00ec01b81df001a0a1c734807d0196045435386bb0d6a052c059806d0c5e44340db819305ea137471c907702b901b60368242819709f4143803b00fa0034734811b1cc60d1c0bf829f09ba138c4c589d3136627444e481850c6a0bec065813484fb439c143411b850e00ec03e800d1cd2090a03ec11b1ce201f208dc0370b8647047258825023503160628d608077077c14386bb0076052c29b89b7022e0b0c0ae403b850e1aec0ef800d04ee269c2e1803b1af6365413e8e63068e04f40c2427d85020d6c73787b3217500ee0068e6905aa1aec21382431ce220940b2803a83bf3004143827d03be003473482aa85ab077c155427d850e0034117827d001a39a429b8a1a84fb39c413e8e4a850326644dc8281135d0afe6e3801917e5046e2f6811a857b00646e342bb8a5e3b22155c537053f27344e986e313ad0a668fb8d4a831f10040c7413f8cd604fa14bc4270ea1081622382048527109c18a4291887a3d52139c43f20e506ce8fb81b2833f19840cf424785da0ba4139824680fb00dc4128e4b1f5a0c6c03e4289839a33b2143c42723b502061ca8222801b00341d28be31c62020207ac0f50945068e20281a284d3017c202875280cf1114034907b00cd07a60f48dda84b3274c4eb86dd13a9019e0338ff905e1) (ReplayFast.packedGroup 6 0x45cc04583bf1b1a31b4680814701ee32cc099824d13de05c44f440b5819603b40b5801717e50266065800301da05ac00b8c6d087e34040b08d3b0aaa09348ab8098802f005c0018c668037164400d4083870e0a0200bc0b117da000c00b8147080a017c1529173085200dc29a8195085210fc40784ed0d463e4405a80d702b63f5c36c871b0982020c0fa824d2019035e6c6812b1f6603a467d4017828e10a48b9853501ee203c27686a31f2202d400b84bd01ae3af47eb8e7502f9035e7d981be802f3e446c68535087e005c0fa8cfb1b6e0e4c8534017802e11ac01b808301ae05942a48caf1b6e00bc69f419580be14d40f9844502120a820b5c18901da032c001816b18ce10fc5f69173032a36320ccc2a10c5618747704197a0c620340038edc832b2d8c0c9c049017f175c42380bf0e760cac57140418082214a055c20b0a7204f40b480ab1d5605b473b41899d122fb207dc2b701f506160c4910281e7047429d83b5034a06b41d38ef11e4e071c07980aa83030a8c2048a4c827f03b405840f589aa03d426940898112086c1e1813e803b0f1400e8f2282e33a0c1c38ff681eb119c07a415d880220fa004c15d001105ae044821b0786368409fce3b132d03b60b5813f01da00646e1413f827e03b4065816b02e105de0fd90fc82e310c477f85491c6a481c0e6416b887204fa0aec8310a0634520a5c01917c505063448b8a827f03b40659189180204de29a89cd0a422e9a08dc5210495042e29c8151075e04147b590a8820f086c4c74081a3ee0acc04041058a721acc0834081888e019486e89cf158e1294255853f0102074a076cbed04c6376a071c0fd01c503a60b08393140d02663a08098819735c46f080ed019603a46e740ed81da373c00c813b1b7903b6065821b16d6042c4cc40cb9b9e032c5fa80191f4236f2065cde10196340a074cda516d6000c200883f18dd032e5fa80cb1b9e36940018c6f086a03a48b98d8f0726165412680bf067a001c112878281d302c46d240e18806037e3bf90eb139e14fc79840cb97ea00fc6e780191faa36f2033c4050d66068c1d583a100cd02c671d85de8143100c82982711c4e273a040c2b1094a1c4c34882ac806b14d45d4401f8482269a00ec7430b61000600e80350db600ec00080df01d100060008beb006a00ec36d801d01d202040008035003a00ec00f823901c22f0c13c8bb6810300040068bf8806b0b2c0008dcf000200ec006801d0102363c5ea8de3014204c40998b970162417c71b815b0a9210cc6c783970a4a00640708be10fb21d7c0cb80fd005a2bbc02b803500be3d8c0c9402d805600b2050c001003a00340408d8f0a4a0e5c6f1801901c22f843e887d90eee1d7c0cc819501fa056c71b8b9702062bbc202805700be2e247d28f1f176d020619886bb046647b48e391a3010227742d0859f027e19a42a183ef00322b22040c3310466032a016c401237d007601d8d03000300ec36d800d0002007421380a1005a037c6c683bf0652051c7c580911be602a407686c1010234440bb8c9281db34e40bb8cb081bf1aec0ed81050cca037a040c6db14921b5c7a98f590101037e36d82df05d2199c1e08a58803f12fc8d186db097207fc35d8427001a3874065801f14b1032e21386bb234605248aa85c7238a19547be40a1884e0a34016c00117d900960b090271f4e00b200ec03b19f60006000801d0732009413f803b0db6213c06f401d8a3e00ec0e680a1003a032a072cf590559032e05086c10076073401280010a3e0cc436d800d0196039442780ed072a307c129897f164a101488180ef8fae1f3c40f87c9052103b613f83bf0281039621586db0296295c51283951c3a094c11e8c1e819709fc01d86db001a30845538253020a0efc0b88a4922d2288a050c03b008f00346854025800210c401d800d004a44243eb881f008e1b0404f404784fe0e6402380190a3e00345f380a1040a003441640a18db612fc0e740478a3e1b6c00689cd13720d841df847916721aec12c89d7131a12bc28289ca804b147c0e68025003a2eaa012c6db17562dec360825313ae45a44d7401d826a440a000c03b0db600342138001003a0094023807d801a35e2023c84f0d8235441df832914921b5c7a98f591cd2387416c85c503aa0602012c1b7001a336460e80250476036c66140258d82109c36d80ca803b1b6c0068bc9173e1b0408d801d0862147c00c8459026a2efa00ecb9f026e2dfa000c427051a000402b80ef084e00ec36d800d004a011c07286c1003a01f4050822f13ae1b5c7a98f5908f239a416c86c90301028601d80ef0002009405080e480fb10c428f816b1799011e19891ed238e16842cf8549031e298c03e4025801a05745d5400181de109c01d86db001a000411a8e1d004a1b0411a8a20804b08d48158fdb084e10c428f804708b21f443e787d90f6e37f43af802501da0e5c0c28b0d0402305a0c2c161204e00b40998b1e81db31348138b4c804b08d41038159004a03b2023cc2b1906079c596400181de109c01d86db001a00043608047174e028411791ab0dae3d4c7ac84791cd20b642e2865703022e048dd8bae83030e5c111411b8a3e1b6c0c040a1884e1b6c360800d0195011e213811a800310c428f8bab171e116473e81610fa21f64023800100921edc3af8af5030a)))) (q (q (ReplayFast.packedGroup 6 0x9652d80490852051c533806100b610a40a38a6700920092030c147015a10a4221849d0a522e548338eb91fc2055a02dce7d00b5009667481dd1989003e0128bd7001e44940a5400f8296003c40c8b8b009202cc5fa404597162fd41078ba6801f0cc4222800d1faa100c1388537001e0114034907b07e615dc2c08f151f9a074c85581a10222087477985e3031601820a8c427088e058c156859f0a5212747218fa3207100960128bd68293056c0b081e11b510286294912a804b052c050802480e3181403840258296206401240cb83fa07ba053c6c70e3100960128089019601248c48e7d03990096198802504e215240538b8f171216448c490f916f5029e2018dc90092029c5fc81dd176d029e8c48049016500960128421014e11fc7ea840304e20044007846902924684094812d070605f417780f9058a14fc1fa40a782a211fc7ea840304e233dc29b80a6804b00945c68c030092077409d8bba804b108c8c4847f1faa09c47d1801102e605e450f84ef02622e9c5e78bf517160094600417982f22732053c0a71e0e003c5ce86b882f316ec273417385a22e9428f8bac82e3300428f8bf482db2f2409a8bc282d7100c66f40c5886a03120b2c01916b904360068b72821315ac77040f5a0f60f7205ec3230d2a0ab2059ce7d174d008e201802280771f3c6fe803a80c3180c600405d98520034615405b98a202cc690403b8092097485640399fa63a4468a401380a200e47888051007602741988407023a14ec0b9803900c2004c02e805b0d9e05bc0b6810d01e9014605e801900a22f147d08d60818b10cc62340bd9ad6014601d809d0a7203140b28051017a1822028c05f0076027419884450212014206ec43101b904961278c78818b03147448bd6818b0594744803b024a03140068139171615bc5fe40c5813a031430441258006003409241659d12052c5f6410b801a3712046c539011903be28f80ee819700646de409d8c1e0034306403b9df20274065810b007505561938138813b3be404e4141886a10c45c4409d9d12027208ac1f1022902765e28bfd013a2f5a077c0ef08b102763cc8189019602747f48bf50a3e050204ec7990312027400c883f1709042e298811d02de04f40d241059ffa203472040cb819605540858fa10579032e0658533020a05520aec0191b8905560658fe90296042a08dcfe91ac104667f4814a8217376c5f680cb0a66041608e8f7a81db0aec75640cb803e1e6c06540dd886a412a065cc01003e031629d80bd884e02363578be8808735b42908335011a356a00fc017003e35da01ac019007e3f546b0401f803e00d400b82631af500d600b8d590196005c05e8d6b19aa148402180cb002e007c05e80c51ad633546bd80350a42325c2148535028e28646a88133140500d6202853502aa00d408c8e452056343452e80dc81d300cc70a4043808605846a38b4281a3017c0d540bd803e005c05e803f1ad63f5404140bd817a032c00b8d7b003e35640628d6b0662000c068853b08622d0c07485e908a903a61e28c43009203a46bc859504e6435a068c401168502f600b801f1ad63e8404140b58016034204cc20f16fd02360b08d46803f032c00b8d7b003e023429a82f919a902366118017021635ea041c0191ac1014601b8098803f35ac00bc0ed002e36b400b80ed0196023405a80510862007c8b980f119d614846f590fa803f014405a808d003e005c07680cb028e020c67583bf059a36544fc81330b6d020e0a38429010614847f6823f14e9020e041801902ba07342148447055a14d4069880f0a8a02f2075c5a301a502d60468429003e005c076814f00a202d47f680eb16b2349c0fd80191b3e414c124851081d7042c60640b580a20234214801f002e03b405a917304ea349c5ac90a518b102d602880ed003e005c0658431016a2d6462c81931b2902d6046814f085214e40758be8811b005c07680cb00a202345ee811b1741019e29c8066811b005c0768c2302162f72033d0a9020a13046a7401fa2260144065801701da308c00f808d016a0064218808d08b21f5c40f833117ba2f4c2028067139e26945ed415da3ee2af2046c5211741007e00f8051002e03b404640b58d122e0a046c807003200dc5ee8a7f01322f4a00fc08d003d01460768da1002f0144080801700a202d4065843116e604fe200884881ff00ac0bc40b580a2444c5fe408f8a420612028c0170006032c04780b500a203fc63d80030a6a0be461340ff8862000c07f8b0f0056100409bc59508ae399c3d887d081ff053c21484310a7203cc0158401103a399a079c0031611022600c8c5c80a302d400b80ed00a207a441f4051802e023c05a8089027e00f400180ed01fe10a406b853901d205745ba8a6918be0142074c539029e10a4123819881af0b0441f40b5a226023e00b8003011e032c05a8bad1fba2e4205ac017011e04dc065408f811e02ae0018b8a811f005c04780ab02ba2bda055c10b1845023e09f8017006e00640478f111b8d02660558268811f04f4403803700323c444d38acd01e502260018082802f005c6eb40839fce00f40414017802e03b40448b1517d9020e2148fe7028e0044047812d02523d8c04182eb042e08fc1a183810501020e0be8fd70ed6020a00bc16b000603b406580171a0231b40b08099016a) (q (ReplayFast.packedGroup 6 0x112475c8073085237d40fb8337055901ce01a8f0f00f100ee01a800f0002000c0158401018a399c2358df50075005601a800f000200ac20083d3002a01cc03182291ccd0226304801e80e7005421483310a5602240398449205a0abc75c84670b46051c0ab40898a560054214833109ce1ab40398449055e3ae40764073802a00d40078001066201840394015806a003c0008003002a100404480988087335c0218d72811302e48168035093a020a00ac035001e0004015840107a614e4033801500c6211473340158852000c0158401066237d4115846b002a022205cc00f006a000401d4073800600646b18c3d01ce359201dc00317922f1c0738b7e800300d400780bb00760034000403b806a01cc007800d017600ec42780b908d643dc71687d321b2147403840b980e61abc21391ee80030f4c6bd860d000101ce01a80bb001e03640394099978602645cf4073801a00ec2d48401078a01cc22b87cf1bfa2e4c5bf804901fe3894856825503ca032a039c00d0076100405c84570f9e37f45bf80731c49036601a8019177e00d400680bb0076003c015840101b23e8c2358e6681b300342008d7b179200340b690d68177006401a800f0662019c05d8df3109e38c46a88061052607346488d0f059e04cc15c8147130d02ee006802b080237d46c3846b01130314733407980322efa025c00d0662012a033c0351789018e21a843101b100ee21984311ae900d601a8429051a00ea02cc6050d5e104c29a85cb1f6e139c2a080588077003c01d803519e637cc83a840100c601e464d81cd0032043c0338d911b9636fc6558133072e3b9478d4067885208840334079806a41d429a80718852051c7f3828309d9018e83a844b042901162238214806b00ec0078331008a052c01a8063001a01c45ff800d216a0b4486c8bf5026a3002038c063006a47dc3118549031e2fd201ac071001a018c2008035216a115c8e58ba5175604d45d64035974e01948fb800d14f247d401a406382960136006804ba3ee0542022c14b001e00ec022804b17fa1004198804d00f22fd40c78f1b0a422ffc2a48e3b0fb22e6413682090ebe040c4cf829902b6018c0c88133179d01e6015840117ea063c78d8e3b0fa21edc1eb846b0365012e025807180f20732033c40105ed012e22384e1174d01160a5840b0077003c01d804500e2012c0338235005610046378f1b0fa21edc1eb830108d6051c8c08ea3143e16d2033cf87184d012e03880450076003c20083d300ce012c118822d023e02ea025c00f0076011403882a72056019c1e980890206012c08fd0bf031d012e5498a9518e230cc691804a81133054608816f180d019e2008089046208b452d8066817702ec6384089a196309a038c03b001e022411a840100e20c0425f8e2d0a3a1f4c86740898092011401d800f080202247548de1023e08b40b2411fa0560a9c200802b023e040c83490e50e621474189411f809210047548cb702923222044c0450076003c044822d14b6342407b8c81009210a40158401078a04e40a382550aaa433c28e84ed0d323a9a044c03b054e003c01d90cb011234240ac84011c4204e2044c03b001e01c62148147229600440948f9102b613b428e8d4680cf30a460f82e3183501160228331007601840444045801e00ec1988a5b0056100402284350e621cec3e88f8f1c4a433c0c180610399011601584010f6e0f5c2358ed2802b10a40a78e991bea19442968449055e3ae4076801480772e2c0b9800f080201140b9800f00ce16a40c28141080200ec22b406780322f8c0078189030a003c0b9802b028206245ff840106622a2c543806702e201c486740678802019c0ad913f1c49019e30183b7151a111429b813d02d202b46b381a700ce047c42082671a7a3b442fc418981ce2ff20b9cb8b02e6003c0c2801917c610d420081e102b60a74712418597fa05e60068bfe819710d4015840101fe01fc393802d1cce0c0c32082030ab61db43098f20809710042aa877b0eea42cc3de900103ca012c39280ca82e72e2c007802b080210d40b981bb15162a1c0e8845682e7003c2008a8b150e07ac09c40e78b2210cc20090d70fae207c70d87cf1bfa3acc02480ff00fe1c9c8248e2501ce0c0c130825f0f2505be2aa818e82cb04e40a4c435080215543bd90410f6a38b46fe87d31cb104467c6847280e307ac0e8403585b60b7429d867900e10096223806508520aa424e80a1033a0fdc34885830b4d003e012800f1ab10096012800f006904262d480e0804b2f14007c00f16aa003c012816481a704f4296816f025606a474c402588720092034c59b0f750096578800f8662003c012806901a60064084820d189d04260848a5b039904260248abd044e39f46cc40d3807e1094006820708fe3bfc0a3880f09de299c17340b38c9e15dc35e4069801e009421c91250662314c52d804919ca018473e8da480b700fc21284450806008c3bf907b02110096007802500b6267421490751be6088464d81cd003235f464f8d1d020604cc15c814704b5016e0078cf3004b003c012899d00b60064627405b803236740248429028e299c0ee8d1c804b003c198843918a610a421a8a5b004a33a456281491c4a37f43e781d71b6614d40a3806101a603c453380f71b5218746c08d25194a148416781330675) (ReplayFast.packedGroup 6 0x72409c40078086001c00b843900c5005e003800d15ea001c01d80170002003c13f800d15ba094c13b89af03c6266a01dc03b0087001c5b9403b80760cc4021800700c700045aa403b800e2dcc0068001001e01e400bc00115d1001e0038439002d008e09d807e802f2ff4000800f04fe005c0068277000e100c6318e3d043626441268124802f001c048806306620004007803b013e016c212803f00ca111c8fb833104fe182400b86db01ca100c011877f139e43ac78b8f51158e44d41588e2b14b1027e031800701c20246003813b000e01940318001001e111c048840304e2273c67c80a2812309fc1208e3d0436283203fc27f048238f40834043807e010a03cc27f02d5018e000800f04fe001c006816a8087100c86e849b0846111c07a83e080774634003c007000236b2003c0071c6200560008bd6800f00046d68001001e003418881388003001c0008043002a006401d80d716bd00ee01d806300f2010c00a800107a629b45358689107e089c5b5851f03d203ac901407980022bc2031c00700022dca01dc00100762dd2021c007000201e400ac063008641d400a405d828e205c7f3404b8696480a000c001009610d409f404b800e0004025805d00fe09fc001802b08022e2c2148c2718de46f471d81471fd901fe000827f000e012c001801900763174294827f093a31e4613901718f60274057404b800e000413f80030056100402e853700fe012c0488e6708d64162025c001000e012a048c43118dd010624181170082151a03fc07f1e1e09fc0018019170901fe2968429029e400c6fa405d800e000413f81008077001c2e8843300760174050827f000601fc048809f014a094c2148df3028e3f9c7f680110252056c7b182770072453c24f89851642061c4c0409f80fe028401d809f085214dc5f486990157297c802880c813f001c050827f0006024402e8b0700fe00ec21983c5085214dc5f48699020a390440688150f961f5c04f84f52205024603f80a100ba00ec1988019085202440a38fe71fda0044094815b0072018459940918076028413f800700060064198805d0121029600380a104fe000c02e8b088143010c01d8015046201fc8b980f10ba2001c1e983c31c76181c50e409180c22c1203fc00716e6017601d8433000e1004015800121ae1f447338e8f08d61a8413f800312fe31da01dc05d0076001c00c806304fe000c5758af315ba2b8403f8d150e8237f440f87cf1062442435f80a115dd01fe0ad816103c22bba02ec00700ba000201dc00700760174578407984fe03ca02ec97f009709fc055402d877e048a003c00700322d74016800d009500b6016884f005a001c02180791c62051c0388fe70a3a0044881812d0fa2017418e8777024101e622391f7005a10ac1988091055a16e42cf85a11c8647ba036c24f04de01b42818faa80cf15e46a487d680bb0a5457e404b800e2dd2016caf1000f001c000800d003200b46e2400780fe213c03f804b00ce0004200800d014a03740038e3108ae1f5c3e787d30f0e37f439980b91a620172003c00d0096029406e807f00ce00040158401029e3e2c03c84571cce1f443eb87cf0fa611ac3b187871bfa1ccc7a480b91a62001a03cc07f029e3e2c0258067000200ac200800d08ae399c3e887cf0fa611ac3b18dfd0e6601e405cc5d71871029603f804d86620182025c06700021004006804d009601fc0a9814d22e60c043df8e2d0e6e1f4c22b843123c234148768d40809b01fc7188067001a364c0528331000201fc02680670802003464d80b9086247846828d4103f60ae465e90fc8173100400684570fae1e1c6858e3d21f902966f9807f80ce05e2003c1fb1a6e0a2c03a8007038203246058395183101e60fd8d3701c601d202ec00d0b52313402e81771871019e000802d805610042d483c50866435c0168e670fa21f5c40f8777229219042cd806708be1042033c777049e46e403385970822176c2ec86850a7a3d3a033c65f0cc21772022c43508622c1a021c0150002003c1e9801900c610a40a38a6700862d245998df300e62c645af855500cd010e03180150076000400783310086480c2c781470852299c0868061165238ec87c8b6a8087018c2148015028e299c01d8001001e0f4c198804304322d34598807304ba20846c84043808a10a40a38a6707a637cc039807900c201fc0528b3d15fa010c59b40a5885215540528b1f00cf019c0f687690d321ef454091ee814b16447cc90f9101a2c1c04cce231e3d01fe5bc8b3b161646ec5b64079965a2bec5908b1116563c7c8cb806680e710a40a38a67046a3a8c0948f91025a0e0c19180bd0c36189472340678aaa044a031c00115e1010e0b08321221100ee00a800114b62bc201ac42b0896058c0bd87ab0bc23f2405240159686000601a800f005610041e980010006005401d806300ce010c0168e6708ae19042aa87cf0fa637f4399809900e6012439380ff00fe389482481e50606080c3b6876f1e421f7430a8111154101ce1e980630802010c22b87d11d1e00b42aa8d7b000601e2033c00f07a600d4000803b00c600546bd802b0802019c09b807280f330b48b98abb1aa101ce0a78429005610041e983351ae6147c86787d10f6e3db41eb403b8a5200d400a8d7b007602744e6852519a900ee198852d0076))) (q (q (ReplayFast.packedGroup 6 0x32621482cf0ca619648f740c784ba022a062c1fb0e7102d615c80b50389022e70b8f1e806f3c7c01b404583622b54022401d9e461d0440f801d09fe20c2000c001011502160008084817f00046ee40bd8002376205dc0011b1902e60008bee8163000467f40af80022e8a056c001195d02960008dd6814700045b240a18002374204fc00119f9026e0008d6c812300046aa408f800235ba043c00117d5020e0008b50810300046cb407f8002368a03ec0011b4101e60008ce080db0004658406980022d9a033c0011ad501960008b6280c700046e7405f800233ea02dc0011bb501660008ad680a30004694404b800236da022c00116d1010e0008b268083000459f403b8002347a01bc0011a2100ce0008d3a8063000459a40238002331a00fc001190d00660008d38802f000455a401580022fb2007cc670003000400a800d00462ffa000c0012226005c000800f00ae004c2198ba700322f8c7f4840517ea273c0339108802f00040078057002e03a4041401780020994007c015003e005c7188031002a000413f800f001a00cc7f48c6f22121f443bb8154806700640078c5c8063000413f8013001e309a00fc015001e000400b8fdb1885005e5c5800f802e003c00080150476007a00bc045002a003c00b823b0002007e01b914a802f007c00b800102963fa40214025903e01a200fc015001e08bc0008fdb086a0cc42138059029630047f4840517ea097401840178002005c009800f002a38c45d34017801e00547188001006e084411787e3039a06f47a0400f803e005c0078435004a00ec02084590fae1f3c3c38dfd006605845734033800200540198ff31b1e093419e4041802a003417f403b802e003c21a8015001a2fe40b091090eae1f3a012c017007601f400a401f802e00047f48040802f003c21a80150002005c129808f0272007c0198ff3004a363c1c9833d229e1e0c3c0878700ee37f43eb8e1908b200140c180cd05a5009600a8001003e00cc7f9800f0272005c00c8fe9142e36140008fe904a6006421a8393067a453c3c187810f0e01dc6fe87d71c3211640028183019a32a200fc00f002e023c01240178076003c00c801f178a012c00b9109008e1f4200bc015000200cc7f98d5102fe10d40498f1f03ba1de43928fab000a1d243eb8459002e060c066404b8236000200fc03b003200046878fe9003d011e3bb8f1e80872fd40478bc4803f00ec0078d131c9a003c00f8d12807700ec00080151fb605e201dc001002a3f6c0078435008611643e78dfd00763fa4007801f17e900ee01d80008087000400a8fdb0a42052c7f48bf4808300640858014807700547ed814a801f00ec02180470096003c02883c5086a04e4020806d19a9014600a800100663fcc0068cd3199234146c781b115aa0144683400f802a00340078ce9198a338c06d8ceb00a3051c14b404b8076010c5d340478076010c00080151fb62e9a022c1790029010e0008015001e01447ed800d17fe04e40008015001e01447ed8bf501b604f47c08c00807700047f4803a8083011c00a403b839a005421380d2802b008c00a403181de000200ac01517f9007e0b082b4802b008c00a401781ee325200ac001003e1e6400a801704fe004c5fa8b8b1fba2e9a00bc331178a005400f80010f3200c4108803b17ea05045468b8b02962e9c0b0805f080a391429084591f4a2e643e787d901fa37f43af8191026204cc5e780ad056a005c5ff403b8062000408e8f0d0a6e2a3477b8ea48063007c007803104fe09041b64031978a009400f9099006248245d34031803e426400783c300021e6400a8141008202c401883f91e520a6c1b64031803200044e191bf080a00bc0188c84804b00545fa401f803e008e8898000803f003c5eb401783e6034416284ab02850056000911302320002007cef90001001e78f9197022500060038001002a2d52003c007003200545ae4007802a001c000800f002e2064022802315ba007c13840099bfa0022011c015008a001c000800f0046100c3bf801f8a92007a011c0151611007e12681971c15005e20191f7002a001c2d4801714d62bc406f803f03f1005e00a803b15e1005600f80170029007e00b814b002e000400780070b52008a00bc0010032007c6cd8e35003e0004007801915962b3477f8549084a005c00385a90512009475b9173018e165487d90f90a4a36f46e380ed055d009677f85490002003c0038e3d027200a40e1401f803e10d402484390002003c003802522e602fc6bf4025803e00040078e3d2141007e00f84390002314a00fc001001e001c214801f029e414c7f682491c7a144409c401f8002007c2148abf23ee019400b800719ca10346d291090fa23a3c90180ad00961204756401f803e0194236805b002d007e0848006802f005c00080191b36007c77f8549000e45fc1fc8f88803f057400bc0070b520004007827f0c12005c21c8062802f001c2d48001001e09fc304803b004a007c02180171b4900ee000800f000e09fc2d4803a80c709fc08a4043800236ba01dc44700ca182401f8425231a100c1ef83e1003e037c86e89cf158e12940408e271ea203944cf82db193644d48af809a802f10cc09a8086800f00640038b5d0032001c6e18019000e00346e2803b1c62005a01dc019000e2f8a00bc001001e) (ReplayFast.packedGroup 6 0x341278027050a1e0c3c287770e6632b416b402380ca38f4007401b80ca004e081801e8013000c0bf807d001e0ecc714801b0012004c4dc4017802e02da010c0170195007e03580ac801b01ac00f400180020052003c00d0111000e003800d0005007664d8006803700348a84017889a001a009c00d013900460068608801f019c006c015133a001c2a9822d0022036400083c3001e003402b8215041a111c303818080230004052400fa0ea0052006c53500260052000c00f064a01cc0078325028e00047c880111fcd00060038c9b001e0c940068df3028e3e2c0549113025e01f490080011dd9003601a8006800312ec0068325052e12dc25c84a500020efc86e8017024e43040954017802e006c5148a2f146228b436e8fb080370ce451e8a4b13c63ec401080c30d8201b200bc1b5043e3ec2007c84f017500261cc805a800f003c00a801b002e02bc00485290852001c13f80bb02b245cc50c8d89007637dc04180d11fd2034c03c401b802e001c13f801b003a38d4068401d8036005c0578009133a001c04180791fd20b84040401b800e02bc1298f230e821e1c19e805f002e38d403e4017815e00242148017029e3a6434c80290156001a00bc0af001200a40118025003a02ec8b9910708d6006c028801700c10096004804d0511008e05780230176001c014805504a611048429005108e20341958a5e8047001c01480af001214a4214815909da20e434c873b1d1e297a00ec00700a600a2003c00700130024031400780ce00544be8029000e00ac016801d002a1554294807f004a02bc011880d14bd008e04c80ae803b001c01580db0a5200540578029006600c401d8025003a204452f401d803a0ff400a8a17003e00bc3998e2d20d20f5c7968022805b001c01580db003a14a400a8a17015e00a4016801f006600c401d802f004a0ff4795402d803a015406380ae8057005421480290b5200fc23f90d5040e02cc7e84007802a25f409c802b002a03c450b8007015900ae00a80290a923bfc06c40078176001c057402588521a6434f84ed02b202ea00ec04b009a0052004c06b0011004e83a807080130054889801500120074009804302c210a40a38a67006200ac7d58068802702b4009801508520024014802b0092009405890270e76051c53380c100310096012800900bd00960148049015a004c00a8103204e1cec39f80770ec61d7401680bb22e603c401280c1006500960129026805b05840568013005e0f4c00a8429005204cc0c8851d028e203c533846b01b202d409c401d802a3f9c0048013002a00a4015803d003a01a402180410062058401c401d802a00f400480ad002600bc0158049003a023c058801902060314813401d8092005401e80110012024c009843f09e200ac0a3805d025a056c0668383012a05f439d80f90eee00dc014801d04a626aa009c013001200544ce809700f20244129802d1ede01fc3a08787067a0112009c015002626741a24013815a009c02480150852002430c82e507f245fc04b814714ce031c01d4009802a004c0428047085214dc5f486990011021652d8014808f00a421f85a901ae35ec02484290a6e40c45f48481008e02141648fa91acd02168a580111b162852023c02b004a023a009c4f1002a1b6c014802b0b52296c0444009805210fc01580090026390474885d6801300a452f80091019011607880ba805b3dbc12980d48053005404d8047005a00a40a680ba805300b4165802b008a023c0098df3009200a40fd81b100da0ae40e087611bfa388c6ff4045805a0b2c0498441010a011406b8049011501160168e89085602346fb8044805b017c0a382cb005606ec0bf884f017637cc064809f011e01b414b8393057200b204fc09302fe213c0158277010a0a5c1df80011351011e015809b017e027c023873a813f444c051802b1e9602fa04dc13901ba02e401e914b005604e406e80bf01be027c05c9173017608b404d80a10e821e1c7da40df8272037405c803d1d8d0376718801481ab1cfc3f88741103e1104360852302c206e477e4025804a1d02066c3871fee09ea050c02b017e3c8c12980a3200e380c82e80a0815f00ac05e4097805636ba009c01300d1021e201804a805700ac4ce8014805700ac035cdf3002900ae006807d014a00ac06680148057019406e80ad010e00540318429005601ac29b80590662012c22280d480d710a403580590662017c02582e5012e11140f4853501a9025e0818161204e3e9c6a24087810e018c1fe802b05ca017c29b83fd087600ac1e28049101e3bb4235869907ae1ef43da88151bfa1f040c680970f1241bc128848f0b5e067c2d9408787fa00ac04382e5015e14dc1fe843b005604f477a8e8f0f6e0f5c2358def09d50376056806500ce018c00a8a5b0852012402f90270e76051c53380c10271035606a82ac80cb036c03240cd889214a475c80cc818306c42aa802f078a1d8c3db8167038a03047ff40dba2260052053c6a5014d036671d807c81af004c02040d3810201fc1268f34816f10a415680cb016e3ab2029c59104a611041c982e1067a453c3c1878102c2057c7478dfd0f9616bc0ba8f991c3232fc418854b00a61b14630857e80131f2c00440d18026020a004c441001101ce7ab8072819b084c11340cb890e416a063c441018d)) (q (ReplayFast.packedGroup 3 0x6c00f800700ca000c03e800f1c7a001405d814500f5001e001807d000e109401f833100b200841f1856b226a005a002c02707260a2c3c1878500ee1ccc03a806f07f20014875846b019d001e0328013001a0024032800f000e006405e4007817a01940fa800300fa007c01f800f000e0fe40088f8d0e621cd403b87770f0e0b5c7da800b035e02ec11b8e9d03b204c407d401180ca013c0434007801e000c03e86db084a00fc1f090eb0a92158c003801100b20cc47ec87830c223ed41c680bb046e277c25d80a70909006612782850f061e143bb873319de0b5a006c0650046003400781c901790036032800f0032) (ReplayFast.packedGroup 0 0x150002007402f80a50012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25575 : (runProg 6 (evenMask 217) (s25575,get4 s25575 0) p25575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h38 h46 h52 h56 h72 h77 h85 h104 h108 h110 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u109 := (R u110 (R u101 (R u77 Z2311 77) 101) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s25575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1010,Z5155,Z1010,Z1010⟩,⟨Z1831,(R (R (R Z7033 u6 6) u52 52) u116 116),Z1831,Z1831⟩,Z2889⟩,⟨⟨(R Z190 u72 72),Z4072,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1206,(R Z6066 u6 6),Z1206,Z1206⟩,⟨(R u110 (R u108 Z2155 108) 110),(R (R Z7198 u52 52) u116 116),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,(R u57 Z3111 57)⟩,⟨⟨Z570,Z4464,Z570,Z570⟩,⟨(R u27 Z1401 27),Z6737,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2395,(R Z7467 u104 104),Z2395,Z2395⟩,Z3298⟩,⟨⟨Z783,(R (R Z4737 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1590 91),(R Z6890 u6 6),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,Z7695,Z2632,Z2632⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1041 u116 116),(R (R Z5505 u22 22) u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z7072,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4228,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1249,Z6303,Z1249,Z1249⟩,⟨(R u108 Z2205 108),(R Z7249 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3181 u46 46)⟩,⟨⟨(R u108 Z611 108),Z4544,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u77 Z1483 77),Z6779,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2444,Z7526,Z2444,Z2444⟩,Z3319⟩,⟨⟨Z815,(R (R (R Z4803 u8 8) u22 22) u72 72),Z815,Z815⟩,⟨Z1636,(R Z6936 u6 6),Z1636,Z1636⟩,⟨(R u101 Z2734 101),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1144 u85 85),(R Z5728 u56 56),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1974 37),Z7113,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z469,Z4304,Z469,Z469⟩,⟨Z1344,(R (R Z6556 u52 52) u116 116),Z1344,Z1344⟩,⟨(R u108 Z2265 108),Z7292,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3219⟩,⟨⟨(R u77 Z703 77),(R Z4608 u56 56),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1527,Z6824,Z1527,Z1527⟩,⟨(R u121 Z2519 121),Z7559,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3388⟩,⟨⟨(R Z904 u22 22),(R (R Z4861 u8 8) u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1657,(R (R Z6974 u6 6) u104 104),Z1657,Z1657⟩,⟨Z2796,Z7790,Z2796,Z2796⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4000 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,(R Z5955 u6 6),Z1168,Z1168⟩,⟨(R u57 Z2074 57),Z7143,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z510,Z4388,Z510,Z510⟩,⟨(R u91 Z1383 91),(R Z6716 u6 6),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2370 110),(R Z7445 u104 104),(R u110 Z2370 110),(R u110 Z2370 110)⟩,Z3268⟩,⟨⟨Z733,(R Z4680 u56 56),Z733,Z733⟩,⟨Z1550,(R Z6858 u104 104),Z1550,Z1550⟩,⟨Z2574,(R (R Z7656 u52 52) u116 116),Z2574,Z2574⟩,Z3488⟩,⟨⟨Z934,(R Z5008 u56 56),Z934,Z934⟩,⟨Z1761,(R Z7004 u6 6),Z1761,Z1761⟩,⟨Z2836,(R (R Z7843 u52 52) u116 116),Z2836,Z2836⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3791,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1016,(R Z5294 u56 56),Z1016,Z1016⟩,⟨(R (R Z1867 u104 104) u116 116),Z7041,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4100,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z6086 u6 6) u52 52) u116 116),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u110 Z2161 110),Z7210,(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R u57 Z3124 57)⟩,⟨⟨(R Z588 u44 44),Z4480,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1421 91),(R (R Z6744 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,(R (R Z7483 u52 52) u116 116),Z2406,Z2406⟩,Z3304⟩,⟨⟨Z790,(R (R Z4757 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1597 91),(R Z6896 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2642 u116 116),Z7703,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5598,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z7079,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u121 Z2941 121)⟩,⟨⟨Z406,(R Z4256 u22 22),Z406,Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6315,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2252 108),(R (R Z7261 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3193⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),Z4560,(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,⟨Z1503,(R (R Z6789 u52 52) u116 116),Z1503,Z1503⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z7531 u104 104),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3337⟩,⟨⟨(R Z827 u72 72),(R (R Z4815 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1644,(R Z6943 u6 6),Z1644,Z1644⟩,⟨Z2753,Z7761,Z2753,Z2753⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R Z5749 u56 56),Z1148,Z1148⟩,⟨(R u101 Z1998 101),Z7118,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z475,(R Z4320 u22 22),Z475,Z475⟩,⟨Z1355,Z6584,Z1355,Z1355⟩,⟨(R u108 Z2269 108),Z7406,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3245⟩,⟨⟨(R u110 (R u77 Z707 77) 110),Z4624,(R u110 (R u77 Z707 77) 110),(R u110 (R u77 Z707 77) 110)⟩,⟨Z1531,Z6830,Z1531,Z1531⟩,⟨Z2541,Z7564,Z2541,Z2541⟩,Z3415⟩,⟨⟨Z914,(R (R (R Z4872 u8 8) u56 56) u72 72),Z914,Z914⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6980 u6 6),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2802,Z7794,Z2802,Z2802⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4016 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,(R (R Z6013 u52 52) u116 116),Z1182,Z1182⟩,⟨(R Z2112 u109 109),(R Z7149 u104 104),(R Z2112 u109 109),(R Z2112 u109 109)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z522 27),(R Z4408 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),(R Z6721 u6 6),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 (R Z2377 u109 109) 110),Z7451,(R u110 (R Z2377 u109 109) 110),(R u110 (R Z2377 u109 109) 110)⟩,Z3276⟩,⟨⟨(R u77 Z751 77),(R Z4696 u56 56),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u27 Z1559 27),(R Z6862 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2586,(R Z7662 u104 104),Z2586,Z2586⟩,Z3495⟩,⟨⟨(R u27 Z954 27),Z5062,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1786,(R Z7008 u6 6),Z1786,Z1786⟩,⟨Z2843,(R (R Z7849 u52 52) u116 116),Z2843,Z2843⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z5353,Z1027,Z1027⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7048,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2919 57)⟩,⟨⟨(R Z298 u69 69),Z4120,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1231,(R Z6140 u104 104),Z1231,Z1231⟩,⟨Z2188,Z7229,Z2188,Z2188⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z598 108),Z4508,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1425 91),Z6749,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,(R Z7504 u104 104),Z2427,Z2427⟩,Z3310⟩,⟨⟨(R Z799 u8 8),(R (R Z4785 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1616,(R Z6900 u6 6),Z1616,Z1616⟩,⟨(R u37 Z2703 37),(R (R Z7727 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1135,Z5607,Z1135,Z1135⟩,⟨(R u37 Z1960 37),Z7085,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2946⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4272,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6343,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2256 108),(R Z7270 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3199⟩,⟨⟨Z671,(R Z4576 u56 56),Z671,Z671⟩,⟨Z1510,Z6795,Z1510,Z1510⟩,⟨(R u108 Z2468 108),Z7537,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3352⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4828 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1649,(R Z6949 u6 6),Z1649,Z1649⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7765 u52 52) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3888,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1154,(R Z5819 u56 56),Z1154,Z1154⟩,⟨Z2016,Z7132,Z2016,Z2016⟩,(R u121 Z2978 121)⟩,⟨⟨Z483,(R Z4344 u22 22),Z483,Z483⟩,⟨(R u27 Z1365 27),(R Z6610 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2273 108),(R Z7426 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3258⟩,⟨⟨(R u110 Z713 110),Z4648,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1539,(R Z6840 u104 104),Z1539,Z1539⟩,⟨Z2558,(R (R Z7639 u52 52) u116 116),Z2558,Z2558⟩,Z3433⟩,⟨⟨Z922,(R (R (R Z4890 u8 8) u56 56) u72 72),Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6990 u6 6),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2806,(R Z7809 u104 104),Z2806,Z2806⟩,Z3690⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4032 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1194,(R Z6029 u6 6),Z1194,Z1194⟩,⟨(R (R Z2138 u44 44) u46 46),Z7164,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u91 Z548 91),Z4424,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),(R (R (R Z6727 u6 6) u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,(R (R Z7457 u52 52) u116 116),Z2382,Z2382⟩,(R Z3288 u56 56)⟩,⟨⟨Z755,(R Z4712 u56 56),Z755,Z755⟩,⟨(R u27 Z1566 27),Z6877,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2590 u116 116),(R (R Z7678 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3512⟩,⟨⟨(R u91 Z980 91),Z5116,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,(R (R Z7014 u6 6) u104 104),Z1813,Z1813⟩,Z2852,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u116 116),(R (R Z5477 u22 22) u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1894 101),Z7052,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4156,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1238,Z6194,Z1238,Z1238⟩,⟨(R u108 Z2197 108),Z7236,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3158⟩,⟨⟨(R u108 Z606 108),Z4528,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1429 91),Z6755,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2432 u109 109),Z7512,(R Z2432 u109 109),(R Z2432 u109 109)⟩,Z3314⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4795 u8 8) u56 56) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1626,(R (R (R Z6913 u6 6) u52 52) u116 116),Z1626,Z1626⟩,⟨(R u37 Z2714 37),Z7736,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R Z5689 u56 56),Z1139,Z1139⟩,⟨(R u37 Z1970 37),Z7093,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z459,Z4288,Z459,Z459⟩,⟨Z1324,(R (R Z6480 u52 52) u116 116),Z1324,Z1324⟩,⟨(R u108 Z2261 108),(R (R Z7287 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u77 Z699 77),Z4592,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1519,(R (R Z6802 u52 52) u116 116),Z1519,Z1519⟩,⟨(R u110 Z2477 110),(R Z7544 u104 104),(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3382⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4855 u8 8) u56 56) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1653,(R (R (R Z6955 u6 6) u52 52) u116 116),Z1653,Z1653⟩,⟨Z2788,(R Z7773 u104 104),Z2788,Z2788⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3984 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1162 21),(R Z5869 u56 56),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7136,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2982 121)⟩,⟨⟨Z506,(R Z4364 u22 22),Z506,Z506⟩,⟨(R u91 Z1379 91),(R Z6622 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),Z7432,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3263⟩,⟨⟨(R u110 Z717 110),Z4664,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1543,Z6847,Z1543,Z1543⟩,⟨(R Z2562 u52 52),(R (R Z7648 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3463⟩,⟨⟨Z930,(R (R Z4901 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1735 u38 38),(R Z6998 u6 6),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2829 u56 56),(R (R (R Z7813 u52 52) u104 104) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3696⟩⟩,⟨⟨⟨Z183,(R (R Z4048 u8 8) u72 72),Z183,Z183⟩,⟨(R Z1198 u85 85),(R Z6048 u6 6),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2147 108),(R (R Z7168 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u91 Z557 91),Z4444,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),Z6731,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,(R Z7463 u104 104),Z2388,Z2388⟩,Z3293⟩,⟨⟨(R u77 Z764 77),Z4728,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u91 Z1580 91),Z6881,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R (R Z7683 u52 52) u116 116),Z2594,Z2594⟩,Z3521⟩,⟨⟨Z995,(R Z5144 u56 56),Z995,Z995⟩,⟨Z1818,(R Z7029 u6 6),Z1818,Z1818⟩,Z2856,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1011 u52 52),(R Z5174 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z1846 108),(R Z7034 u6 6),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2894⟩,⟨⟨Z191,Z4084,Z191,Z191⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z6070 u6 6) u104 104),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z7200,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R u57 Z3112 57)⟩,⟨⟨Z576,Z4468,Z576,Z576⟩,⟨(R u27 Z1402 27),Z6738,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2398,(R (R Z7479 u52 52) u116 116),Z2398,Z2398⟩,Z3299⟩,⟨⟨Z784,(R (R Z4744 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1591 91),(R Z6891 u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2636,Z7700,Z2636,Z2636⟩,Z3546⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5538 u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1937 101),Z7073,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4232,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1252 u72 72),Z6309,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2222,(R (R Z7253 u52 52) u116 116),Z2222,Z2222⟩,(R u110 Z3187 110)⟩,⟨⟨Z612,Z4548,Z612,Z612⟩,⟨(R Z1495 u85 85),Z6781,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2445,(R (R Z7527 u52 52) u116 116),Z2445,Z2445⟩,Z3321⟩,⟨⟨Z819,(R (R (R Z4806 u8 8) u22 22) u72 72),Z819,Z819⟩,⟨Z1640,(R (R Z6938 u6 6) u104 104),Z1640,Z1640⟩,⟨(R u101 Z2738 101),(R Z7747 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u85 85),(R Z5734 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1995 101),(R (R Z7114 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z471,Z4308,Z471,Z471⟩,⟨Z1347,Z6560,Z1347,Z1347⟩,⟨(R u108 Z2266 108),Z7399,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3233⟩,⟨⟨(R u110 (R u77 Z704 77) 110),Z4612,(R u110 (R u77 Z704 77) 110),(R u110 (R u77 Z704 77) 110)⟩,⟨Z1528,(R (R Z6825 u52 52) u116 116),Z1528,Z1528⟩,⟨(R u121 Z2523 121),(R (R Z7561 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3390⟩,⟨⟨(R Z906 u22 22),(R (R Z4862 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1658,(R Z6977 u6 6),Z1658,Z1658⟩,⟨Z2797,(R (R Z7791 u52 52) u116 116),Z2797,Z2797⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4004 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1173,(R Z5956 u6 6),Z1173,Z1173⟩,⟨(R u57 Z2076 57),Z7144,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z511,Z4396,Z511,Z511⟩,⟨(R u91 Z1384 91),(R Z6717 u6 6),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2371 110),Z7448,(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3270⟩,⟨⟨Z742,Z4684,Z742,Z742⟩,⟨Z1551,(R (R (R Z6859 u52 52) u104 104) u116 116),Z1551,Z1551⟩,⟨Z2577,Z7657,Z2577,Z2577⟩,Z3489⟩,⟨⟨Z935,Z5010,Z935,Z935⟩,⟨Z1763,(R (R (R Z7005 u6 6) u52 52) u116 116),Z1763,Z1763⟩,⟨Z2837,(R (R Z7844 u52 52) u116 116),Z2837,Z2837⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1018,(R Z5309 u56 56),Z1018,Z1018⟩,⟨(R u37 Z1878 37),Z7042,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R Z2909 u104 104)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4108 u56 56),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z6087 u6 6) u52 52) u116 116),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u110 Z2162 110),(R (R Z7211 u52 52) u116 116),(R u110 Z2162 110),(R u110 Z2162 110)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z589 u44 44),Z4488,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1422 91),Z6745,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,(R (R Z7484 u52 52) u116 116),Z2407,Z2407⟩,Z3305⟩,⟨⟨Z793,(R (R (R Z4764 u8 8) u56 56) u72 72),Z793,Z793⟩,⟨(R u91 Z1598 91),(R (R (R Z6897 u6 6) u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2644 u116 116),Z7704,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3839,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1132,(R Z5604 u56 56),Z1132,Z1132⟩,⟨(R u101 Z1941 101),Z7080,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z408 1),Z4260,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6333 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2253 108),Z7262,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u110 Z3194 110)⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),Z4564,(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨Z1504,Z6790,Z1504,Z1504⟩,⟨(R u110 Z2464 110),Z7534,(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3339⟩,⟨⟨(R Z828 u72 72),(R (R Z4818 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1645,(R Z6944 u6 6),Z1645,Z1645⟩,⟨(R (R Z2774 u38 38) u56 56),Z7762,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1150 21),Z5752,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1999 101),Z7119,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z478,(R Z4328 u22 22),Z478,Z478⟩,⟨Z1356,(R (R Z6586 u52 52) u116 116),Z1356,Z1356⟩,⟨(R u108 Z2270 108),(R (R Z7407 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3246⟩,⟨⟨(R u110 Z710 110),Z4628,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1533,(R (R Z6835 u52 52) u116 116),Z1533,Z1533⟩,⟨Z2547,Z7565,Z2547,Z2547⟩,Z3417⟩,⟨⟨Z918,(R (R (R Z4879 u8 8) u56 56) u72 72),Z918,Z918⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6982 u6 6),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2803,Z7795,Z2803,Z2803⟩,Z3668⟩⟩,⟨⟨⟨Z141,(R (R Z4020 u8 8) u72 72),Z141,Z141⟩,⟨Z1183,(R (R Z6014 u52 52) u116 116),Z1183,Z1183⟩,⟨Z2117,(R Z7150 u104 104),Z2117,Z2117⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z531 27),Z4412,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),(R Z6722 u6 6),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 (R Z2378 u109 109) 110),Z7452,(R u110 (R Z2378 u109 109) 110),(R u110 (R Z2378 u109 109) 110)⟩,Z3277⟩,⟨⟨(R u77 Z752 77),Z4700,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u27 Z1560 27),(R (R Z6874 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2587,(R (R (R Z7663 u52 52) u104 104) u116 116),Z2587,Z2587⟩,Z3496⟩,⟨⟨(R u91 Z967 91),Z5078,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1787,(R (R Z7011 u6 6) u104 104),Z1787,Z1787⟩,⟨Z2845,(R (R Z7850 u52 52) u116 116),Z2845,Z2845⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,Z5363,Z1029,Z1029⟩,⟨(R u101 Z1889 101),(R (R Z7049 u52 52) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2920 57)⟩,⟨⟨Z300,(R Z4132 u22 22),Z300,Z300⟩,⟨Z1232,Z6149,Z1232,Z1232⟩,⟨(R Z2193 u44 44),(R Z7230 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z600 108),Z4512,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1426 91),Z6750,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2429 u109 109),Z7507,(R Z2429 u109 109),(R Z2429 u109 109)⟩,Z3311⟩,⟨⟨Z800,(R (R Z4789 u8 8) u72 72),Z800,Z800⟩,⟨Z1620,(R Z6905 u6 6),Z1620,Z1620⟩,⟨(R u37 Z2708 37),(R (R Z7728 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1136,(R Z5634 u56 56),Z1136,Z1136⟩,⟨(R u37 Z1961 37),Z7090,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z441 65),Z4276,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6362,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2258 108),(R Z7271 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u110 Z3200 110)⟩,⟨⟨Z683,Z4580,Z683,Z683⟩,⟨Z1512,Z6797,Z1512,Z1512⟩,⟨Z2471,Z7538,Z2471,Z2471⟩,Z3353⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1650,(R Z6950 u6 6),Z1650,Z1650⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7768,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3891,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,(R Z5847 u56 56),Z1158,Z1158⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7133 u52 52) u116 116),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨Z485,(R Z4348 u22 22),Z485,Z485⟩,⟨(R u27 Z1372 27),(R Z6612 u104 104),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2274 108),Z7429,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3259⟩,⟨⟨Z714,Z4652,Z714,Z714⟩,⟨Z1540,Z6843,Z1540,Z1540⟩,⟨Z2559,Z7643,Z2559,Z2559⟩,Z3437⟩,⟨⟨Z924,(R (R (R Z4898 u8 8) u56 56) u72 72),Z924,Z924⟩,⟨Z1712,(R Z6992 u6 6),Z1712,Z1712⟩,⟨Z2819,(R Z7810 u104 104),Z2819,Z2819⟩,Z3691⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1195 u85 85),(R Z6031 u6 6),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2140 u44 44) u46 46),Z7165,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z550 91),Z4428,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,(R Z6728 u6 6),Z1394,Z1394⟩,⟨Z2383,Z7458,Z2383,Z2383⟩,(R Z3289 u56 56)⟩,⟨⟨Z758,(R Z4716 u56 56),Z758,Z758⟩,⟨(R u27 Z1570 27),(R (R Z6878 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2591 u116 116),Z7679,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3514⟩,⟨⟨Z985,Z5117,Z985,Z985⟩,⟨Z1814,(R (R Z7015 u6 6) u104 104),Z1814,Z1814⟩,Z2853,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u116 116),(R (R Z5490 u22 22) u56 56),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1896 101),Z7068,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z326 u5 5),Z4160,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1240,Z6196,Z1240,Z1240⟩,⟨(R u108 Z2198 108),Z7237,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3160⟩,⟨⟨Z608,Z4532,Z608,Z608⟩,⟨(R u91 Z1430 91),(R Z6756 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2434 u109 109),(R (R Z7518 u52 52) u116 116),(R Z2434 u109 109),(R Z2434 u109 109)⟩,Z3315⟩,⟨⟨Z806,(R (R (R Z4799 u8 8) u22 22) u72 72),Z806,Z806⟩,⟨Z1627,(R Z6915 u6 6),Z1627,Z1627⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7737 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R Z5713 u56 56),Z1140,Z1140⟩,⟨(R u37 Z1971 37),Z7108,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z460,Z4292,Z460,Z460⟩,⟨Z1329,Z6489,Z1329,Z1329⟩,⟨(R u108 Z2262 108),(R (R Z7288 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u77 Z700 77),Z4596,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R Z1522 u22 22),Z6803,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u108 Z2480 108),(R Z7545 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3384⟩,⟨⟨Z883,(R (R Z4856 u8 8) u72 72),Z883,Z883⟩,⟨Z1654,(R Z6956 u6 6),Z1654,Z1654⟩,⟨Z2790,(R Z7775 u104 104),Z2790,Z2790⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3988 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1163 21),(R Z5870 u56 56),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7140,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,Z2998⟩,⟨⟨Z507,(R Z4368 u22 22),Z507,Z507⟩,⟨(R u91 Z1380 91),(R (R Z6676 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2366 110),Z7434,(R u110 Z2366 110),(R u110 Z2366 110)⟩,Z3264⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨Z1544,Z6851,Z1544,Z1544⟩,⟨(R Z2563 u52 52),Z7649,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3470⟩,⟨⟨Z931,(R (R Z4902 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1737 u38 38),(R Z6999 u6 6),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2830 u56 56),(R (R (R Z7814 u52 52) u104 104) u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3707⟩⟩,⟨⟨⟨Z187,Z4052,Z187,Z187⟩,⟨Z1199,(R Z6053 u6 6),Z1199,Z1199⟩,⟨(R u110 Z2148 110),(R (R Z7169 u52 52) u116 116),(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u91 Z558 91),Z4448,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),Z6733,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2389,Z2389⟩,Z3294⟩,⟨⟨(R u77 Z765 77),Z4732,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u91 Z1584 91),(R Z6886 u6 6),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2606,(R (R Z7684 u52 52) u116 116),Z2606,Z2606⟩,Z3524⟩,⟨⟨Z1001,Z5145,Z1001,Z1001⟩,⟨Z1819,(R Z7030 u6 6),Z1819,Z1819⟩,Z2857,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1013 u52 52),(R Z5189 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z1853 108),Z7038,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2900⟩,⟨⟨(R Z192 u72 72),Z4088,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z6084 u6 6),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2157 108),Z7206,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z582,Z4472,Z582,Z582⟩,⟨(R u27 Z1403 27),Z6739,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,Z7481,Z2401,Z2401⟩,Z3301⟩,⟨⟨Z787,(R (R Z4754 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1592 91),(R Z6892 u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,(R (R Z7701 u52 52) u116 116),Z2639,Z2639⟩,Z3547⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5568 u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1938 101),(R Z7074 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R Z4240 u56 56),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1253 u72 72),Z6311,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2250 108),Z7255,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3188⟩,⟨⟨(R u77 Z645 77),Z4552,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1500,Z6782,Z1500,Z1500⟩,⟨Z2455,Z7529,Z2455,Z2455⟩,Z3326⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1641,(R Z6941 u6 6),Z1641,Z1641⟩,⟨(R u101 Z2740 101),(R (R Z7759 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1146 u85 85),(R Z5747 u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1996 101),Z7115,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z472,Z4312,Z472,Z472⟩,⟨Z1350,Z6564,Z1350,Z1350⟩,⟨(R u108 Z2267 108),Z7401,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3234⟩,⟨⟨(R u77 Z705 77),Z4616,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1529,Z6827,Z1529,Z1529⟩,⟨(R u121 Z2525 121),(R (R Z7562 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3410⟩,⟨⟨(R Z908 u22 22),(R (R (R Z4864 u8 8) u56 56) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6978 u6 6) u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2800,(R (R Z7792 u52 52) u116 116),Z2800,Z2800⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4008 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,Z5996,Z1180,Z1180⟩,⟨(R u57 Z2083 57),(R Z7147 u104 104),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u27 Z515 27),Z4400,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1387 91),(R Z6719 u6 6),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2374 110),(R (R Z7449 u52 52) u116 116),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3271⟩,⟨⟨Z744,Z4688,Z744,Z744⟩,⟨(R u27 Z1554 27),(R Z6860 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2584,Z7658,Z2584,Z2584⟩,Z3491⟩,⟨⟨(R u27 Z941 27),(R Z5038 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R Z7006 u6 6),Z1765,Z1765⟩,⟨Z2839,Z7846,Z2839,Z2839⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1021,(R (R Z5323 u22 22) u56 56),Z1021,Z1021⟩,⟨(R u37 Z1880 37),Z7044,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4112,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1228,(R (R (R Z6088 u6 6) u52 52) u116 116),Z1228,Z1228⟩,⟨Z2170,Z7212,Z2170,Z2170⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z590 u44 44),Z4492,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1423 91),Z6746,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R (R Z7485 u52 52) u116 116),Z2414,Z2414⟩,Z3307⟩,⟨⟨Z796,(R (R (R Z4780 u8 8) u56 56) u72 72),Z796,Z796⟩,⟨Z1606,(R Z6898 u6 6),Z1606,Z1606⟩,⟨Z2646,(R (R (R Z7708 u52 52) u104 104) u116 116),Z2646,Z2646⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1133,Z5605,Z1133,Z1133⟩,⟨Z1958,Z7083,Z1958,Z1958⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z429 u13 13),Z4263,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6335 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2254 108),(R Z7267 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u110 Z3196 110)⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),Z4568,(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,⟨Z1506,Z6791,Z1506,Z1506⟩,⟨(R u110 Z2465 110),(R (R Z7535 u52 52) u116 116),(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3341⟩,⟨⟨(R Z829 u72 72),(R (R Z4819 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1646,(R Z6945 u6 6),Z1646,Z1646⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z7763 u52 52) u116 116),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1151 21),(R Z5775 u56 56),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z2000 101),Z7126,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z480,(R Z4332 u22 22),Z480,Z480⟩,⟨Z1357,(R (R Z6588 u52 52) u116 116),Z1357,Z1357⟩,⟨(R u108 Z2271 108),Z7409,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3251⟩,⟨⟨Z711,(R Z4636 u56 56),Z711,Z711⟩,⟨Z1535,Z6837,Z1535,Z1535⟩,⟨Z2548,Z7633,Z2548,Z2548⟩,Z3425⟩,⟨⟨Z920,(R (R (R Z4885 u8 8) u56 56) u72 72),Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6983 u6 6),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2804,Z7796,Z2804,Z2804⟩,Z3670⟩⟩,⟨⟨⟨Z161,(R (R Z4024 u8 8) u72 72),Z161,Z161⟩,⟨Z1184,(R (R Z6016 u52 52) u116 116),Z1184,Z1184⟩,⟨Z2126,(R Z7151 u104 104),Z2126,Z2126⟩,Z3052⟩,⟨⟨Z534,Z4416,Z534,Z534⟩,⟨(R u91 Z1391 91),(R (R Z6723 u6 6) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R Z2379 u109 109) 110),(R Z7453 u104 104),(R u110 (R Z2379 u109 109) 110),(R u110 (R Z2379 u109 109) 110)⟩,Z3280⟩,⟨⟨(R u77 Z753 77),Z4704,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u27 Z1564 27),Z6875,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2588 u116 116),(R Z7664 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3508⟩,⟨⟨(R u91 Z971 91),(R Z5091 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,(R (R (R (R Z7012 u6 6) u52 52) u104 104) u116 116),Z1788,Z1788⟩,⟨Z2847,(R (R Z7851 u52 52) u116 116),Z2847,Z2847⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5433 u22 22),Z1032,Z1032⟩,⟨(R u101 Z1890 101),Z7050,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4136,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1234,Z6151,Z1234,Z1234⟩,⟨(R Z2194 u44 44),Z7233,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3149 121)⟩,⟨⟨Z602,Z4516,Z602,Z602⟩,⟨(R u91 Z1427 91),Z6752,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2430 u109 109),(R (R Z7508 u52 52) u116 116),(R Z2430 u109 109),(R Z2430 u109 109)⟩,Z3312⟩,⟨⟨(R Z801 u8 8),(R (R Z4792 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1621,(R (R Z6909 u6 6) u104 104),Z1621,Z1621⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7729 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1137,(R Z5649 u56 56),Z1137,Z1137⟩,⟨(R u37 Z1962 37),(R (R Z7091 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4280,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6370 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2259 108),(R (R Z7283 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u110 Z3201 110)⟩,⟨⟨(R (R Z694 u13 13) u46 46),Z4584,(R (R Z694 u13 13) u46 46),(R (R Z694 u13 13) u46 46)⟩,⟨Z1513,(R Z6798 u104 104),Z1513,Z1513⟩,⟨(R u110 (R u108 Z2473 108) 110),(R Z7541 u104 104),(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩,Z3357⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1651,(R (R Z6951 u6 6) u104 104),Z1651,Z1651⟩,⟨Z2781,(R Z7771 u104 104),Z2781,Z2781⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3976 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1160 21),(R Z5848 u56 56),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7134,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨Z497,(R Z4352 u22 22),Z497,Z497⟩,⟨(R u27 Z1377 27),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2275 108),(R (R Z7430 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3260⟩,⟨⟨(R u110 Z715 110),Z4656,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1541,(R (R Z6844 u52 52) u116 116),Z1541,Z1541⟩,⟨Z2560,(R Z7644 u104 104),Z2560,Z2560⟩,Z3439⟩,⟨⟨Z927,(R (R (R Z4899 u8 8) u56 56) u72 72),Z927,Z927⟩,⟨Z1726,(R Z6996 u6 6),Z1726,Z1726⟩,⟨Z2824,(R Z7811 u104 104),Z2824,Z2824⟩,Z3692⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4040 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1196 u85 85),(R Z6041 u6 6),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7166,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u91 Z554 91),Z4432,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),(R Z6729 u6 6),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2385,Z7459,Z2385,Z2385⟩,Z3291⟩,⟨⟨Z759,(R Z4720 u56 56),Z759,Z759⟩,⟨(R u27 Z1571 27),(R (R Z6879 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2592,Z7680,Z2592,Z2592⟩,Z3517⟩,⟨⟨Z989,Z5120,Z989,Z989⟩,⟨Z1815,(R (R (R Z7027 u6 6) u52 52) u116 116),Z1815,Z1815⟩,Z2854,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1039 u116 116),(R (R Z5495 u22 22) u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1899 101),Z7070,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z346,Z4180,Z346,Z346⟩,⟨Z1242,(R (R Z6217 u52 52) u116 116),Z1242,Z1242⟩,⟨(R u108 Z2201 108),Z7238,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3167⟩,⟨⟨(R u108 Z609 108),Z4536,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1447,(R (R Z6760 u52 52) u116 116),Z1447,Z1447⟩,⟨Z2435,Z7522,Z2435,Z2435⟩,Z3316⟩,⟨⟨Z809,(R (R (R Z4800 u8 8) u22 22) u72 72),Z809,Z809⟩,⟨Z1629,(R Z6916 u6 6),Z1629,Z1629⟩,⟨(R u101 Z2729 101),Z7739,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z5715,Z1141,Z1141⟩,⟨(R u37 Z1972 37),Z7109,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z462,Z4296,Z462,Z462⟩,⟨Z1330,Z6536,Z1330,Z1330⟩,⟨(R u108 Z2263 108),Z7290,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3206⟩,⟨⟨(R u110 (R u77 Z701 77) 110),Z4600,(R u110 (R u77 Z701 77) 110),(R u110 (R u77 Z701 77) 110)⟩,⟨(R Z1524 u22 22),Z6804,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u57 Z2490 57),(R (R Z7557 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3385⟩,⟨⟨Z887,(R (R Z4857 u8 8) u72 72),Z887,Z887⟩,⟨Z1655,(R Z6972 u6 6),Z1655,Z1655⟩,⟨Z2792,(R (R Z7787 u52 52) u116 116),Z2792,Z2792⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1164 21),(R Z5871 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2067 57),(R (R Z7141 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z508,Z4372,Z508,Z508⟩,⟨(R u91 Z1381 91),(R Z6713 u6 6),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2367 110),(R (R Z7440 u52 52) u116 116),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3265⟩,⟨⟨Z729,Z4672,Z729,Z729⟩,⟨Z1545,(R (R Z6852 u52 52) u116 116),Z1545,Z1545⟩,⟨(R Z2565 u52 52),Z7650,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3472⟩,⟨⟨Z932,(R (R Z4903 u8 8) u72 72),Z932,Z932⟩,⟨Z1759,(R Z7000 u6 6),Z1759,Z1759⟩,⟨(R Z2831 u56 56),(R Z7815 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3708⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4060,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1200 u85 85),(R Z6055 u6 6),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u110 Z2150 110),Z7172,(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3105⟩,⟨⟨Z565,(R Z4456 u56 56),Z565,Z565⟩,⟨(R u27 Z1399 27),Z6734,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,(R Z7465 u104 104),Z2392,Z2392⟩,Z3295⟩,⟨⟨Z775,(R (R Z4733 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1585 91),(R Z6887 u6 6),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2616 u52 52),Z7688,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3525⟩,⟨⟨Z1003,Z5146,Z1003,Z1003⟩,⟨Z1822,(R (R (R Z7031 u6 6) u52 52) u116 116),Z1822,Z1822⟩,Z2858,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1014 u52 52),(R Z5264 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1859 108),Z7039,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R Z193 u72 72),Z4096,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z6085 u6 6) u52 52) u116 116),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u110 Z2160 110),(R Z7207 u104 104),(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z587 u44 44),Z4476,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1404 27),Z6743,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2403,Z7482,Z2403,Z2403⟩,Z3303⟩,⟨⟨Z789,(R (R Z4755 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1596 91),(R (R Z6893 u6 6) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2641 u116 116),Z7702,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5583 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z7078 u52 52) u116 116),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z352 u69 69),Z4252,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6312,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2251 108),Z7256,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u77 Z647 77),Z4556,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1501,(R Z6785 u104 104),Z1501,Z1501⟩,⟨(R (R Z2458 u44 44) u46 46),Z7530,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3327⟩,⟨⟨Z826,(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72),Z826,Z826⟩,⟨Z1642,(R (R (R Z6942 u6 6) u52 52) u116 116),Z1642,Z1642⟩,⟨(R Z2748 u85 85),Z7760,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3602⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1147,(R Z5748 u56 56),Z1147,Z1147⟩,⟨(R u101 Z1997 101),Z7116,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z473,(R Z4316 u22 22),Z473,Z473⟩,⟨Z1354,(R Z6572 u104 104),Z1354,Z1354⟩,⟨(R u108 Z2268 108),(R Z7403 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3240⟩,⟨⟨(R u110 (R u77 Z706 77) 110),Z4620,(R u110 (R u77 Z706 77) 110),(R u110 (R u77 Z706 77) 110)⟩,⟨Z1530,Z6829,Z1530,Z1530⟩,⟨(R u121 Z2529 121),(R (R Z7563 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3413⟩,⟨⟨Z910,(R (R Z4867 u8 8) u72 72),Z910,Z910⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6979 u6 6),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2801,(R (R Z7793 u52 52) u116 116),Z2801,Z2801⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4012 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R Z6000 u104 104),Z1181,Z1181⟩,⟨(R u121 Z2093 121),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z518 27),Z4404,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),(R Z6720 u6 6),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 (R Z2376 u109 109) 110),Z7450,(R u110 (R Z2376 u109 109) 110),(R u110 (R Z2376 u109 109) 110)⟩,Z3274⟩,⟨⟨(R Z747 u13 13),Z4692,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u27 Z1558 27),(R Z6861 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2585,Z7659,Z2585,Z2585⟩,Z3493⟩,⟨⟨(R u27 Z945 27),(R Z5053 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,(R Z7007 u6 6),Z1773,Z1773⟩,⟨Z2841,Z7848,Z2841,Z2841⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1026,Z5342,Z1026,Z1026⟩,⟨(R u37 Z1885 37),(R Z7045 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4116,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1229,(R Z6138 u104 104),Z1229,Z1229⟩,⟨Z2181,Z7228,Z2181,Z2181⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z591 u44 44),(R Z4500 u56 56),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1424 91),Z6747,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,Z7503,Z2418,Z2418⟩,Z3308⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1614,(R Z6899 u6 6),Z1614,Z1614⟩,⟨Z2700,(R (R Z7723 u52 52) u116 116),Z2700,Z2700⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1134,Z5606,Z1134,Z1134⟩,⟨(R u37 Z1959 37),Z7084,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z434 65),Z4264,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6341,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2255 108),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u110 Z3198 110)⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),Z4572,(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,⟨Z1507,Z6794,Z1507,Z1507⟩,⟨(R u108 Z2467 108),Z7536,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3351⟩,⟨⟨Z830,(R (R (R Z4822 u8 8) u56 56) u72 72),Z830,Z830⟩,⟨Z1648,(R Z6948 u6 6),Z1648,Z1648⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z7764 u52 52) u116 116),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1152 21),(R Z5798 u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2009 u104 104),Z7128,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2977 121)⟩,⟨⟨Z481,(R Z4336 u22 22),Z481,Z481⟩,⟨Z1358,Z6598,Z1358,Z1358⟩,⟨(R u108 Z2272 108),Z7424,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3257⟩,⟨⟨(R u110 Z712 110),Z4644,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1538,Z6839,Z1538,Z1538⟩,⟨Z2551,Z7634,Z2551,Z2551⟩,Z3432⟩,⟨⟨Z921,(R (R Z4886 u8 8) u72 72),Z921,Z921⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6988 u6 6) u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2805,(R (R (R Z7808 u52 52) u104 104) u116 116),Z2805,Z2805⟩,Z3689⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4028 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1193,Z6024,Z1193,Z1193⟩,⟨Z2137,(R (R Z7163 u52 52) u116 116),Z2137,Z2137⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u91 Z544 91),Z4420,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),(R Z6726 u6 6),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R Z2380 u109 109) 110),Z7456,(R u110 (R Z2380 u109 109) 110),(R u110 (R Z2380 u109 109) 110)⟩,Z3283⟩,⟨⟨(R u77 Z754 77),Z4708,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u27 Z1565 27),Z6876,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2589 u116 116),(R Z7665 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3509⟩,⟨⟨(R u91 Z977 91),Z5104,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1812,(R (R Z7013 u6 6) u104 104),Z1812,Z1812⟩,⟨Z2850,Z7852,Z2850,Z2850⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,(R (R Z5460 u22 22) u56 56),Z1036,Z1036⟩,⟨(R u101 Z1892 101),Z7051,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4148,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1236,Z6185,Z1236,Z1236⟩,⟨(R Z2195 u44 44),(R (R Z7234 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R Z3155 u109 109)⟩,⟨⟨(R u108 Z604 108),Z4520,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1428 91),Z6754,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2431 u109 109),Z7510,(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3313⟩,⟨⟨(R Z802 u8 8),(R (R Z4793 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1622,(R Z6912 u6 6),Z1622,Z1622⟩,⟨(R u37 Z2712 37),(R Z7733 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R Z5659 u56 56),Z1138,Z1138⟩,⟨(R u37 Z1969 37),Z7092,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4284,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1307,Z6456,Z1307,Z1307⟩,⟨(R u108 Z2260 108),Z7284,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3202⟩,⟨⟨(R u77 Z698 77),Z4588,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1516,Z6801,Z1516,Z1516⟩,⟨(R u110 (R u108 Z2474 108) 110),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3359⟩,⟨⟨(R u65 Z866 65),(R (R Z4852 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1652,(R Z6954 u6 6),Z1652,Z1652⟩,⟨Z2784,(R (R (R Z7772 u52 52) u104 104) u116 116),Z2784,Z2784⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3980 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1161 21),(R Z5849 u56 56),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7135,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2981 121)⟩,⟨⟨Z501,(R Z4360 u22 22),Z501,Z501⟩,⟨(R u91 Z1378 91),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2287 37),Z7431,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3262⟩,⟨⟨(R u110 Z716 110),(R Z4660 u56 56),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1542,Z6846,Z1542,Z1542⟩,⟨Z2561,Z7647,Z2561,Z2561⟩,Z3456⟩,⟨⟨Z929,(R (R (R Z4900 u8 8) u56 56) u72 72),Z929,Z929⟩,⟨(R Z1734 u38 38),(R (R (R Z6997 u6 6) u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2827 u56 56),(R (R (R Z7812 u52 52) u104 104) u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3694⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4044 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1197 u85 85),(R Z6043 u6 6),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2145 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u91 Z555 91),Z4436,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),(R Z6730 u6 6),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2386,Z7460,Z2386,Z2386⟩,Z3292⟩,⟨⟨(R u77 Z761 77),Z4724,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u27 Z1572 27),(R (R Z6880 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2593 u116 116),(R (R Z7682 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3519⟩,⟨⟨Z992,Z5138,Z992,Z992⟩,⟨Z1817,(R Z7028 u6 6),Z1817,Z1817⟩,Z2855,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1040 u116 116),(R (R Z5503 u22 22) u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u109 109),Z7071,(R (R u101 (R Z1904 u69 69) 101) u109 109),(R (R u101 (R Z1904 u69 69) 101) u109 109)⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4220,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1245,(R (R Z6219 u52 52) u116 116),Z1245,Z1245⟩,⟨(R u108 Z2203 108),Z7248,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3173⟩,⟨⟨(R u108 Z610 108),(R Z4540 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1470 u13 13),Z6762,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2443,(R Z7523 u104 104),Z2443,Z2443⟩,Z3317⟩,⟨⟨Z813,(R (R (R Z4802 u8 8) u22 22) u72 72),Z813,Z813⟩,⟨Z1635,(R Z6934 u6 6),Z1635,Z1635⟩,⟨(R u101 Z2732 101),Z7740,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1143 u85 85),(R Z5721 u56 56),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1973 37),(R Z7110 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z463,(R Z4300 u56 56),Z463,Z463⟩,⟨Z1331,(R (R Z6554 u52 52) u116 116),Z1331,Z1331⟩,⟨(R u108 Z2264 108),Z7291,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3211⟩,⟨⟨(R u77 Z702 77),Z4604,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R Z1526 u22 22),(R Z6821 u104 104),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u121 Z2516 121),Z7558,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩,⟨⟨Z898,(R (R Z4858 u8 8) u72 72),Z898,Z898⟩,⟨Z1656,(R Z6973 u6 6),Z1656,Z1656⟩,⟨Z2794,Z7788,Z2794,Z2794⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3996 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z5953 u6 6),Z1167,Z1167⟩,⟨(R u57 Z2070 57),Z7142,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z509,Z4380,Z509,Z509⟩,⟨(R u91 Z1382 91),(R Z6714 u6 6),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2368 110),Z7442,(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3267⟩,⟨⟨Z732,Z4676,Z732,Z732⟩,⟨Z1546,Z6853,Z1546,Z1546⟩,⟨Z2573,Z7655,Z2573,Z2573⟩,Z3475⟩,⟨⟨Z933,(R (R Z4962 u22 22) u56 56),Z933,Z933⟩,⟨Z1760,(R (R Z7001 u6 6) u104 104),Z1760,Z1760⟩,⟨Z2833,(R Z7817 u104 104),Z2833,Z2833⟩,Z3713⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4068,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1201,(R Z6064 u6 6),Z1201,Z1201⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7192,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u57 Z3106 57)⟩,⟨⟨Z566,Z4460,Z566,Z566⟩,⟨(R u27 Z1400 27),Z6736,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2394,(R Z7466 u104 104),Z2394,Z2394⟩,Z3297⟩,⟨⟨Z777,(R (R (R Z4736 u8 8) u22 22) u72 72),Z777,Z777⟩,⟨(R u91 Z1586 91),(R Z6889 u6 6),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u52 52),(R (R Z7693 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3539⟩,⟨⟨Z1006,Z5147,Z1006,Z1006⟩,⟨Z1825,(R (R (R Z7032 u6 6) u52 52) u116 116),Z1825,Z1825⟩,Z2887,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25575 ok25575)
