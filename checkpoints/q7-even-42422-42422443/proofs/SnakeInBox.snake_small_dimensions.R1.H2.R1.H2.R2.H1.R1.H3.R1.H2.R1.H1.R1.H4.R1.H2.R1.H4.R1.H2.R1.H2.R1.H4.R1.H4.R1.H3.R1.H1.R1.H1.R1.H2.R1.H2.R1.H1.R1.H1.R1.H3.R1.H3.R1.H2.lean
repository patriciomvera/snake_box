import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s21115 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 1116999920575774750) (lf 1138823) (lf 1138823)) (node (lf 129754184655012) (lf 1080950782456741916) (lf 129754184655012) (lf 129754184655012)) (node (lf 16711950551) (lf 129751499767816) (lf 16711950551) (lf 16711950551)) (lf 14020088513050675347548)) (node (node (lf 12147990681) (lf 131953073414190) (lf 12147990681) (lf 12147990681)) (node (lf 1515701) (lf 9298113868637915480104) (lf 1515701) (lf 1515701)) (node (lf 140202699579599) (lf 129749620490252) (lf 140202699579599) (lf 140202699579599)) (lf 3326241)) (node (node (lf 14832378013) (lf 125357748936804) (lf 14832378013) (lf 14832378013)) (node (lf 864793395117523100) (lf 1135039061720793172) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16712081637) (lf 8781641058972081029152) (lf 16712081637) (lf 16712081637)) (lf 3391845)) (node (node (lf 8265006124671624741008) (lf 1008892088102420508) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1695883) (lf 882803943993278496) (lf 1695883) (lf 1695883)) (node (lf 958547) (lf 122054381387846) (lf 958547) (lf 958547)) (lf 125357412974692))) (node (node (node (lf 565285) (lf 954870334661230632) (lf 565285) (lf 565285)) (node (lf 131404458745999) (lf 9297933718055750565916) (lf 131404458745999) (lf 131404458745999)) (node (lf 1117015867253227672) (lf 738675003700232204) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1148555360443678910)) (node (node (lf 14429642899) (lf 1035935128759353396) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 8265096202707324796972) (lf 1564839) (lf 1564839)) (node (lf 53332555735073) (lf 738668412804562958) (lf 53332555735073) (lf 53332555735073)) (lf 3473717)) (node (node (lf 122606352326811) (lf 1135023663659057236) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 16577003528) (lf 12953575583) (lf 12953575583)) (node (lf 7315742819) (lf 8191237164420267802660) (lf 7315742819) (lf 7315742819)) (lf 3309935)) (node (node (lf 1026915284316102818) (lf 109962706681900) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5302181903) (lf 14765416540) (lf 5302181903) (lf 5302181903)) (lf 8121131109) (lf 783709907374686232))) (node (node (node (lf 900812294652502150) (lf 878300894926897196) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030849709) (lf 9298113862040845713436) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846151899) (lf 792723697592205324) (lf 16846151899) (lf 16846151899)) (lf 3449251)) (node (node (lf 10805780617) (lf 131953878720570) (lf 10805780617) (lf 10805780617)) (node (lf 8120639513) (lf 1117024660526923820) (lf 8120639513) (lf 8120639513)) (node (lf 59930162520101) (lf 10335420442) (lf 59930162520101) (lf 59930162520101)) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 1117015865977405536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526433) (lf 107756703342604) (lf 12953526433) (lf 12953526433)) (node (lf 132507057823917) (lf 120958090969136) (lf 132507057823917) (lf 132507057823917)) (lf 3416479)) (node (node (lf 15503515783) (lf 131954281414720) (lf 15503515783) (lf 15503515783)) (node (lf 1744981) (lf 1112511168515915868) (lf 1744981) (lf 1744981)) (lf 16443416757) (lf 1135014318682636312))) (node (node (node (lf 7600842271574514024582) (lf 1144021519279570988) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8855301943827497287824) (lf 8264916051025648255006) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8265136760400524181660) (lf 15972810764) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326223)) (node (node (lf 8043618172539944263818) (lf 1035933476740448320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980123835) (lf 1144046259633373248) (lf 16980123835) (lf 16980123835)) (node (lf 9003074083391570215076) (lf 8707601881097975398432) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359063)) (node (node (lf 106113677910161) (lf 136355549569144) (lf 106113677910161) (lf 106113677910161)) (node (lf 1468229559387799623) (lf 98415820718094) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 140203907735759) (lf 15838576720) (lf 140203907735759) (lf 140203907735759)) (lf 107213659177000)) (node (node (lf 101716168319113) (lf 1144037460319125600) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832804037) (lf 74775380721672) (lf 14832804037) (lf 14832804037)) (lf 2056315) (lf 1135014318951071772)))) (node (node (node (node (lf 1204363) (lf 1144021518340046878) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 7822176177757792567324) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711868569) (lf 999873890375827464) (lf 16711868569) (lf 16711868569)) (lf 139104664527069)) (node (node (lf 98966516727954) (lf 1135002772938129454) (lf 98966516727954) (lf 98966516727954)) (node (lf 516153) (lf 7822257251347178405932) (lf 516153) (lf 516153)) (node (lf 9371954918371161194654) (lf 120954869743628) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3424553)) (node (node (lf 18144022454295) (lf 136352864755832) (lf 18144022454295) (lf 18144022454295)) (node (lf 1135009372759752860) (lf 1135039062526099552) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 16711983273) (lf 107763145932836) (lf 16711983273) (lf 16711983273)) (lf 3424615)) (node (node (lf 15235080355) (lf 1134992877669023772) (lf 15235080355) (lf 15235080355)) (node (lf 1794187) (lf 882803944261713956) (lf 1794187) (lf 1794187)) (node (lf 2023669) (lf 120954869743696) (lf 2023669) (lf 2023669)) (lf 16107724944))) (node (node (node (lf 10134610055) (lf 1026927928699289640) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410574) (lf 9150422815860589019164) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794139) (lf 990876586591076364) (lf 1794139) (lf 1794139)) (lf 70927023841377)) (node (node (lf 7895918115861830975622) (lf 1135006071473012788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023591) (lf 9371900847131911159852) (lf 2023591) (lf 2023591)) (node (lf 15101321437) (lf 990869989521670158) (lf 15101321437) (lf 15101321437)) (lf 3408183)) (node (node (lf 122606352326799) (lf 131955757768790) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819226783) (lf 990890333439754248) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 990882084149657636) (lf 16846266603) (lf 16846266603)) (lf 3539315)) (node (node (lf 1368103) (lf 1026915282704957484) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 16577839214) (lf 16040845519) (lf 16040845519)) (lf 8389566549) (lf 864774700667502616))) (node (node (node (lf 3020136461) (lf 109964250415148) (lf 3020136461) (lf 3020136461)) (node (lf 132504104607919) (lf 8412724189696705167388) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810525) (lf 990882084149297164) (lf 1810525) (lf 1810525)) (lf 3383707)) (node (node (lf 1253513) (lf 1135014320964337722) (lf 1253513) (lf 1253513)) (node (lf 12953526441) (lf 9372062976718496792620) (lf 12953526441) (lf 12953526441)) (node (lf 13134604257418382426148) (lf 8117450182627737239578) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195205)) (node (node (lf 35736342749213) (lf 1144037463741677664) (lf 35736342749213) (lf 35736342749213)) (node (lf 1614019) (lf 12013142028) (lf 1614019) (lf 1614019)) (node (lf 9298240007368016167116) (lf 13153910852) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539325)) (node (node (lf 26940786647049) (lf 136352864796792) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916741) (lf 135804451029084) (lf 14295916741) (lf 14295916741)) (lf 974935) (lf 878300893853155356))) (node (node (node (lf 97317584773257) (lf 878304193596047406) (lf 97317584773257) (lf 97317584773257)) (node (lf 483379) (lf 9371720695450234617886) (lf 483379) (lf 483379)) (node (lf 9298167940976408625308) (lf 990888681219162124) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3473689)) (node (node (lf 18143888236557) (lf 1116998270033264704) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550774941) (lf 1144030867007455316) (lf 12550774941) (lf 12550774941)) (node (lf 16040911075) (lf 129753110380576) (lf 16040911075) (lf 16040911075)) (lf 3490135)) (node (node (lf 106113677893785) (lf 139654084452478) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646729) (lf 12013748250) (lf 1646729) (lf 1646729)) (node (lf 9372026984762366017710) (lf 882802288686039088) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 107214061830190)) (node (node (lf 11879653513) (lf 136355549151352) (lf 11879653513) (lf 11879653513)) (node (lf 47834326425623) (lf 90169080578056) (lf 47834326425623) (lf 47834326425623)) (lf 8523833403) (lf 878296495940796446)))) (node (node (node (node (lf 1597587) (lf 878297596123529256) (lf 1597587) (lf 1597587)) (node (lf 11142328850567662002214) (lf 9297915703657241051164) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711852233) (lf 738668406630367244) (lf 16711852233) (lf 16711852233)) (lf 1139548161054703836)) (node (node (lf 116560313417880) (lf 864790093830291508) (lf 116560313417880) (lf 116560313417880)) (node (lf 1515699) (lf 9297996777246626889772) (lf 1515699) (lf 1515699)) (node (lf 1843297) (lf 6051225688587089690638) (lf 1843297) (lf 1843297)) (lf 3408175)) (node (node (lf 52229017165839) (lf 139651399639166) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592287) (lf 1144050660901109880) (lf 4362592287) (lf 4362592287)) (node (lf 16711753897) (lf 122056797306916) (lf 16711753897) (lf 16711753897)) (lf 3178861)) (node (node (lf 55528357437477) (lf 131951999713310) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906480325) (lf 999897534573559844) (lf 15906480325) (lf 15906480325)) (lf 2023651) (lf 138551552508028))) (node (node (node (lf 145138219417609) (lf 131954482937896) (lf 145138219417609) (lf 145138219417609)) (node (lf 35737416622125) (lf 954873082634993692) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241869851) (lf 84670985486348) (lf 6241869851) (lf 6241869851)) (lf 70927023611969)) (node (node (lf 1261038683667218440) (lf 864793392365174842) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639465) (lf 9371909854331165917228) (lf 3825639465) (lf 3825639465)) (node (lf 123709958095008) (lf 90170288537626) (lf 123709958095008) (lf 123709958095008)) (lf 3522871)) (node (node (lf 105014032031887) (lf 1135024766928781398) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862583857) (lf 135800021008396) (lf 70922862583857) (lf 70922862583857)) (node (lf 68726792429613) (lf 8707854084876131860516) (lf 68726792429613) (lf 68726792429613)) (lf 3424633)) (node (node (lf 11342766243) (lf 1116988374764159022) (lf 11342766243) (lf 11342766243)) (node (lf 184724396580942) (lf 990899682174271556) (lf 184724396580942) (lf 184724396580942)) (lf 7852433461) (lf 954846693215076376))) (node (node (node (lf 148439304617999) (lf 1026927928967725100) (lf 148439304617999) (lf 148439304617999)) (node (lf 132503030833297) (lf 1117024659453181980) (lf 132503030833297) (lf 132503030833297)) (node (lf 68725987057693) (lf 90168543707148) (lf 68725987057693) (lf 68725987057693)) (lf 3260685)) (node (node (lf 12416458905) (lf 954868683447631936) (lf 12416458905) (lf 12416458905)) (node (lf 1414197357364863026) (lf 8265096203806836424750) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15369789605) (lf 1062934181703188506) (lf 15369789605) (lf 15369789605)) (lf 3195211)) (node (node (lf 53330676293661) (lf 1135032463510175844) (lf 53330676293661) (lf 53330676293661)) (node (lf 178127595274309) (lf 122057803939852) (lf 178127595274309) (lf 178127595274309)) (node (lf 9298226494919463764140) (lf 130855037943876) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473791)) (node (node (lf 10920724719606218145800) (lf 1026937272937513044) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14295916741) (lf 738665108095467528) (lf 14295916741) (lf 14295916741)) (lf 2023639) (lf 954848892238331932))) (node (node (node (lf 96767761850510) (lf 109964250431534) (lf 96767761850510) (lf 96767761850510)) (node (lf 1466515) (lf 8264916056523206393896) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 999906875724562444) (lf 69825498701855) (lf 69825498701855)) (lf 3195163)) (node (node (lf 1279072873855819802) (lf 1144019867797536832) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 16980123829) (lf 1135032463845720164) (lf 16980123829) (lf 16980123829)) (node (lf 16175128805) (lf 882793493264105504) (lf 16175128805) (lf 16175128805)) (lf 3195229)) (node (node (lf 123708011454621) (lf 1144052853146370172) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695949) (lf 1112511164086730778) (lf 1695949) (lf 1695949)) (node (lf 9372022478413690945710) (lf 990899676335620164) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 105562781081664)) (node (node (lf 26941055082509) (lf 1144050654458658936) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038103) (lf 8781388844198808289288) (lf 14967038103) (lf 14967038103)) (lf 17114816747) (lf 837756401438113822)))) (node (node (node (node (lf 303113) (lf 864783496760524840) (lf 303113) (lf 303113)) (node (lf 105015240155279) (lf 8264916049926136627228) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101141145) (lf 78070023307276) (lf 15101141145) (lf 15101141145)) (lf 115457101795695841518534718)) (node (node (lf 10268893331) (lf 1008913530995081268) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 1026930677746794540) (lf 2023609) (lf 2023609)) (node (lf 70925010329681) (lf 738668408912248846) (lf 70925010329681) (lf 70925010329681)) (lf 3309873)) (node (node (lf 86441664369572614550765582) (lf 131955623551060) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 806229004821676040) (lf 8523341883) (lf 8523341883)) (node (lf 1117019166727536808) (lf 7231916400593078714404) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3342701)) (node (node (lf 99517413531813) (lf 774711504548495400) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449747535) (lf 16577495108) (lf 7449747535) (lf 7449747535)) (lf 1859795) (lf 756688309610414104))) (node (node (node (lf 110512261177481) (lf 1135014319756378152) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369129474381430828) (lf 1135017067730141212) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832853203) (lf 1062937480237678604) (lf 14832853203) (lf 14832853203)) (lf 70926620958785)) (node (node (lf 10268893321) (lf 963872584167505978) (lf 10268893321) (lf 10268893321)) (node (lf 4362543129) (lf 9298167914032467279916) (lf 4362543129) (lf 4362543129)) (node (lf 15772459235) (lf 8707601877799440515098) (lf 15772459235) (lf 15772459235)) (lf 3473723)) (node (node (lf 7010483411371519295630) (lf 1035951068926492768) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11806492703664705568800) (lf 90167939727372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132507057873125) (lf 1062939680603734052) (lf 132507057873125) (lf 132507057873125)) (lf 3187075)) (node (node (lf 11745419427) (lf 131953878761530) (lf 11745419427) (lf 11745419427)) (node (lf 5839167571) (lf 12013535302) (lf 5839167571) (lf 5839167571)) (lf 16980549861) (lf 131951597019160))) (node (node (node (lf 6420178585566483398790) (lf 1116999921515298860) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132504104607889) (lf 9372080982320913285148) (lf 132504104607889) (lf 132504104607889)) (node (lf 12839492374438441861148) (lf 655372) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3211535)) (node (node (lf 1270064574955225115) (lf 1008911878976176192) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1126004372998078618) (lf 1144024268998164538) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 6493992592248802672672) (lf 16443547845) (lf 16443547845)) (lf 3293521)) (node (node (lf 123705863954589) (lf 1135033559263707238) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026937276696404162) (lf 8590352396) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 69826438291503) (lf 15838576710) (lf 69826438291503) (lf 69826438291503)) (lf 107212853870620)) (node (node (lf 11879653543) (lf 1144031962760986710) (lf 11879653543) (lf 11879653543)) (node (lf 16443416773) (lf 990866690986311688) (lf 16443416773) (lf 16443416773)) (lf 1693419988264583224) (lf 1008913529384468508))) (node (node (node (lf 1728659) (lf 1008913530592428078) (lf 1728659) (lf 1728659)) (node (lf 11363716797751741530148) (lf 900822191330246696) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140202833862871) (lf 120952453644300) (lf 140202833862871) (lf 140202833862871)) (lf 3440927)) (node (node (lf 1286299) (lf 117661167542358) (lf 1286299) (lf 1286299)) (node (lf 12148121757) (lf 1144052857240010876) (lf 12148121757) (lf 12148121757)) (node (lf 16175128777) (lf 999887084515360800) (lf 16175128777) (lf 16175128777)) (lf 3342687)) (node (node (lf 123708011454609) (lf 774704907478728732) (lf 123708011454609) (lf 123708011454609)) (node (lf 1679499) (lf 10737836064) (lf 1679499) (lf 1679499)) (node (lf 16175177905) (lf 120952453726278) (lf 16175177905) (lf 16175177905)) (lf 116561319952468)) (node (node (lf 11879686309) (lf 9150395792063801491480) (lf 11879686309) (lf 11879686309)) (node (lf 14430150857) (lf 9127378952) (lf 14430150857) (lf 14430150857)) (lf 2072701) (lf 1008893187278503966))))) (node (node (node (node (node (lf 1204359) (lf 1134993976845107230) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 15101255833) (lf 9127854088) (lf 15101255833) (lf 15101255833)) (lf 139105067180253)) (node (node (lf 14295474329) (lf 131954482987054) (lf 14295474329) (lf 14295474329)) (node (lf 1482917) (lf 9298167911833444024360) (lf 1482917) (lf 1482917)) (node (lf 140202699579551) (lf 999920069864292364) (lf 140202699579551) (lf 140202699579551)) (lf 3195173)) (node (node (lf 14832378013) (lf 126457260564582) (lf 14832378013) (lf 14832378013)) (node (lf 1135012671697354924) (lf 9298276022413756923988) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 16175112393) (lf 990879887542419488) (lf 16175112393) (lf 16175112393)) (lf 3457381)) (node (node (lf 8265006124671490523280) (lf 1026906486611935260) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1794243) (lf 1112496870838009888) (lf 1794243) (lf 1794243)) (node (lf 811091) (lf 130850474541126) (lf 811091) (lf 811091)) (lf 126453502009446))) (node (node (node (lf 9597689991) (lf 963877533915988008) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969049742) (lf 9371720694350722990108) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1117010369560772760) (lf 10334978060) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1148555360443547838)) (node (node (lf 10671546503) (lf 131953476067380) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 8412670155297269645356) (lf 1564823) (lf 1564823)) (node (lf 70925010313249) (lf 107761669537806) (lf 70925010313249) (lf 70925010313249)) (lf 3506485)) (node (node (lf 88521357582479) (lf 1135023667417153620) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 882803942382665736) (lf 17114341567) (lf 17114341567)) (node (lf 8255283307) (lf 8707745998485074772004) (lf 8255283307) (lf 8255283307)) (lf 3482023)) (node (node (lf 1026919682362613922) (lf 954857688666898476) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7449862223) (lf 14899634270) (lf 7449862223) (lf 7449862223)) (lf 8121131093) (lf 878297595049787416))) (node (node (node (lf 900812294652559497) (lf 864785695783780396) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 106114751783081) (lf 8265105201110486532124) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 882795691481792524) (lf 14967070875) (lf 14967070875)) (lf 3482023)) (node (node (lf 12416458905) (lf 131954483085370) (lf 12416458905) (lf 12416458905)) (node (lf 12953526453) (lf 1135039059036438572) (lf 12953526453) (lf 12953526453)) (node (lf 64328745918501) (lf 120956614574106) (lf 64328745918501) (lf 64328745918501)) (lf 3440961)) (node (node (lf 8191210140077751713934) (lf 1135030260728823904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953460897) (lf 107764152565772) (lf 12953460897) (lf 12953460897)) (node (lf 139104396091565) (lf 122057602613296) (lf 139104396091565) (lf 139104396091565)) (lf 3441021)) (node (node (lf 8486285992611741450374) (lf 116561655496788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1531287651155091538) (lf 1112518865097424988) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 991351) (lf 1144021517937393688))) (node (node (node (lf 88520417992841) (lf 810743599766863918) (lf 88520417992841) (lf 88520417992841)) (node (lf 8855301943827363070096) (lf 1080958479172468766) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9298167940976811344028) (lf 1048588) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3375385)) (node (node (lf 8043618171440365453450) (lf 1035935129564659776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550840493) (lf 1008922878186094676) (lf 12550840493) (lf 12550840493)) (node (lf 1892455) (lf 107762877497376) (lf 1892455) (lf 1892455)) (lf 3408215)) (node (node (lf 123705863954577) (lf 138554572365948) (lf 123705863954577) (lf 123705863954577)) (node (lf 1646789) (lf 990890333842407438) (lf 1646789) (lf 1646789)) (node (lf 140203907735727) (lf 1048656) (lf 140203907735727) (lf 140203907735727)) (lf 94567664803884)) (node (node (lf 12416524453) (lf 1117018061578109028) (lf 12416524453) (lf 12416524453)) (node (lf 16443482325) (lf 6051171642093026263048) (lf 16443482325) (lf 16443482325)) (lf 8523849851) (lf 1144021518205829148)))) (node (node (node (node (lf 1335435) (lf 774711504212951080) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 8264898035527627112476) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101239497) (lf 8191345235418162102280) (lf 15101239497) (lf 15101239497)) (lf 16980549869)) (node (node (lf 116558702772370) (lf 1135014320159031342) (lf 116558702772370) (lf 116558702772370)) (node (lf 466983) (lf 8412553061706957799468) (lf 466983) (lf 466983)) (node (lf 9371954918371161129118) (lf 1071978764487606284) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3457321)) (node (node (lf 18144022454287) (lf 136352865214584) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 1144046261780856928) (lf 1564735) (lf 1564735)) (node (lf 16712081609) (lf 11006427172) (lf 16712081609) (lf 16712081609)) (lf 3457383)) (node (node (lf 1017911383462019235) (lf 774706006990356510) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1925259) (lf 1112496871106445348) (lf 1925259) (lf 1925259)) (node (lf 2056437) (lf 122054381387856) (lf 2056437) (lf 2056437)) (lf 136349106659448))) (node (node (node (lf 11208351879) (lf 1035920282600914984) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 9297996768450533867548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 999883785980035084) (lf 6376104027) (lf 6376104027)) (lf 70927023841345)) (node (node (lf 1253401) (lf 1135014320561684532) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 8265105209906579554348) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025212065) (lf 78073916080142) (lf 123710025212065) (lf 123710025212065)) (lf 3424567)) (node (node (lf 122608365609119) (lf 131955758227542) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325167) (lf 1062947927477813256) (lf 17114325167) (lf 17114325167)) (node (lf 16040943843) (lf 1062939679261327396) (lf 16040943843) (lf 16040943843)) (lf 3252619)) (node (node (lf 3154452519) (lf 1116987275252531244) (lf 3154452519) (lf 3154452519)) (node (lf 14966972559) (lf 1466496) (lf 14966972559) (lf 14966972559)) (lf 8389566517) (lf 878307490654584856))) (node (node (node (lf 147337511141389) (lf 954870334929666092) (lf 147337511141389) (lf 147337511141389)) (node (lf 132503030849681) (lf 1080987066340999196) (lf 132503030849681) (lf 132503030849681)) (node (lf 68725987057755) (lf 999889283538255884) (lf 68725987057755) (lf 68725987057755)) (lf 3227913)) (node (node (lf 1515673) (lf 1144021520219095098) (lf 1515673) (lf 1515673)) (node (lf 12953526425) (lf 9372080991117006307372) (lf 12953526425) (lf 12953526425)) (node (lf 13134604253569890156580) (lf 84667764621338) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162439)) (node (node (lf 35736342749209) (lf 131956697292900) (lf 35736342749209) (lf 35736342749209)) (node (lf 1728707) (lf 120958292295692) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 13153992772) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359103)) (node (node (lf 10920724719606218145828) (lf 138551888052348) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1745107) (lf 135804585246814) (lf 1745107) (lf 1745107)) (lf 2040055) (lf 864776899690758172))) (node (node (node (lf 792721505079378056) (lf 864786795295408174) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1482931) (lf 1144024267119116318) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 1062946276330831884) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 51129505521691) (lf 1116999922857476160) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980074669) (lf 1144031966519083094) (lf 16980074669) (lf 16980074669)) (node (lf 15504007335) (lf 130852622024736) (lf 15504007335) (lf 15504007335)) (lf 3539287)) (node (node (lf 123705863938201) (lf 1135043454868357240) (lf 123705863938201) (lf 123705863938201)) (node (lf 745551) (lf 882803943590625306) (lf 745551) (lf 745551)) (node (lf 8855513644349823500462) (lf 882802289357127728) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107214464483380)) (node (node (lf 12416524425) (lf 138554572406908) (lf 12416524425) (lf 12416524425)) (node (lf 12618104422856248672278) (lf 6493992579054663139336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8255135803) (lf 783713205909569566)))) (node (node (node (node (lf 1597603) (lf 878300894658461736) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122137102) (lf 9371702679952213475356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295834777) (lf 9529573388) (lf 14295834777) (lf 14295834777)) (lf 2089087)) (node (node (lf 2080579607) (lf 878307492533633076) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 9371783753541599313964) (lf 1564857) (lf 1564857)) (node (lf 53332690051153) (lf 90169483231246) (lf 53332690051153) (lf 53332690051153)) (lf 3440943)) (node (node (lf 17044242358287) (lf 139651400097918) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523358271) (lf 1144052859924365436) (lf 8523358271) (lf 8523358271)) (node (lf 1117024664420122824) (lf 129753378816036) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3195245)) (node (node (lf 55528894308389) (lf 1116979578671136798) (lf 55528894308389) (lf 55528894308389)) (node (lf 15906611405) (lf 1112518861339328548) (lf 15906611405) (lf 15906611405)) (lf 2056419) (lf 139651064135806))) (node (node (node (lf 84122371432583) (lf 1116985075893731368) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416622121) (lf 1008916278163537948) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 738678302235164684) (lf 6376087579) (lf 6376087579)) (lf 70926889590881)) (node (node (lf 10330428900450345598984) (lf 878307492936286266) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639449) (lf 8412724198492798189612) (lf 3825639449) (lf 3825639449)) (node (lf 1859683) (lf 6493992588950267789338) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 122606218076303) (lf 1144031962425442390) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862534705) (lf 135800423710732) (lf 70922862534705) (lf 70922862534705)) (node (lf 1639370194860933164) (lf 990882086565675044) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3449251)) (node (node (lf 11745435815) (lf 1144009972528431150) (lf 11745435815) (lf 11745435815)) (node (lf 22549241934) (lf 999906881429028932) (lf 22549241934) (lf 22549241934)) (lf 16980582645) (lf 963853892469833752))) (node (node (node (lf 87420906365063) (lf 131952939196460) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 1135039057962696732) (lf 106114751733905) (lf 106114751733905)) (node (lf 68725718556701) (lf 11811553292) (lf 68725718556701) (lf 68725718556701)) (lf 3293453)) (node (node (lf 12416393353) (lf 954870336271843392) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751532957909018) (lf 9298113871936450363438) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 8191345245313766752282) (lf 16443613413) (lf 16443613413)) (lf 3178833)) (node (node (lf 10625756950164884652056) (lf 1144039662764933220) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125908377247941) (lf 135804584968204) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298240007367613317292) (lf 13154385988) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309953)) (node (node (lf 10920724719606218129416) (lf 1117009265485086804) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14832804037) (lf 9126903816) (lf 14832804037) (lf 14832804037)) (lf 2039929) (lf 954870333855924252))) (node (node (node (lf 96767761850504) (lf 954870335063883822) (lf 96767761850504) (lf 96767761850504)) (node (lf 1482805) (lf 1080958479843557416) (lf 1482805) (lf 1482805)) (node (lf 52232909938719) (lf 1062957271447273484) (lf 52232909938719) (lf 52232909938719)) (lf 3277083)) (node (node (lf 10805813403) (lf 1144021520621748288) (lf 10805813403) (lf 10805813403)) (node (lf 12953428125) (lf 1144039663100477540) (lf 12953428125) (lf 12953428125)) (node (lf 16711999717) (lf 8117450185926272122912) (lf 16711999717) (lf 16711999717)) (lf 3277149)) (node (node (lf 106113677861009) (lf 1144052856904466556) (lf 106113677861009) (lf 106113677861009)) (node (lf 1679555) (lf 1071955127940530202) (lf 1679555) (lf 1679555)) (node (lf 16175194349) (lf 999906875724578884) (lf 16175194349) (lf 16175194349)) (lf 107215269789760)) (node (node (lf 59926672416805) (lf 1144052853481914492) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976631447) (lf 738665114269679624) (lf 122609976631447) (lf 122609976631447)) (lf 17114816731) (lf 878307491057238046)))) (node (node (node (node (lf 565257) (lf 878307491728326696) (lf 565257) (lf 565257)) (node (lf 131404458762415) (lf 8412490002516081475612) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711950489) (lf 990869989521211404) (lf 16711950489) (lf 16711950489)) (lf 140204578824415)) (node (node (lf 10671562903) (lf 1026919680415924276) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 131954818514988) (lf 1564851) (lf 1564851)) (node (lf 53332689952801) (lf 8117306060842591354894) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 88521357615255) (lf 131955624009812) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228243487) (lf 806234502379896840) (lf 4228243487) (lf 4228243487)) (node (lf 1117024664419893416) (lf 792723699068698660) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3162479)) (node (node (lf 125905692598437) (lf 109962438246440) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436465167) (lf 1466438) (lf 5436465167) (lf 5436465167)) (lf 9224480056518695862450) (lf 878294296514854936))) (node (node (node (lf 756688309946753158) (lf 1144006673658003496) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1369129474381414440) (lf 1144024266984898588) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16846135515) (lf 1071944679626637324) (lf 16846135515) (lf 16846135515)) (lf 14167680482238421467232)) (node (node (lf 1253527) (lf 1008908580441292858) (lf 1253527) (lf 1253527)) (node (lf 8120705081) (lf 9371954890327439704108) (lf 8120705081) (lf 8120705081)) (node (lf 15369789603) (lf 738675009874329626) (lf 15369789603) (lf 15369789603)) (lf 3506491)) (node (node (lf 8191075032088930599054) (lf 1035951072684589152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575601) (lf 135800692178956) (lf 12953575601) (lf 12953575601)) (node (lf 139104396091627) (lf 107763951239216) (lf 139104396091627) (lf 139104396091627)) (lf 3219847)) (node (node (lf 15503515811) (lf 1116994971833925690) (lf 15503515811) (lf 15503515811)) (node (lf 6107619411) (lf 16576938054) (lf 6107619411) (lf 6107619411)) (lf 16980549845) (lf 131954482806808))) (node (node (node (lf 7600770206283894702214) (lf 1135001673426501676) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7084346957107568115856) (lf 6346436652957855711262) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 139103322218709) (lf 14764703756) (lf 139103322218709) (lf 139103322218709)) (lf 3244303)) (node (node (lf 1270064576834273307) (lf 1008913531800387648) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12953542837) (lf 1008916280579457088) (lf 12953542837) (lf 12953542837)) (node (lf 16443547813) (lf 7231862355198526914592) (lf 16443547813) (lf 16443547813)) (lf 3342673)) (node (node (lf 88521357598865) (lf 1135033563021803622) (lf 88521357598865) (lf 88521357598865)) (node (lf 1026937276964839618) (lf 16576937996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13503584176538449985582) (lf 15972810822) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 86871083409438)) (node (node (lf 11342766217) (lf 131956428898400) (lf 11342766217) (lf 11342766217)) (node (lf 1745093) (lf 999873890375270408) (lf 1745093) (lf 1745093)) (lf 1693423836756623416) (lf 131954482839580))) (node (node (node (lf 10403111059) (lf 1026927929101942830) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460663054386) (lf 1008916278968844328) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 123710025162911) (lf 129749620408332) (lf 123710025162911) (lf 123710025162911)) (lf 3490079)) (node (node (lf 14832345243) (lf 123158725222496) (lf 14832345243) (lf 14832345243)) (node (lf 16980025517) (lf 8412724220483030745172) (lf 16980025517) (lf 16980025517)) (node (lf 16175128745) (lf 1071944679627030560) (lf 16175128745) (lf 16175128745)) (lf 3514795)) (node (node (lf 7084274890716363292816) (lf 837755302262030364) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1695939) (lf 12013797408) (lf 1695939) (lf 1695939)) (node (lf 132507124990128) (lf 122052099571782) (lf 132507124990128) (lf 132507124990128)) (lf 123154967126112)) (node (node (lf 130304007577765) (lf 1144024266716463128) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711868629) (lf 9127460872) (lf 16711868629) (lf 16711868629)) (lf 70926889492573) (lf 1008913529518686238))))) (node (node (node (node (node (lf 1335431) (lf 1135014319085289502) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 6346436651858344083484) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711868617) (lf 882780298453483528) (lf 16711868617) (lf 16711868617)) (lf 16980599021)) (node (node (lf 14295670937) (lf 1116988374428614702) (lf 14295670937) (lf 14295670937)) (node (lf 16443154597) (lf 1117024660258488360) (lf 16443154597) (lf 16443154597)) (node (lf 9371954918371161194702) (lf 1062970465587003404) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3375401)) (node (node (lf 1810589) (lf 16107765899) (lf 1810589) (lf 1810589)) (node (lf 1135012671697354908) (lf 9150621006130030886998) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16175112361) (lf 999887086797176864) (lf 16175112361) (lf 16175112361)) (lf 3359079)) (node (node (lf 11208532131) (lf 131951865495580) (lf 11208532131) (lf 11208532131)) (node (lf 1925315) (lf 1112510064977739808) (lf 1925315) (lf 1925315)) (node (lf 679987) (lf 999920069864292432) (lf 679987) (lf 679987)) (lf 126456924602470))) (node (node (node (lf 10134560903) (lf 1008898684836642856) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410598) (lf 900815593455075356) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1117015867253129368) (lf 792718200033984524) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1148553160883421374)) (node (node (lf 14429708439) (lf 131954483036212) (lf 14429708439) (lf 14429708439)) (node (lf 2023615) (lf 9150539918246993887276) (lf 2023615) (lf 2023615)) (node (lf 70925010214945) (lf 9530114062) (lf 70925010214945) (lf 70925010214945)) (lf 3522869)) (node (node (lf 122606352326807) (lf 1008923973604081750) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325087) (lf 1112496869227397128) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 990882084149575716) (lf 16040960235) (lf 16040960235)) (lf 3359091)) (node (node (lf 1026919682631049378) (lf 963864887921655852) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6375989263) (lf 15839158380) (lf 6375989263) (lf 6375989263)) (lf 8121131061) (lf 810731505138958360))) (node (node (node (lf 1171595) (lf 878307491996762156) (lf 1171595) (lf 1171595)) (node (lf 132503030849705) (lf 1080981568782778396) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569883) (lf 90164651393036) (lf 14698569883) (lf 14698569883)) (lf 3514795)) (node (node (lf 1319065) (lf 1116999922454822970) (lf 1319065) (lf 1319065)) (node (lf 12416622761) (lf 1144046258291195948) (lf 12416622761) (lf 12416622761)) (node (lf 59930162274341) (lf 130852219371546) (lf 59930162274341) (lf 59930162274341)) (lf 3522881)) (node (node (lf 1318945) (lf 1135030264486920288) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 135802839924748) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507057627309) (lf 129754184122416) (lf 132507057627309) (lf 132507057627309)) (lf 3473789)) (node (node (lf 1384489) (lf 123158725263456) (lf 1384489) (lf 1384489)) (node (lf 1531287650685304900) (lf 1112519964609069148) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1040503) (lf 878288799225069596))) (node (node (node (lf 97316511015049) (lf 878300895061114926) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 9150359766565317345310) (lf 1466419) (lf 1466419)) (node (lf 9298167940976811278492) (lf 882802288551657484) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3408153)) (node (node (lf 8043618172539877081226) (lf 131954281373760) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550840477) (lf 1026937276695609428) (lf 12550840477) (lf 12550840477)) (node (lf 13208400242012121219110) (lf 10738073632) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424599)) (node (node (lf 123708011454623) (lf 138554572824700) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490495625) (lf 98415821193230) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 122060555403356) (lf 140203773452463) (lf 140203773452463)) (lf 107213927612460)) (node (node (lf 11342749833) (lf 1135032460087623780) (lf 11342749833) (lf 11342749833)) (node (lf 1761367) (lf 6051225685288554807304) (lf 1761367) (lf 1761367)) (lf 8389615675) (lf 756691608145297438)))) (node (node (node (node (lf 1597579) (lf 878296496611885096) (lf 1597579) (lf 1597579)) (node (lf 61027123585039) (lf 1080956280014962716) (lf 61027123585039) (lf 61027123585039)) (node (lf 16711950549) (lf 8707854069482969071624) (lf 16711950549) (lf 16711950549)) (lf 16980549853)) (node (node (lf 116560313385106) (lf 1144021519413788718) (lf 116560313385106) (lf 116560313385106)) (node (lf 466967) (lf 1080966176693501996) (lf 466967) (lf 466967)) (node (lf 9371954918370892693662) (lf 122054381387788) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522857)) (node (node (lf 52229017165851) (lf 138551888011388) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 9298276029010826690656) (lf 4362592315) (lf 4362592315)) (node (lf 16712081577) (lf 11006509092) (lf 16712081577) (lf 16712081577)) (lf 3506535)) (node (node (lf 1351717) (lf 963857191340261406) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226382986) (lf 98417297195044) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2007219) (lf 999920072146010204) (lf 2007219) (lf 2007219)) (lf 136352529252472))) (node (node (node (lf 747680011046158471) (lf 1035935127954047016) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1450033) (lf 9371783744745506291740) (lf 1450033) (lf 1450033)) (node (lf 6241869907) (lf 1062934181702746124) (lf 6241869907) (lf 6241869907)) (lf 70927023808609)) (node (node (lf 1261025489527685128) (lf 1144013270727770164) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515577) (lf 8412679162496524402732) (lf 1515577) (lf 1515577)) (node (lf 15101321377) (lf 87971265249306) (lf 15101321377) (lf 15101321377)) (lf 3473719)) (node (node (lf 87421577519247) (lf 1117010368419266646) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 98415820259340) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 1071946878650286116) (lf 16846282987) (lf 16846282987)) (lf 3375481)) (node (node (lf 6912548903) (lf 1135001673762045996) (lf 6912548903) (lf 6912548903)) (node (lf 16040714383) (lf 882803945067020336) (lf 16040714383) (lf 16040714383)) (lf 7852564565) (lf 109961364463640))) (node (node (node (lf 1171471) (lf 1008900883859898412) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 9371954881531346681884) (lf 106114751766673) (lf 106114751766673)) (node (lf 68725987057749) (lf 1062939679260966924) (lf 68725987057749) (lf 68725987057749)) (lf 3178765)) (node (node (lf 101715631349897) (lf 109964048818240) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 9150422825756193669166) (lf 16711688377) (lf 16711688377)) (node (lf 15906676963) (lf 990876586591518746) (lf 15906676963) (lf 15906676963)) (lf 3227975)) (node (node (lf 35736342732825) (lf 1117018061242564708) (lf 35736342732825) (lf 35736342732825)) (node (lf 1859779) (lf 135804450734092) (lf 1859779) (lf 1859779)) (node (lf 8855504637150434525356) (lf 120959433146436) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3383707)) (node (node (lf 10920688686960707141640) (lf 139651399680126) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 121510330785989) (lf 639585914816921608) (lf 121510330785989) (lf 121510330785989)) (lf 2089207) (lf 878307490923020316))) (node (node (node (lf 87970662170760) (lf 878307492130979886) (lf 87970662170760) (lf 87970662170760)) (node (lf 1532083) (lf 6862963506918730334248) (lf 1532083) (lf 1532083)) (node (lf 69825498701911) (lf 107756837699596) (lf 69825498701911) (lf 69825498701911)) (lf 3522841)) (node (node (lf 51129237069837) (lf 1135012668542779456) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953493677) (lf 1135030264822464608) (lf 12953493677) (lf 12953493677)) (node (lf 16040911015) (lf 10738466848) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 106113677893777) (lf 1135043458626453624) (lf 106113677893777) (lf 106113677893777)) (node (lf 876635) (lf 990890334647713818) (lf 876635) (lf 876635)) (node (lf 9372026984762365821102) (lf 8117450194722365145136) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 102264246198330)) (node (node (lf 6789194545579406164104) (lf 139654084034686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14967038163) (lf 8117306057544056471560) (lf 14967038163) (lf 14967038163)) (lf 17114833147) (lf 878297595452440606)))) (node (node (node (node (lf 873787397950750854) (lf 837761898996252712) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 97318524477583) (lf 6862963500321660567580) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711852185) (lf 792711602964119564) (lf 16711852185) (lf 16711852185)) (lf 70927023726687)) (node (node (lf 5838675991) (lf 109964250480692) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 8265006130714777223212) (lf 1515687) (lf 1515687)) (node (lf 70925010329693) (lf 6493992582353198022670) (lf 70925010329693) (lf 70925010329693)) (lf 3457327)) (node (node (lf 52228882915343) (lf 1008922874092453972) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 98415417589768) (lf 4228341807) (lf 4228341807)) (node (lf 1117024664420122792) (lf 130852890460196) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3260781)) (node (node (lf 55528894341157) (lf 1134993977180651550) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 12013928496) (lf 5436465223) (lf 5436465223)) (lf 2056403) (lf 878287699444989976))) (node (node (node (lf 92919001391241) (lf 1116999921246863400) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737416605737) (lf 1026930676673052700) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357961242) (lf 10737680396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926889590849)) (node (node (lf 1261038684137005064) (lf 109964250529850) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 8120639541) (lf 1080987067414741036) (lf 8120639541) (lf 8120639541)) (node (lf 6913040483) (lf 7231862351899992031258) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 122606218043535) (lf 1026943869671735392) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862469153) (lf 90163376324620) (lf 70922862469153) (lf 70922862469153)) (node (lf 1639378441399517228) (lf 8707863092075386617892) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3473785)) (node (node (lf 11342766215) (lf 1008908580776837178) (lf 11342766215) (lf 11342766215)) (node (lf 184724396580942) (lf 1062957276212330564) (lf 184724396580942) (lf 184724396580942)) (lf 16712114405) (lf 1008889888743620632))) (node (node (node (lf 96217938927759) (lf 131954482970668) (lf 96217938927759) (lf 96217938927759)) (node (lf 132504104607913) (lf 1144046257217454108) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441861204) (lf 13153894412) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3326221)) (node (node (lf 1269787) (lf 963875882702389312) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 9298167915131978907694) (lf 12819325083) (lf 12819325083)) (node (lf 15906676933) (lf 8781641055673546145818) (lf 15906676933) (lf 15906676933)) (lf 3211601)) (node (node (lf 87046201075363972919820312) (lf 131956831510630) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 954875284611965122) (lf 135805524606988) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1957999) (lf 655430) (lf 1957999) (lf 1957999)) (lf 83572548526104)) (node (node (lf 92919941079177) (lf 1135023663994601556) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443482325) (lf 792708304429219848) (lf 16443482325) (lf 16443482325)) (lf 1693423836756623476) (lf 963877533110681628))) (node (node (node (lf 1237139) (lf 963877534318641198) (lf 1237139) (lf 1237139)) (node (lf 64325255864357) (lf 9297933724652820332584) (lf 64325255864357) (lf 64325255864357)) (node (lf 69825364418591) (lf 1071964470836232204) (lf 69825364418591) (lf 69825364418591)) (lf 3490077)) (node (node (lf 10805813403) (lf 116561655914580) (lf 10805813403) (lf 10805813403)) (node (lf 16980123821) (lf 1144040762612105318) (lf 16980123821) (lf 16980123821)) (node (lf 15504023721) (lf 87969520730144) (lf 15504023721) (lf 15504023721)) (lf 3342685)) (node (node (lf 123705863905425) (lf 131951597060120) (lf 123705863905425) (lf 123705863905425)) (node (lf 1794253) (lf 1112519960179884058) (lf 1794253) (lf 1794253)) (node (lf 132507192107185) (lf 107760730030148) (lf 132507192107185) (lf 132507192107185)) (lf 13422952587)) (node (node (lf 59926672416781) (lf 1080949682676662296) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951382) (lf 96766150443016) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816699) (lf 954849991749959710)))) (node (node (node (node (lf 303117) (lf 109962438205480) (lf 303117) (lf 303117)) (node (lf 131403519221903) (lf 1080958479038251036) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711753881) (lf 999877188910170124) (lf 16711753881) (lf 16711753881)) (lf 140203773386943)) (node (node (lf 10268893319) (lf 1026927929504596020) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 1144024268058640428) (lf 1466535) (lf 1466535)) (node (lf 70925010329633) (lf 8191093037137563779086) (lf 70925010329633) (lf 70925010329633)) (lf 3391797)) (node (node (lf 88521357615247) (lf 1117009265149542484) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575611) (lf 1112479277041090568) (lf 12953575611) (lf 12953575611)) (node (lf 1117024664285675688) (lf 8707655926492527198244) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3211631)) (node (node (lf 125906229469349) (lf 1116985076229275688) (lf 125906229469349) (lf 125906229469349)) (node (lf 6375989319) (lf 2023494) (lf 6375989319) (lf 6375989319)) (lf 2007157) (lf 774702708119928856))) (node (node (node (lf 900803498022609030) (lf 1144021519011135528) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 106114751783085) (lf 8412670146501176623132) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853147) (lf 87969520418828) (lf 14832853147) (lf 14832853147)) (lf 14167680482238421270592)) (node (node (lf 88520954929289) (lf 1008913531397734458) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825541145) (lf 9150611975841031946284) (lf 3825541145) (lf 3825541145)) (node (lf 8634112179769926238370) (lf 96767358402586) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522875)) (node (node (lf 8191210140627843104918) (lf 131956428857440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575585) (lf 1466380) (lf 12953575585) (lf 12953575585)) (node (lf 139104396091621) (lf 11811733552) (lf 139104396091621) (lf 139104396091621)) (lf 3375485)) (node (node (lf 11745419399) (lf 1135009370343440442) (lf 11745419399) (lf 11745419399)) (node (lf 14430134419) (lf 135804450734160) (lf 14430134419) (lf 14430134419)) (lf 16980549813) (lf 1116999920173121560))) (node (node (node (lf 7600842263877932630150) (lf 1135014320024813612) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8855301943827497320616) (lf 7822194193255813709854) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218653) (lf 14898937868) (lf 139103322218653) (lf 139103322218653)) (lf 3260687)) (node (node (lf 6862900449933387776138) (lf 1026926277485690944) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953542829) (lf 1117024661869101120) (lf 12953542829) (lf 12953542829)) (node (lf 15369543845) (lf 738678305187987488) (lf 15369543845) (lf 15369543845)) (lf 3391829)) (node (node (lf 106113677910169) (lf 1144040762276560998) (lf 106113677910169) (lf 106113677910169)) (node (lf 179226167328839) (lf 12013649934) (lf 179226167328839) (lf 179226167328839)) (node (lf 140203907735783) (lf 1048646) (lf 140203907735783) (lf 140203907735783)) (lf 107212988088350)) (node (node (lf 97318121808009) (lf 1117015862554853472) (lf 97318121808009) (lf 97318121808009)) (node (lf 2007253) (lf 1062924286097981448) (lf 2007253) (lf 2007253)) (lf 2040053) (lf 1116999920441557020))) (node (node (node (lf 14161207443) (lf 1035923581135798318) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741530148) (lf 1144024267790204968) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140202833862815) (lf 8590508044) (lf 140202833862815) (lf 140202833862815)) (lf 3178785)) (node (node (lf 14832345243) (lf 123158725681248) (lf 14832345243) (lf 14832345243)) (node (lf 16980025501) (lf 9150593983432754987092) (lf 16980025501) (lf 16980025501)) (node (lf 16711999689) (lf 87969520812064) (lf 16711999689) (lf 16711999689)) (lf 3539297)) (node (node (lf 8265006124671624773784) (lf 109961632940060) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1794255) (lf 16577200160) (lf 1794255) (lf 1794255)) (node (lf 1007733) (lf 129749620490310) (lf 1007733) (lf 1007733)) (lf 123158389719136)) (node (node (lf 15906250925) (lf 7895918118056491204636) (lf 15906250925) (lf 15906250925)) (node (lf 14430150809) (lf 120955406614536) (lf 14430150809) (lf 14430150809)) (lf 68727329366109) (lf 131951999672350))))) (node (node (node (node (node (lf 1597575) (lf 1144001176099864606) (lf 1597575) (lf 1597575)) (node (lf 34637904994319) (lf 6862945485923151052828) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430052505) (lf 74775381196808) (lf 14430052505) (lf 14430052505)) (lf 16980599005)) (node (node (lf 14295670941) (lf 1116999921649516590) (lf 14295670941) (lf 14295670941)) (node (lf 2007221) (lf 8264925065921484406828) (lf 2007221) (lf 2007221)) (node (lf 8265145767599913156766) (lf 1071977664975962124) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408169)) (node (node (lf 1302559) (lf 16107765955) (lf 1302559) (lf 1302559)) (node (lf 1135012671697289372) (lf 9298185957018279116896) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16711983305) (lf 96768029491236) (lf 16711983305) (lf 16711983305)) (lf 3408231)) (node (node (lf 15235063971) (lf 1116978479159509020) (lf 15235063971) (lf 15235063971)) (node (lf 1925339) (lf 12013830180) (lf 1925339) (lf 1925339)) (node (lf 111830139851395718072385586) (lf 1062970465587003472) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 16107307147))) (node (node (node (lf 11208302727) (lf 1008913530189774888) (lf 11208302727) (lf 11208302727)) (node (lf 1071953480082833550) (lf 1080966175619760156) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1117015867118911640) (lf 882790193923571724) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023841401)) (node (node (lf 14429642887) (lf 1116999922052169780) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 9298113870836938735660) (lf 1368215) (lf 1368215)) (node (lf 12986944728738600452128) (lf 882783596988366862) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359031)) (node (node (lf 105014166282383) (lf 1008923977362178134) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325179) (lf 98415418064904) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 1062939679261245476) (lf 15906726115) (lf 15906726115)) (lf 3391859)) (node (node (lf 1026919682631073957) (lf 1008900884195442732) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7449731087) (lf 15973376110) (lf 7449731087) (lf 7449731087)) (lf 8389566565) (lf 837753102903230488))) (node (node (node (lf 1269899) (lf 109962706640940) (lf 1269899) (lf 1269899)) (node (lf 106114751783057) (lf 9371909845535072895004) (lf 106114751783057) (lf 106114751783057)) (node (lf 16846119067) (lf 90165322481676) (lf 16846119067) (lf 16846119067)) (lf 3547567)) (node (node (lf 12416393353) (lf 1135009370007896122) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 9298276000423524368428) (lf 12416622745) (lf 12416622745)) (node (lf 13134604257418382426180) (lf 882790194729222170) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3547567)) (node (node (lf 18144022470681) (lf 1144037459983581280) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194036617376) (lf 12013060108) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139104127590573) (lf 11812208688) (lf 139104127590573) (lf 139104127590573)) (lf 3506557)) (node (node (lf 31339370061861) (lf 16107765904) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832804051) (lf 120958292590684) (lf 14832804051) (lf 14832804051)) (lf 974951) (lf 878294296783290396))) (node (node (node (lf 97317584773263) (lf 837765197531136046) (lf 97317584773263) (lf 97317584773263)) (node (lf 434227) (lf 9297933719155262193694) (lf 434227) (lf 434227)) (node (lf 9298154428528259072156) (lf 96761721257996) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3424537)) (node (node (lf 1286173) (lf 131954483134528) (lf 1286173) (lf 1286173)) (node (lf 16980074677) (lf 1135023667752697940) (lf 16980074677) (lf 16980074677)) (node (lf 13208400238163494748198) (lf 120957017227296) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473751)) (node (node (lf 88521223381137) (lf 139654083993726) (lf 88521223381137) (lf 88521223381137)) (node (lf 13490495625) (lf 806234503587856410) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762366017742) (lf 129757136912476) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 95667176431662)) (node (node (lf 12416589993) (lf 1117019161089736806) (lf 12416589993) (lf 12416589993)) (node (lf 52232641470535) (lf 87970057289736) (lf 52232641470535) (lf 52232641470535)) (lf 8523833435) (lf 878294296917508126)))) (node (node (node (node (lf 1335443) (lf 783718703467708456) (lf 1335443) (lf 1335443)) (node (lf 11142112670088899641358) (lf 9150341751067296202780) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15101239449) (lf 693632409685573644) (lf 15101239449) (lf 15101239449)) (lf 16980484317)) (node (node (lf 116560313417874) (lf 837768496066019380) (lf 116560313417874) (lf 116560313417874)) (node (lf 93696104730989123072213014) (lf 9150422824656682041388) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371950412022486253726) (lf 1071986461069115404) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3359023)) (node (node (lf 18144022421519) (lf 138551888470140) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592303) (lf 1135043461646352504) (lf 4362592303) (lf 4362592303)) (node (lf 16174882985) (lf 120957285662756) (lf 16174882985) (lf 16174882985)) (lf 3539303)) (node (node (lf 29140078370853) (lf 1008893187614048286) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738501) (lf 990890335318802468) (lf 14832738501) (lf 14832738501)) (lf 2056439) (lf 138548129915004))) (node (node (node (lf 1122313) (lf 131952670761000) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 1080969474154692636) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255152219) (lf 1071941381091704844) (lf 8255152219) (lf 8255152219)) (lf 70927023808577)) (node (node (lf 1261038684137005078) (lf 1144021519816441908) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543157) (lf 9150548925446248644652) (lf 4362543157) (lf 4362543157)) (node (lf 15101304993) (lf 7231844337501482516506) (lf 15101304993) (lf 15101304993)) (lf 3506487)) (node (node (lf 122606218076311) (lf 1135024763170685014) (lf 122606218076311) (lf 122606218076311)) (node (lf 1581121) (lf 98416625664012) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 8191345250811324891172) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 6912598055) (lf 1144008873016803372) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580942) (lf 1112496871911751728) (lf 184724396580942) (lf 184724396580942)) (lf 7852564533) (lf 109964250251288))) (node (node (node (lf 148439304486927) (lf 1008913530458210348) (lf 148439304486927) (lf 148439304486927)) (node (lf 132504104607917) (lf 9298185919634883772444) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332555767837) (lf 1071946878649925644) (lf 53332555767837) (lf 53332555767837)) (lf 3195149)) (node (node (lf 10805780617) (lf 109964250579008) (lf 10805780617) (lf 10805780617)) (node (lf 12416524441) (lf 1144024268192858158) (lf 12416524441) (lf 12416524441)) (node (lf 15369789637) (lf 999883785980477466) (lf 15369789637) (lf 15369789637)) (lf 3162443)) (node (node (lf 53328528777241) (lf 1117018065000661092) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 122052099334156) (lf 1613893) (lf 1613893)) (node (lf 9298240007368015970476) (lf 129755526299716) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408255)) (node (node (lf 10920724715757726105608) (lf 1008922874427998292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832804051) (lf 693629111150673928) (lf 14832804051) (lf 14832804051)) (lf 2023655) (lf 109964250284060))) (node (node (node (lf 96766755192968) (lf 109962840858670) (lf 96766755192968) (lf 96766755192968)) (node (lf 1466531) (lf 7822194198753371848744) (lf 1466531) (lf 1466531)) (node (lf 53332690001951) (lf 990899676335603724) (lf 53332690001951) (lf 53332690001951)) (lf 3162395)) (node (node (lf 51129505521677) (lf 1135014321366990912) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953493661) (lf 1144037464077221984) (lf 12953493661) (lf 12953493661)) (node (lf 1108016365720846502) (lf 882793492593016864) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178845)) (node (node (lf 123705863938193) (lf 1144050657881211000) (lf 123705863938193) (lf 123705863938193)) (node (lf 181426532859982) (lf 1112510064575086618) (lf 181426532859982) (lf 181426532859982)) (node (lf 9372026984762097385646) (lf 107757508804676) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 107214867136570)) (node (node (lf 1417261) (lf 1135043455203901560) (lf 1417261) (lf 1417261)) (node (lf 14430134423) (lf 8707601867903835865096) (lf 14430134423) (lf 14430134423)) (lf 16980598971) (lf 878300893987373086)))) (node (node (node (node (lf 106505) (lf 878304193193394216) (lf 106505) (lf 106505)) (node (lf 131403519221927) (lf 7822194192156302082076) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711950537) (lf 882783596853706764) (lf 16711950537) (lf 16711950537)) (lf 115457138711704186634616894)) (node (node (lf 5838725143) (lf 1008905281906409524) (lf 5838725143) (lf 5838725143)) (node (lf 1515671) (lf 1080969475228434476) (lf 1515671) (lf 1515671)) (node (lf 53332690051105) (lf 7231862345302922264590) (lf 53332690051105) (lf 53332690051105)) (lf 3178801)) (node (node (lf 86441664369572614550798358) (lf 1026937272601968724) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 135798812934152) (lf 4228341791) (lf 4228341791)) (node (lf 1080990369708572840) (lf 11006902308) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3309933)) (node (node (lf 10773348927599370633253) (lf 1144001176435408926) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 6376005711) (lf 13154803780) (lf 6376005711) (lf 6376005711)) (lf 2056371) (lf 711652313336627224))) (node (node (node (lf 110511187435657) (lf 1134999474403246120) (lf 110511187435657) (lf 110511187435657)) (node (lf 1369121227842879528) (lf 131954818383900) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967087323) (lf 882793492458504204) (lf 14967087323) (lf 14967087323)) (lf 70926889394241)) (node (node (lf 10805780631) (lf 954865384912748602) (lf 10805780631) (lf 10805780631)) (node (lf 4362543145) (lf 9150593961442522431532) (lf 4362543145) (lf 4362543145)) (node (lf 15504023779) (lf 8117306067439661121562) (lf 15504023779) (lf 15504023779)) (lf 3440955)) (node (node (lf 122608365592719) (lf 1026943873429831776) (lf 122608365592719) (lf 122608365592719)) (node (lf 11806208975238511067168) (lf 98417296834572) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1639378441399468076) (lf 8781713118765142343716) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3506553)) (node (node (lf 15503532199) (lf 1026922979286351930) (lf 15503532199) (lf 15503532199)) (node (lf 22549364817) (lf 1112519962998456388) (lf 22549364817) (lf 22549364817)) (lf 16712114357) (lf 1008913529116033048))) (node (node (node (lf 113810124972175) (lf 1116987274916986924) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030800529) (lf 9298275991627431346204) (lf 132503030800529) (lf 132503030800529)) (node (lf 12839366271999406669852) (lf 573452) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3162383)) (node (node (lf 32437673631771) (lf 963877535526600768) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845856923) (lf 1144024268595511348) (lf 16845856923) (lf 16845856923)) (node (lf 15906676901) (lf 90170691190816) (lf 15906676901) (lf 15906676901)) (lf 3244369)) (node (node (lf 10625756967207516225564) (lf 1117019164512288870) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026932878649893058) (lf 135805658841100) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61030076833839) (lf 14764703814) (lf 61030076833839) (lf 61030076833839)) (lf 107212585435160)) (node (node (lf 11342766245) (lf 1008923973939626070) (lf 11342766245) (lf 11342766245)) (node (lf 1810645) (lf 882780298318807048) (lf 1810645) (lf 1810645)) (lf 13872528070710259515448) (lf 1008892087766876188))) (node (node (node (lf 1269907) (lf 1008901983371526190) (lf 1269907) (lf 1269907)) (node (lf 1387139475112869924) (lf 9371720700947792756776) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 105784551419033653416149022) (lf 107760730013708) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359007)) (node (node (lf 121506840682651) (lf 117661167083606) (lf 121506840682651) (lf 121506840682651)) (node (lf 16980123805) (lf 139654084493438) (lf 16980123805) (lf 16980123805)) (node (lf 16712081639) (lf 990879885126402080) (lf 16712081639) (lf 16712081639)) (lf 3318163)) (node (node (lf 123708011454617) (lf 756690508969213980) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925325) (lf 806234503990509600) (lf 1925325) (lf 1925325)) (node (lf 16175194289) (lf 990899676335702084) (lf 16175194289) (lf 16175194289)) (lf 13423370384)) (node (node (lf 59926403915789) (lf 1080958478769815576) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101255893) (lf 107761266884616) (lf 15101255893) (lf 15101255893)) (lf 9372081034554964132026) (lf 963857191004717086)))) (node (node (node (node (lf 565261) (lf 109964250382376) (lf 565261) (lf 565261)) (node (lf 131403384938639) (lf 9150359765465805717532) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008923978503880856) (lf 1062927584632881164) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1148555360443678942)) (node (node (lf 10671546515) (lf 1035926879670681652) (lf 10671546515) (lf 10671546515)) (node (lf 1466519) (lf 7896161321232462676012) (lf 1466519) (lf 1466519)) (node (lf 70925010313297) (lf 8707601871202370748430) (lf 70925010313297) (lf 70925010313297)) (lf 3424565)) (node (node (lf 105014166282395) (lf 1117009268907638868) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 12013600776) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 8117450188125295378468) (lf 7449976939) (lf 7449976939)) (lf 3285391)) (node (node (lf 810742502202319010) (lf 837764098355052588) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7449731143) (lf 1466448) (lf 7449731143) (lf 7449731143)) (lf 8389599349) (lf 878296495538143256))) (node (node (node (lf 900812294115631238) (lf 878297596391964716) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318524526737) (lf 1080980469271134236) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967070931) (lf 11006148620) (lf 14967070931) (lf 14967070931)) (lf 3416479)) (node (node (lf 10268893321) (lf 1035930178205564986) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 9298185928430976794668) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 107762474844186) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 131956429316192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691323553) (lf 2023436) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507057823949) (lf 11811815472) (lf 132507057823949) (lf 132507057823949)) (lf 3391869)) (node (node (lf 15503581351) (lf 1144016569598197818) (lf 15503581351) (lf 15503581351)) (node (lf 8043744303020015894674) (lf 999920075568562268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547829) (lf 1134990678310223896))) (node (node (node (lf 7600842271574581174410) (lf 1144008872681259052) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8855234388183685070992) (lf 7895981169550786134046) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9298167940976811344076) (lf 15838576652) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3293455)) (node (node (lf 8043492070650799079562) (lf 1026927930309902400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953542813) (lf 1135039060378615872) (lf 12953542813) (lf 12953542813)) (node (lf 130307497435301) (lf 8117306070738196004896) (lf 130307497435301) (lf 130307497435301)) (lf 3490133)) (node (node (lf 123705863954585) (lf 136355549110392) (lf 123705863954585) (lf 123705863954585)) (node (lf 179227241070663) (lf 882803942785318926) (lf 179227241070663) (lf 179227241070663)) (node (lf 132507192058031) (lf 14764703824) (lf 132507192058031) (lf 132507192058031)) (lf 92368641548328)) (node (node (lf 11879653541) (lf 1135030261064368224) (lf 11879653541) (lf 11879653541)) (node (lf 134705007206597) (lf 1071931485486940168) (lf 134705007206597) (lf 134705007206597)) (lf 2039993) (lf 1134992877333479452))) (node (node (node (lf 12147957907) (lf 1035935128356700206) (lf 12147957907) (lf 12147957907)) (node (lf 12416622757) (lf 8265096200508301541416) (lf 12416622757) (lf 12416622757)) (node (lf 140202699612375) (lf 120952453726220) (lf 140202699612375) (lf 140202699612375)) (lf 3277089)) (node (node (lf 1319069) (lf 125357748478052) (lf 1319069) (lf 1319069)) (node (lf 16979959965) (lf 9298185950421209350228) (lf 16979959965) (lf 16979959965)) (node (lf 16711999657) (lf 8191345248612301635616) (lf 16711999657) (lf 16711999657)) (lf 3375461)) (node (node (lf 8265006124671624773776) (lf 954848892573876252) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1925327) (lf 792721498770374688) (lf 1925327) (lf 1925327)) (node (lf 958563) (lf 8590590022) (lf 958563) (lf 958563)) (lf 125353990381668)) (node (node (lf 15906218149) (lf 8264852999531353325596) (lf 15906218149) (lf 15906218149)) (node (lf 15101255881) (lf 122054918258696) (lf 15101255881) (lf 15101255881)) (lf 14020102025499227619420) (lf 131954482855966))))))
set_option maxRecDepth 524288 in
private def p21115 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f4308852f0a7a255446e85a10bb21cbc31f8701099212cc25a859b11c21574310861f065a0fb4243468f9bfe056c7028e0d1bca18cc34782ef0586228c3ef4de582b638146f38dff1bca383417782c311461f5a707c0950126249447b87f89c1b382c4a386271285382e319862d12e1228e44f8de7008e228c31987bf029e38244448e070686339c65680ed1869382602282491bed228e191804511460d0c7038df710ed381e023822f1a8232f40768c529bfb002c000855d0ac6070a451cdfd068d227e49e863312c51a3e6f28de68aff37842aa82bf0b86228c2ae8563113e218c0d6822f062a084434786930c92190439687090bb215fc2724e0580120bdc701c2f1011138062de808c9bff0e241bc83d7020a11826fec2590ef537be17b82ff1bdd37ee19b86c30c821cc42ec4df98c5a18bc46c4df78ac6089a6fac1d10bb237ce34587230e6937c617882fb1bdf210c31c884c9bdb035c6564deb99ae33a40fb8c349bd31bf4179866d1bce0bbc6f24de7904a18cc41b4de59bc2378e44b86331151378615f85c304ce16940c78ddf8bb209e46eecdc90e5d1bf637e89430c6a236237ec6330c7223b2336c84d0c66216a253c66d094e191c37e413f87ae023a09dc13b054604fa474c5cd11d1376e2c9861091ef0cb447b4dd984b201c26ebc323068d199e399866691ef011c02280a511ed1c2e391870a9bab373c0574dd38e821992392c6490e4a161a6e7c6651b931d0434e4dab852e0a4c0238045027212b40a14d9b8bea188a5ffc6490d4e0a3a344c7330d11257e3a68704839f002c00086210c46158c2ae83f1039d25360578909851e36ac33148fb815e0cdc33387330d8523a619185ed0132188a442c597055519a615e81d101661a2c391866881330e241c08047008a00340058001090e02640ae813890df0bbc04648578b9a0cac31186250b2e085c1554833800213f61b480cf008108fe05482aa839f070c15541678012023404582f905de09720adc23f039e0e2c1c0816702b615dc4af856b09fa24123c5c6450cd5059e44288810a1621ba0adc23f045a01140ad883312be06ac48483690a0625343c5825104b201b442b88e9028a064415b816691ef120c0a1484784da366a40ec26d0b9a17d42cd47ad9a1607dc6ac415b847e056c285881d000208fc0ad850b045a06ac4238dc900822fec3d682bd03a21a2c32186691b9e23ec5ff84a507f602cc04a88f69b9f011420088f7012a02cc0a28c0b80da1dd25ffc8470002142c6e4804117f6177420f88fb181612641f68bfe9b9300342ee83890012102420a841b077e302e006838b001613dc28084bd0a16172c60548478a1613dc006838b0016140425e85dd0b960e2400488470f5a102420a841b077e302e47d8c0b119a09646e44c0b8c6e18c448689110bda188414d859a92ab23740c88842908f00bc0d5822d008a0af43ba88ff04a209640368847119a05140c88167861e072c34486410d860cda0adc82f02b6059c208890482cf0114017878700da051448c89050b96105c27e841d080a24f44aa87b91252171c04a81670c921b846cf846b08de11b43fe8967065a18920b3c2bd0cc602ba0adc82f035608b40008dcf02b6106c6ea415b845a375c20484151ba624f41c4838106f201145fd849f09321e1c036815b02ce121c2308c0a9baf20bc0d580011bab1ee402082bd03a21a2c32186690f0e011403681450169373e20b84fd083a1044202893d12aa1ee448c89290b8e0af41dc809503a21a1434586490c861b8433483eb093a02ca11fc23f1b9d374e0008dd1819201026a2cd071a8a07dc6294dcb862a37162f282d09b3717d46cd478384020bb40d1423f808a000411f87831b9508fe6e88dca839f01146e28555047e373c2b9855f039e00bc0378775008a00bc037850b0f15073e0e78dd31ba21e2a6e9c04500021e2c3c1c06f06d201020e7c045000214042858dd3008201bc3af877f0f06171c022806f035a363c38286490d0a073c15e8754839f011403781cf031a064410087629ba71dd46e8c0451ba601ba6e7c045000237446e78041007e374e06780709b9f01146e74dd1808a0da46e7c06f0f0d08fe6e285550aee20bc4af8905045a13f4283841d12aa252c3dc85c7035a0af46c787870e0a08fc32488530d0a37360c881ca9b8b01141138dc50496372e3c58dc98a161dd26e2c045044e257c48285cb082e24f46e288e5048e1e1a6e3c74d0dc1371631b863112c6259c19582298bda1882113c227054208a20c1c4af018a04040c14dc3830a070a588c43d01bd2b7656e8b0f0c562c421f0c3e108c1370619186228427084c14786931b7f1ccc35546958e461a5204cc09b0132121c1c480149b7b011402e46f38e3e1bca6ddc525071936e606080889b6f10fc2cd4db5841201426d9c1e9007d36c616583469b5f1d0439346cb8e721b2a6d6c28f0d3636ae3a686a69b530c7c1154da783ca00fa6d2c32d0bda367232bc7390cad02f605e82aa8cdf1ce43374da38e2e1bdc3294da1861a0b4613482d09b3f0ee41f54d9d8b9a11f431141b78b9e06dc1554d9b864e0b626ccc3ad00c1365e2e685651b2b06fc2774d93896a13226c8c2af04ce065413c41e783ce07641554b058b8e17245824acd861a0c3c5664d8f896a13922eac5c30ba927e615782b913f1) (ReplayFast.packedGroup 6 0x188c0e784868c8f167c2d1892084f7099c34e827a8c8b191c352464184ce09ea105c0b30832082c0ba8774841702cc20c80c904150b9e2e685ed0c3d082e0228c0a82cf1d0436e40b382b602cc0b3868f00120b9c41d89710c6a23c4320820b0a8d19060048089115a0bcc2c0cde110bd0b9e0ad81670d1e0024317862711da20dc17388a901120bcc6f0885a85cf0024173854785de022a173c40b1219097624784b082cf38140b3420b881624420b3c0b30d1e056c105840b02ce18bc488420b8012022c17e808c82cf102c46640b38d1e00240b3858102b61a3c0b3820b04ba11ac256847908fa02cc1738e0510310b9e0ad868f02ce082c12e84ad08fa11ac23c80b31c0a1ff43d480470a8e224417e82e70f9622c42cec1471bd9151e00482731bc2022417f884288bb0bdc04440b38b86011400082bb0ffa1ee449487550126052c3c380b300da198c020864908161b846cf891884bb17b42e68dc10c46187c1858327065a0cac2aa87fd105e1ee404982c10b86011c22e85b90c22151c12e859d1182220413481ab0466084c65e81151a85167643588431c0e37843e582fd112111762e188c11102252c13481ab0b42202a105c5ed0b9a002410584af095a187c6f28e0111b908fe1288200841717b411f820b0b3a16842d1845d0c2214f448b840b11fd117645d85ed0b9a011c254845d08b6188c46887b10fea1f44193814b1bda22da105c0090416160622e845b0115082e11f88bb0bda17342e1858106160c9c19586690c3e11ac23c86410f32206440a880f0fca0b043b1826902961f5c33b86a702320a3c1058cea8c8317b42e685810cd2187c23c832b064e0c2c11f88bb0b860afc32085d90e5a192435386450f2e1e843d981ab012e0a3a322c5ed0b9a187c23c88bb0ec61912334c61d0961191615f832b061622ec2e180450bb21cb439b86490c8a1a9c335828f035621ac3f5814b016600bc03687668c8309a445887a70fe2052c5bc4581847e22ec2f685cd0b861e9431086230aaa15742b1846b08f2160416087630c821c1413382690f1e22c443387f10b7a08cc0a586110aea2dfa320c819102a203c3f2882b04d20c340a58265835e253211fc8bb0bda17342e180450646370470487a50c4211ac25484790aaa15742c082c10ec619a411f8815101e20ac1348315035e0a3c35586410d26084411680710ebd08fe2e68dc108f2382419187a508d618842ae85810ec60b042aa870504ca099c11f82c30f1d1c162e1870510fa22fc0d5831510151c162e181ad0bb21cb432486a70dc21c1414784e50b060fac45c83170fed1e3e2e18863111e06ac18a826910151abe3a6872c8cd316742d085a50c220bc429e889a8b03170c3cc87970f421e9c3d982bf03560c541348097051e1a9c35786490c8a1cb437485d90b020faa0b3c1670cd11db62e187b48eab0114017806d0f0d19a60ad866912c618d447246698d1e056c3b6875511aa20dc3df892f11da0afc11a88030cd237ec3c7824b11120c3c47d466992b224bc3344803828a052c45d880292b301140d481ad0356256444488e18aba0cac11548d58d1e056c2e180450c6a167c40c87a9057e176439b86450cd62354470822d045e37dc43548d5808a00bc3b888cd07fe01b446a814512ab025405748e1857e170c2ec87350c861a2c6d581d3035a255427888e09b570afc2e18df48edb056c3b6878f0c6a1dc2482c7230d1520ce02282411bed1db6022825100e220cc0374755908618d442d416786461a3c0b387550f0e1a3c19181670eaa38243b34755808a05e43aa8dd911011d560228247068e0a5411141678d1e056c3aa876d040624140bc8045081601c412c8166920b1a3c0bc804500020104035825912091db619187a50582170c3c7876d0b3e179418a82d10fae1aca45dc047008a11f409d423f8b9a002400086210c46073c6fe847d047d1e96023879d84da17d416c47559bc60c8c34787b91c121e8445d879d0f3208bc3d282590ea9336661a8c5b01d6308a3d2c79d0f32011c022800b068e0b0c6d5819f0f4a1e5c0c78c9519b2042c6594de380120bb4463c2f3011122ee0bc875490170a3c35387d78c921ed639685d88ec7025404987f68d1f056c3478763104a1ed442682bf0fae383c40586fd113e382443b81ab1286167c37e85c305da0b746f188bb04ce0c546d6827a901700246f88def01111f5e706894705ea37e23b1c68f02b618cc31687d710161d8c70582f510bd202e41b82f510151d8e3eb815b0c661a3c2e182bf0ec6216c44f87bf049e382444481ab125e37ec6ff80b10cc61924353828f062a0b744634dff84ce0bb46f14dfb808a00bc037878e925f0254049892f11ee200a3b1c7d70d1e1d8c17a88528ec71f5c19185cd0bda18846ff815b0ba61d8c2108de58b7623762b986108ec71f5c19185cd0bda18843478dff008a00046f288dd0b760fe4308804105ea15d403787629bcb0c8c2e6826b0586073a46ec00901191f5e0ad86390d1e002437e884305fe37c4044468f82b61a3c6fc87d7114723c431c89468faf056c34786fd1bfe17b425988250f6a236449e8235057e170c6f088970b7a184417382fd0a7a22ec3eb8935061a05342d08dfa8e631ccc39844b382b61bf40f7863911ca20642598de1112112ce15f85ed0b9a170c1c4838104d6)) (q (ReplayFast.packedGroup 6 0x166a06dc43101b5115e2158456817b033405e486789ae06823a9c3db0ea5218e0f2803a8147027c051801490bf195c02746738ce61974027485b8bf614da3d2c00300791d4e1b283548e9b17ec29a44d1830e13423a0c7010e0d1cfe07983d28e7712b4243473984060182395c0f30e551cce337843101b10f4e03b80de81870e3c1e940b7816e030c15544d189a213a421c46938d2617fa395c07701151ca60f280408e4f08244294723801e022238dc39507650f1e0a383c68e2f0ea43d246fb8b8e1c5a363c5c71b1d139e2e384e689cb171c27243eb8b920faa35fc5c91b3d175e2e185d68bb3170c2ec46178b8a185a30cc5c50c3109de133827684fb099c13e46bd8d8e1af2346c6c70d191aae39986aa8cc31afc330436f8e760dba341c73b0d051ba637d86e88dbf1bec36f46758df619d2381c7230e051c063a08726886b1d0421a46f78e821cfa376c7410e011ad63a086b48cef1d3433b46d18dee1d4a366c72b0d991ab639c86ac8d9f1ce438d45878e52161a21ac6ed08690dbe368836e8d5b1b3c1b7428f8d5a0a3a355c6ab051d1aa6354828e90a70e84028475f86921d7a114c5cd045121362e68dc081c3011c07040dd808e0372071c04701c5039602380e480b3011402c4843808a3662030c04500c1187e2e6861e90770aec4fc42d984da0b62310c5cd0c41037e02380de877f0d2c1df435586920d52312c5cd0c4913be2e78d94897b173c277443b8b5e364221cc34d09790d6e1a4835a86b30d241ac418b84de062a02fc04500bd016e022805a87eb17441fa405d875a0172093c349024d0f862e18b04867f10ec21c417f871e0f8203dc067008a0474588817f000601ec19f834500b220de10a82aa8e431bdc3904833899e13642cd43d386920f4c1ad482580d20da4412482f804a20ba130c33f04360982417c027055520ae28f855a904b033c0f4804290330a3c2c38daf0d5120560f182aa80bb0114015821f00b9203e1658088825b04b415544398872166a401c36900791ff60f582aa8d630a3c36386b08ce31cec33847f583ca069a34ec349071e0d9c34e464f8e76193a1abc34906ad1e3e023878e8fe3236c479862d11d51fae2f986228fcb008c01d47d7901a2114119883e8f97128c22c47bf852a08923dcc4dd03451c2639987088e4f1c9c2c347b581360ca409c47b3800a068233dc6fb0cf51ec622b86f10da91c4e389873b0da91b9639986e48f5306cc11244ab886e12aa340c6bf0d011e9e296852b0b351b766e986dc8f4b1874245471f869a166a32ac6bf0ca919fe38f867e8de31cec37847a1804601ca3ccc04700ee2c423cbc0450046018c02d478f80ee110c06f477f8ba2173424245658aee15aa068c395072e0e64248837506e21e3c3bf849f094235d46c18bbb1b022ee467a81290916121c30e83f10aca00ac15580d1068203fc0be456597722eec1bc837100c2087c2b28563055603441b185df084e0d4c289477f8f1e0e541cb837906e21dfc6b98d75094a33bc63681290f32016c03187968f33008c3cbc01718091e3e1ca839b194e32ac1c7849f19511e1e437808a8eff0e3c1ca8d568ce71c7c3394775818a1dc61ed808a8ecf09c413780148d331bdc34c40c783d6031c0204127871e1a72091c123024e0aaa38bc1ad1b1d123637b8716891312341be84888ec717341938d9a8c471734311475f86ca0d623aac0c502f91d2e1c4837907ae119a255c4ab08c91c1632a86bf0db5192e395864a8dfb1964370c73b0e250e06286842481330e241c0809906461212364c403091d1b160c78d0685a709a406b82d28d6709a416946af8e9a1d2a353c433022a0362352c2a3068d1a7e39d86c88d3b0f4c1aa46938d8a1b1c3a4468f819200f2345c7330d3d19b63a686b28bb7170c2ed466b812e1922334c25700e1191e2de808e8c7f0024062808a84f718fc13d4643899a166a2c0cddd0c8115fe6ea86408967033c01e41cf84ce073a1e3c269062e035c1e341cf8b4a073a1e3c5c30582024c3234279819e05f2105c3c70b35073e2e182b51bbd056e00480c5011102ce195856a8017105404440018002056c10580b30016190c31c881911ca0e241bc81cf11220bf46f884b307ae11820e7c2bf0b86099c2d28de10bb2210c39785430c7e1a7413c818d040209443b840b382b6190c3168001016620bc4b385cd064617b43d2862111820bd4178857f10a502ce0ad86430cd6000410580b3039e0bc4316883b115a0bd42c046498b86168c6cf85d90d5e1b820e7c2f705960e241bc85cd11d20c8c2f683fd11ee18841a381cf08c215d430846438002082c0ad86430c92000417886428c93209444b82f51bc22132321c15b0416209415f80010166170c00588d90bda24f432486690cda176439a86430d16072c0c6868f112e37844268543040209443bd468f87120de42de8081010a37c423081910c2214f449a466d8b46169448a8085112d19ae06280b28cd308cc11a887710662132324c045035206b40d5893911c221da323c117051e36fc33c400b9bf2228a000c0b3018a02cc0ad820b0c9202ec37e889f1c1a0c8c3d28e090b9a379c15f82cb0b86002c0008347045a093c12c866d061209ac04282ab0c8e06a40e184f10bb21cd4321868b039606443bf464982b6082c6f441cf8b9a0e241c0858b0b1a) (q (ReplayFast.packedGroup 6 0x110c71245338a660e5a367c6cf0e21238621e88e09ca301140118766922f00a448b4e4f886203b422c4e4d86ea0e1c2a74837805620da29dc3930a9614ec2a847e581821f92725c029026a0fc403a80bb01513416249849f1a0938b61b88e2c8d5b10cc3564e498af20a320f0c4a103c1126e138826d01c5078624d84a51b1900ee0f0803a9c8f01dc07c8283011d111622384449c8b0dd4721c3870aa1390636a8df286d70dac22c4e3f875604a402f4e3d8026067a71dc3ab00c109fe13f81a69c730dc41bf855090ef048c43b4e378ba20294155439d873a1b4a71ac283034d23661b188d88ce703ac3394e2185ce388270cc5b11c3137c61ca894a980b0acc6024b7987322de22bac1fb0ae91f4607387d0995716842ec42638af2098a1afc3a106bd185e18c8616994f16946f84609856a32aa295c319194d10fe21f860889a314ac2684e2d86fe153a3efc3930fbd15d61c981e90af2135c2ba81a1030a22b60c383691c5903ee07d88ac9c670cd411c4e3183ca010a140c0cb050138be060872a816702cc2b3479981f61e6216ac39506bd047e07a82d5023e0372716c4bd0a2d034e069804091530324454470592961c147034db386ce36ca715c7310d6d11de03f8014872f0e5c23b4e298856116238fc34b0e3d0e76215839d0d590486221812086b70e441ad4e27873625344a5447789360ec21d2c111074a125c21584769c4b01dc07248ed8736252a2b7c42b11d915a62b7837f0ad1388e03b80dc9c4318943b18323060d387e2f285fe9c3b16bc3204e1b88de02d270cc44f0785175e15f85d68bb70afc2ed4e178bd20b426e3cdc70e7938563368dc49c270a0c0d24e118356072a707c5ab0c811ed602380450f6938360ee81a09287179435949218656189248ac5d70bfe1bde37b872e8df30e9c37c47f78db20ed230bc5e90c2d1f463e8894308a624523efc60f0a9d1f463e8844f08a224823e8c7d1089a1f7a3bdc46d08e21fda330c77d0ef6005223bc66108ed0b3e16782aa915324d44544e0b9b021b4a703c0ef00953816248848a9c0308dc15b82388c1b18342cd46978d2e08da6ffc3850ae11be637c80509bfb0e1400a495992b20eba6fdc10f009d37e606480429ae70c8c1d586248e4308746b946f98cbe1c842ad46618df219840274df58506067a099c0f9026537ce2498397076903461d980d1076d2c161ba8b049be30ad413e4def835a12d42734565875a08742b24ded87320ed26c0c3a11b0137a621880eb01b114ce38985329b031b2c32b835d009e0f946c0453b87260e1c29d8466851b135c2a540b5812e1afa056c0b5051a02b26f3c0c9084d37960e58de39be617621e1c3b90785377e32786d5076d37660d68819896a2062468c09711a137562ec86ed0e5d374e1cc83b29b830e841ae4dbf820a02426dac5a30bad116e22d85bb0c2136be23e832d0c4936ae2e182c101261aaa09fc26b04e204fa6cfc39b00a1366e36983b28d4f19bc3534d99899a0cfa050c0a100293656336873c9b27173c2e685669b2320bc0204d8f86aa13826c1c51f07321ab242fc85f0c993606083848688d310ac1cb836e88c7118c1ba84689aeb03a40fa804a85030a040444d73875a36f26a1c5010341154e2d085d48a97152c1bb8552837300543b381b9055533d600281a499df0d241c7838c997b17b43084cab8b4a1762653c5e90d6531b62d484530bfd0ce6195856304510c4e31583130671302e2ae8624980b024c0574bbb87360ecc4b18050977314942a74b7f8bda188a49ec93d0e352de624f83ae8e130efc44d45838e121b94272858307d51b5e36b871a8e831d0437d4b11920a1a820c0c0670252060203dc0f700f52c161c3854c93f3072c6c986ed0d0d0486079812107a5098e0ef81fb04c5135626a886a92e30eac094805a92cf1284085839b129a0ec24b1c6610db5256635686d2929b217c369494b89420ec249ec6cd0dad24e6218836e8d2f195c34b493580060102497c44302811e3e292856c826704cc3c7492986fa015c1e948038192200a48cc3631181084e18a8212922f04d402d491188820e32486c3a1009d22fe1b188be91ff0d8c09348fb83ca068a47bc3a71b690a9e15382248deb17d419386208cff044424b867e88af115c45886610de923c628f8532885f10bc35947fd83b61ff2069c0d3017e0aaa476c3a30d5920de02d88371b7923a610f8221055523961e7889a826f04d409b82aa906f0ca441b4457892e115a470c0fb00ee038a46ec3ab071923661aa8357099e0f2246ac10d08660362098c02900560aaa096c131025923461dc83eb0786059c37148cd87221d4a460c391117f0f6c1aa46738862042c33980d8917700140d141d197fe1a140e848b98ada13c42b848b7819602ec155467f9162054c32ec67f0cb922c61d28111009d22b603b88a987ae0324045460987da0efa1f1c3930c120f8c23348919122166a451c49508a9227e04485c101151e5e03183ad00ba048c3cb489b8a52149c2cd489786920e441c64889874a2222448c079077d223e00781a0888b11142cd45758a4a07ec2ba4889822a013a259c06300460d9c25948818cb2193c025435b89be0d6a321c4d30c8521f61b8837f0a9921de02d8029055521be1b183568aeb15d42a6486b8a4a15cc2a643d98a52149c1e4c3c907b2) (ReplayFast.packedGroup 6 0x1936497871b0c99192e5cb84df808a3ac21dbc6d30cae367a1b5c031045a0a6c148826d04d60d1c1db84df0c9e1b5432886f3125e2dec2fc860f0fea0dac5d044df925e137c5bd8031045a012c00e875b01ce03a4765864b03fe2d9a1dbc30501ce2eac26f892f0096193c36a83b716f51fd61da894b094a2f1a3d0c3ad0f42210a3adc92f09be1d6c01847a18f42017a3adc22d009600740738b7703fe192a26fc29d05360a4414f8e95006207c45c384df003e2e5a26fc1ff09bd126e0ff84d70fe9013e5ae8b7b073609b413883b30da6195c458804f165e126a325c29b052209b413583470601126e027810b16d100c65ca803116f62ca45ae839b125e126c085894d10be07bc14d829f01aa04e400f88ed003a1d6c3258b890d3a2e3a3adc29d053e01b4016875a90bf24bc24d80e900960e6c085885e8eb71d743ad87668c9b005c593449b925e2dac326801709362c62326c92f16d62db424dc39b0936039c025864d0c9e195c36a8b47009d2dae4978017174a07bc0fb8b1f0c962e1a5a3c8b1020e2dac4a58b4696db00745b381f90c952dae13682711d012cbe08380e508862e8a596c6570da6252a594cb7b00622e5414e829b05220a7c5948e9516ba03a40858b2d165e07bc025864d0cae24345cd4b2f8c9600745c34b2d802e2c7a594cb7b00622ca2497c29b05220a7c14e8e9489370a6c14f826d04e20374497849a965309b459488e116d12ca65968b6d16ba2cbc5b58b29119a2ec25b5c39b11da03bc36a86d30c9e195c025801d03de22c4027810716d62e4426fc26f04d6137c0d24b9184da2d9c7128b90965f0e6c1368b2e96db09b45d9839b003e2cbe5978b4b11da1b4c32b88b1009e2d440838e24965b2cb45b6801716952db61368e27002e2db2596c01716592ece00f8b2c96db2cbc08381111c4a2d425b5c26d04e2041c085811116d63b345d94b4784da09c45b68ecd177d1ee6137826b0f71192e0ee8e3e80632e5476d8ed1168e005c137826b04e20f6c04680ab0c9600c400c81c50f722cda5a3c017168d3b6e5ca80651db22c8c00b8b429db30a7414d8291053e3b5e00f8e949dab2c7c769c29d05360a4414f80171d293b460328b1e9d9f12c420f4eb180463ac2766c44301c93b2e07e843c9d93032473e428985120b4221ec43d09353b1e04582c7011d3af625884269cc701dc16b8e629b13362c24b8d8897cf01946008be7002e300461a4eb7986a3ace00f8ce2854f0a9c3694e8f897e3b02600cec71d7a3adc03288ff1d663a3c48c8c009d1f374c36a864f1d9207dc7478be89d93381c00e8e8f17d93b1e75e806517ee007c7594d9989a63662762cbd700422f4275bceb71d7b005c75e8e8f003230fa761c4dd1d830f6c75fc36306b13af600d801718a933260748cc89d3b0df4233486f89be0e444374e8f83be137474746d783be3a72325c64b0dad3aee26e80c29d7301dc7314eb780ca2fea75ac2bf03953ace0328bd29137226c6014eb186921d9a347c3650d1d3abe6848ead83ee3152755c8410326214248bc3ab122d3a5659f8b3d055533562c8818a998703a466a44218ba21082306c0e901de330a303c6070c1916262e585cf0b12164474a4ea989463612442c58f11090f3e07f8283060101e61e7807901152dde5bb80ef171d3a9e49780e287630e541d8489188361472353c0ed0d4d180e1c983e308ce180c4484ea5842e15aa751c38708cd3a8603b80f301113a7e0768cac9bd3042c6f448a986d222a2689c7b31a253a7626b8e8e9807183c1c9855097fb2ff424f8c029d3703b4668498581fe261229dc60f0a753a16088890c9bf30c8c2b6421b86d237e210bc217043539f61388e8487a703e41e94e798b9e172c28d4e3f84d609bc0cf406580ca200a6f2cdf5000a344a10dc21b055521de1358e7c843300ac72b4181802e300a033c0671c7e086425681291cf225c401583ab03010d1615f8de4830302dc43b834503013a6636c8dd296eb07dc68a4b7396e62dd41554e978bf639a274ac4e10a313a4e4128be8902b20546e9472385061c8a748c36d08a91c8e3918df49d1f07e471a4e8d888a03921eac51d0a3612dc270420b87aa082a3e5c0ef0bf61f2a729c2831ca53a2e27185189c53125c714403b8046018c01d87969d1312bc1eb84629ceb03141eb8e749d0f0b042ec4e8584d60232741c31505a13a0621e80e491ab03a446a4e7f8b7213821b5c4a101de0daa73ec2c30555399600f8e64876f12941db4d1381921ca2356c1f11a250e8e1d186ac9cf70eac09480609cf317442e684889cef1ff405e80429ceb040404540cd81fe0a0c048403b819a00ea71bc1db06d21ff471b8e738b961092738c0631005218e0318023019e218a737c31f044939b628f839f06dd10fe191862487970f2c21f4e5b87ae396a735c3ed0b3510fe03c843e8873061c21c4e698a3e14d21a8c4bf06a1399e0108c3e9ccb399400d8bd28edb257c3b64d8385f2068a394c3690e510a9e2188d8285470a8c15340b9817201d40454e658042398461f4e6381f2038a730c1e50046397e1b48dd081a70da40694e5d817201d40544e5b850636fa72cc335093a055a702c431129620566c186d28e3b075c40a455b8a3e1b5438e8ded0ab6184c70248038046200a72bc4ed1b85395635a86a89ca701dc07c80889c4b)))) (q (q (ReplayFast.packedGroup 6 0x113c5084b138c6618a45644a0b962632140f98c48888b111475c4997932e282a5e0c44f154d2dc64d6899f1356167c70f4aab871637f21c4c38907060052061c0c901851dfe3bf851c94bf0a0c4ff8877067635124c0c6ad1a891d2e1a6826b10ee20bc0c4801489d30de41c4846681870bc4177859902ee103c5ab800505b60b1c135841900fe0a0c143841b080626040618347054a0c8c3a5851d0a3213a42bd474b867e291a061c26b058e16640bb82f105de103c20c807f0506030c20d84030e9612a416d8981050e2d5c002833b0a3a14642c48c0b10ee27fc2758383148d26061d8833b04aa1dfe0db851287630ec41a3459985de0bc4042846283ab07540c24005819200120c5c283031611da019c07100660182002ccc914860bc41768e4505de0b6c002817702e6057419e80e11bb621dc2e585d108e22dc45e5806b9302264a002c2f105da152c17780850506297c555800500d6263c10ac25900e501ae6648a4305e20bb40358cd510ed01ae7228e3904290016002808505da297c6648a4305e2391471c806b042b0c84364406b858e0bc4176854b0af2293a002caab05b60bc41768e451d72021452f82831992290c71c82ef000a21dc2e88b8516de2d343bf80e91b0608545e04005800a38e4190831f067601846ed818b00d616641fa84711ac92aae16382f105da332470b8dff1c7211dc555834700e60c8418f8a4c8d931b242584aab85da0bc45554cc985e20bb46f18aab8af2152a41bc2a9106d273e6648cf2936b00ac6f3498f939e2aaa4c0c98f136a035c4c08633131126d64de86331369263e4c786331329264e4c389bb01ae264a712c9810c66261a70bc379071615426f3c2a10552379a669ccff190603a46694dff86e60e142a84de7808a06e46de4de3858e0a8406283469bb738e44c68e430915293e0bb834694930b1c1a34a3d949e28f42268a489b9b0de41b981b09b770e2c1c281b085a70c5c1694da3806e368a6d9c37b1bfd368e0b980729b3f1cc42ed4bbf92fe168c4c34b078b4616a452b4aff8d5e185a57dc2bf0ff12a1e1178bc694ff0afc6da4a71950e29c45508bbf156d27661908e2293af0dc474e49d593aa113c2288afe93ab2bec2298b06939f039c4e789d4932f29fc2298a82931b0dc41ba848a88e3275c238899708da2632238c46f08e227626c1c15d064204f20dec31f037a21da56ec15d15b93416529862714a930ee3198a52830b06140d0446186e60e0c2304bc783560d125dfc1ab1d6a0afc2d18de2976b2f9c61d4bb38b96173c28c4ae19c46038c0ae8ae115b92d5e1bb8ea2947311d405a49d793c2275c23a898e9467135c28e4a31946228e42268a3295c30df441b47098a9e39343844add8642280a12ec355024e0dc41ba825c949b017c0164a47877e17dc2cd4a438b9a0c8c43b4a038272037675380dc93ff06ec0e08476939f114c22889ce93fb2f9c5ab4215842a27f45218475149927f6238846f148d08564ff89fd08da280a02cc02b042a0162558c02b08ed2aae4ea8981089a25fa4eac98913aa113c4ef4a17857e19220daca191442113450b41b1836a06c2530c6b51b891a4635a86908653158c11242cf81662dfa04ec3ad0046017401e803f0652027416741b18362005252fc1050a75251e0f2821a92670f6c6f34141808a0eb46dd409f8ec60cb409d81410fd6027c07149258976062a2c9c58b0b261382488c09b0c9b11f409e43b185420a4c0f64101921a258c1d840b98cda2e6a03cc3d7020212bc05c807907ea193246cc34912222362296c3770a59201e11088428ff306ac1178dcc858b09ac16282aa8ef71dec4a3892508ea1fe23bdc77b126611bc40346978d2e2aac530847515751a5e34b8a5f08da29a234bc46f08e22ac210cc21915ba1a5c5704adf9162258c1cb42198c262b7a0ebc1d704312ec60eb8e56974712846824b1f8b622c7a5cdc3191c2d2e460808e88971f009472e47e580c61f925c3c1fb1c912dde26e81e506b2069c042804096db01a46d94b2d872a2cb43934b6b89ba1d7a395c0c507b61caa5b4c375090d194e32986d48a5b14b446c47f7891a1fda37ec8f10dfa1c9a356c1f50d592d9e6c181a096bb158c1958620968f16e46ed84e0962707c40fa8d30848b09143d44adf95ba2b7c34bc62f0d2d2b7e3138ade8d2f18d458940518d2e01423fac0ef08ad111e2238e628307060c08087f505e23a2244bc3a90ad5194e3388de88ca3195c47b43d987b2225a1b6c1f51c0e194c328848d0de61d341b687ca965f368c7034b2b804638ea594c10b12192c9e32080f10cea1a8a58fc2b304f91d062e384b50e812c66716856c929b2954528862d1495027604d809d00b50ca66de832900b524f649e82d491f7007c42f8b968c9709bc29780310b2e1634136826b0686192c0fc81030c220c0a476c01d003e2e5c5c3885f83be1ee23fac101018a1fd21b5c67101b109be1b5826f172d1fd61eb8090887b07ec0ef84d7034d09be137801b163d03de07b843c84df2e94137801f00422cda137c26f04d6135c47d475b819e19361b4841e8c9709b4135834303f20c0226ac04b01ce36e21b5c9191749013e1c884d480630dac018804f1cca2ed426f8ed3165500c60278e650c9600c449781f5009e399413582710c9a1b54327804b002e039c59183db011d) (ReplayFast.packedGroup 6 0x12ec23b802b03da265c11784cd1a89017e16380c500ae375c178808501321024064828300fe001420e85bf0b960b6c135837f031221dc19081bd00bd06266f18057800a107420482f10a3a021402c87d105da026413585bf0b96140403f82831122031416d833b0a1221dc12f802b106e11dc02b8189088a360c1e5859b0882121430d8471176a03ac5f38c2e88e303bc74f40598a3a09ac17882ed000a16fc2e58501010a01fc141840911220314177846305b60b1c238832115ba21dc02280590056015c23b8189088a360c1e5859b088212146eb861b17ce321c6618d008913273c63744718132147413582f105da00142df85cb0a02021403f82830812224406480c505de118c20e82db058e388c244837106f20dd42438d65037a11c45218dd70362097a244c2ef05e2118c2df85010b960bb4135870906aa13cc2708593097206e43bd8cd309120c8c44b86208ef711ac4268696837328f462d40998a3a09ac17882ed000a16fc2e58501010a01fc1418409112203141778463083a0b1c18f81b9008e0de404c87d10f6a334c38483550ef6164c311451d800a0bbc20e851c837b01b441b807283730c7c0de81b891230d241a683730e12138241bc5bf0a02172c17682f10676091c12984f310ee00ac03081c306e238b40c48d8e80b32b740158321081203142e5837d00b2360c6eb83ab090a0e0c6f3451d8a0228da276ca3f14961134529444f8a4a2c621a2c5f31b6d00160428004842b18cc4d340c3889e28c201bc32106461b22002c837018600dc14182ef05e20b1c01a8005042a2752002c2c7106e0a0c01a80c3006e0d641a282ed05de0bc40028c4312fa08560b9841b0192085428e4005800a0d14141803706b220dc0b989a1058e00d406184ed122a26dc12c8890922b131417682ef05e206d42988c5109462bb2276c00505060d1401b8359122a13b24bec1b50322265a276c2c7106e0a0c01a8173068a00dc00289b70676096443b851709da03246478be700d920de061803706b20a0c03f8345000a0bb417782db05e20b1c13589a5130624541be8837139625f429880eb1859260e17780c305e2260c4e8845313c926964d282ef018600dc1ac8283068a001417889a1146a2b942298af0934b0bbc06182f102ee263a4d0cc39186e1314619491596aa2cec2628b4486fb388c75c8add025a0df41c189b481870d140618005190a2454141803701860bb46878a811531245601b835905060d140618005190a31bc2628c488e9735140f98c3e889f1d2c229844f15d91d2e573845115c51756586844f160516262ea855381721cb2236c5a908a6179415f862712290d161a282c7050611b401ac173006a094c1d8446d806e0d1423682c704d6154c01b8359050601fc4d0834502e611b4061800505da0bbc16d82f1058e26944d48589050e0bbc16d826b00e601c44db8045139e388c22283210e9526a60da80ed01de05cc4d489b79cca01c24d4ccaf13b2293a4d2ca1f1436285450285a1057e17646eb872d0172288a4d0c34508da00dc00282c70506260413585528eff07dc6874553867609643bf4345806e001417682ef05e2154c0bb8345106e0a0c1ac897d01de33a40fb801f19b520de4d6897908a6268a1a2c037068917fe39785d88aa711b417682ef05b60bc42ff81b5135626a44d689a70c66154c5b845ff85de0bc44c785fe8aa71bdc2a945ff88da00dc16d82f1138a272c2ff853113c627444db86330513167c2f28e1f0e861cf4398866d051236d22ffc0c3000a359a275c5e505a6365470f446d85e20bbc01b841b08da263c1a2c2ed1342030c0028d6703ee0d12236c0370812106c2db85cb0186001417682ef05b60bc4135817300fe0a0c236833b04a6096443b851709da13ac0dd81c115560e245238e21013227fc1bd848715ba212451e89d5132e2f9c0c88b751a6d11b60b982830812106c061800505da0bbc16d82f114920c841918e23091226040da869719a606d450c8a21144618a46c6437f86fa0dfc5234037883a0bbc1788419006e263c236405985522b8428a805888db269401b840708320d141a182c700fe0bb4177833b0186001416d82f104d617fc521887708da2f0c0fb8b4c8bff0aa457085151506282462d451595ba04f41d58836868b0a0c0618d0e806f26941a1822d0832030c00282ed006e094c12c824705060d14545851519be34cc53884a51a51145617882db05da106420385ff154613141b185151ae235dc271893c954700646064a8b81860a0c6878a810506030c0028a3d19092a060fb8c5a868b0d0c12c8253067608b417882ef13aa0bb40da899703220a0c0028a8110ee2a2c1a28d39094633821a2c1a9032214c458785a106892a2e5458aa1802e2fa2545cc63189a17ec5844a81963a005c59d49a59b460bc416d82ed0832101c177898f1bc6290c2368a81018600141418a0a88db26944d6899f134e2c4c5b889af0e7a11b457f4a83934a26b44cf89ab12f2268c4d3898b0bca18cc6368dc71c351d1e3a38ad5089e2b4a3a3c45308a22b422ffcabf15462a2c55e8ab3155a17942d183c30c6617fc36f874695030bc420c80c3000a0bb417782831a8235140da4a3d9a1e28260fb8d6693ab275451e41b5836a28245e08ab89413114c2288aa0932f2a044cb8451089a2822540ca811506)) (q (ReplayFast.packedGroup 6 0x6dc121840305b610642828037005a103c2df8a4310ee15a42c884e104ba04e401a89fc806f238405c84b0805b0014024850505da0b6c1788e4d1d720bc417782ed02ee103c00280490a0a118c7268e2d00fe00b46e6803710ee032401a8b3e80af03545c24035802e2c82016c2f105de0bb40bb840f058e0014024819d0a0a118c7268e2d00fe00d4248832f0156153c5dc803707160e1425c8dbb068e03240c5887704862934016810700ae2df404c805f01ab30045e2409998022dca02fc1550e6619f202bc057169a0624598405788e218345c2404980ae0b1c1788177081e0704075851d00920a0c03f82db000a14e42df826b00be0d1c6eb82a10642249426684030192291c1bf8a4d0711017e0e085790091015e1638177081e07041418005009214fc2df82a50b220d1c20c83550375012617782c702ee0704141807f0092026402f82db04d60354275805681ab0b1c20c817703820a9415481bd068d02e62218eb880930b1c0bb81c101d603540dc82bf0132017c20780050b7e0bbc16d82f116ae275c14188e10a3a106425481271b0613842c984b7109a15c40248c63017226f44f9899501ae0c5205cc59f0c4e17644d980b9137d06e60dc81c0862b30c46158615185d070620c828302ee103c00285bf058e39e40e0834706420c8c23684b7062a1384201825c862b0014163817705e20bb473c81c1068e0c7c23684b706460a8422784bc83830b6c177807f045a09ac17882ed000a16fc20782830676100c0e08add008a21dc44883148383017c0bb840f03820d241aa825d06f21734236839114bd0706141807f081e00ac00285bf05da0bc413583d5038239e438441c185da0bc47268e2d05de00142df802b02ee103c14181c106f20dcc3648a43062b27fc23641c196ae049c3ef83d48373147420c899a80af015c0dc41bd8676100c1778177081e0a0c03f809900be00142df82db148621dc2c8857703760d5412e88c106ea2b7475c89fd08e206e20ddc57909c1035606a802b150a14744ce40d5800a035427880d5037a026402f840f062a21dc0e081bb000a12dc01585bf05da0bbc178807f05062aac29589ff06f213a44b5891d0a9e114c0dc452b86920dcc2a784e0862b0c8c1908419000a03540de8177081e0bb417782db05e2100c25b85bf04d601fc141825d06fe138472686030d91035620c80d50132017c207802b000a0b6c17885530506146c28e852b13a626c44f389ef137616a40d584530bca0c546e586b90d7a1a543a482110c0215542ac852f0efe27c409383230b2618822a9c0d508da06f402f817700560bbc16d82c704d601fc275851d0aa60cec43b85151326308a2a9c52b068e0c844c98c248a5708bc4d8451d84b203240bb807289d7388c1be832104b20d1a236c02b0a35118e5ab87de837b05dc01582c70b9e0a941a381bd0832096428d41bd858e05dc15283470b9a173c06a802b05da097c2bb89b113ce27c42ac8ba881ab0b1c0bb844101d600ac4f4409981320354177802b058e05dc220898681ab0bbc1638177013203ac50682f105de05dc163809901d6294c15f82f105de00ac0bb840f058e0c7c1a380eb05b6035420181bd10ae11ac51f8a450cd6280206ac0d51a0a175c513872f14aa0c64530409985de026420c8a248133017c207802b05de0b6c17882c701310c2e3368dca81ab2c1c2cf8a40813302644bb8989177e261c06a897a813305dc04c834706160c8c236822f141e28445038a1308c6167c2c4446d9a8e118c52b8a29141e372c0d586b90d2a083c026807088c7118c50886271425118e2318a2b14822964583855308ed118e2cf8627145a035623b80b99c56372a04cc25914a2294c50680d508ee1cb43368dcb144d017e01582ed05de0b6c17882c700be25e404c8259143902660bb8a05142a288450f83470646288c31380b90131110618f8247068d03ae18f8249068d017e207802b05da0b6c17882c700be2b0c53a8ac7154e2a444d685a302ee09641a38dd706422b2c53385e909d5017e01582ed01d6017c560844108062aba220c02b05da0b1c16d8a8f0bca118c0bb846d064211041a3446d9592299416986b70dca28e2231c1771bae110612c89aa80bf03ac0bb82ed05b60b1c02f8a8d14da11045498dd704b2267a220c6270bc6118a02fc0eb0b52114c17682db058e17942368a730a3a29dc313844118da1cf433686af00bd14760bb8dd704b22662236c5e50b5211b4275c2d30d6e1cc423bc2bf0bb111b617682c709d611b423b44eb82ee0bb41638323037a0d1c5318259131511de0bb8ac514d20c841a38259135d118e2318c6c81d705dc207802b05da0b6c5378aa515120afc2f284eb1552189c23b851d0a5603ac0768c3c8a3b367c35b44eb881e0b6c1768a8904d200ac55285c31486100c0de81a9153e297418b82d3012e395223bc40f05b60bb4544802b154a167c70f84639b3e1d0a220ca6d09d6296a0dec32308fa188c2238d82836b11f4258418981d603b459940d58b46167c58040998e5a176a02fc52b0c2e03542358d828057106c015405998b635040f88d0e805701fc04282ef05b6031428e805900562b7471182ef05e2118c02bc47119b100ae17880850a3a026402c87470fa20bbc17681b504d600142df85cb0a0201fc141840911220324163805700be) (q (ReplayFast.packedGroup 6 0x2b3c18f823d068d02ee13b82b3017627ec16683b114fa0af457b850109ee093c5798af5068e0b74176832115b22b5c53582691c3a0dac34d4277876209da121c31f04860d1a13bc2cd05662a7405d89fb14fa0af457b850101d613dc5798acf15ea06443fc8277096a1a1c57c86ed0b4e14c426442e18b56063c170827c84ef0af41788ad7031e09dc170cb1107190ace1ec80bb13f627340b08a6b02da28ec0a2809305e20b8456b8ad9056602bc33186650cda37241cf43d9817627ec4e6816114d6024c0bc8aef02da28ec0a28af908a20f4456b82db15b20f5618b812781ae049a1e8c2b30b5615fa05dc3d115ae02ec00043d1876229f4158841b15de10542048ae915d616c432086a30dbe38641e18a3b089a0bdc57c43b18a1a2bda1cfc6410afa0b4a1c6c22f1c21070e15b84b5035a064c2d7827d0d361a844af8703120a1bec27384c9039606e428f839f046a20ac367853482630d940204127928603c433a86ba80a70964191835b00a6056c093847f0be618842ae802d0b9a0e241a08b5d02620bcc0bc82ed00de02244178b8f001e0aac1c681c287230e9c70a869a871b143c1c0415b82b638241be415b84b20e24029834102b601bc098c3230b9a00b409885611ae5056e1c4832304b20bb4179805307220d6c19183410b9a00b441782f30e52056c2a2820082b71ca4176815b0ae608020adc3230b9a00b421f86210be20ec4240815b071906ee06b81ba879b1ff41b48d90826304c403043b1971e1ff472f43af8cce02ba1d3c2b31c1d0df617682f307222d742f8837c87230964191835b06290cee06b833a871736b47074389864609641a3829500a601cc0388389087e089459543898ac61e82029c25902c201c40b0832304b20d1c2e6805300e60b2414a802d01a50dfe397860886fb09642b1843f0af6151446e822686d7171c0d7800486b705cc6d8433f8ac615ea19dc09303750c56008808886271bec0c987071b92329a187c5ab164d0c0e2e781bf05550b1e2b381bf0ad90a7e1c8835483a30c3c0d582b703a10a7629285730acd0a6e213841f0bba39aa0f8c1f118a90a461048d50851309c44c08c5e84e326043a5426d8ba239ca130c49f0fee216a12ec1ff1135085619f83cd0f4e33ba0fbc1d90a9d07b60ff8e1283cf106c02041d98c0a182c38f41c1885617ec45141bd835e156436341bb862e1acc08b867b0d7506e60d58233039506de249842b12b100f62bb81e900d2098401e407f80fe23c20cec5e505a5062e16481b303d9062602a8df6830f137475f418186d61962027c1f519d2013c0f884d719ad013e0f881ef0302339c66b81890bf218143058ced19ca061c675804f1d65061e24f8b7d16f62de436a86f11c26393c0c38cad0b36391c1e88eb28313385c7228e3916fa2dec00f8ce307b20d6a0c0c10518062df45bd853b070e0f8c47241558f620eba0a8c6050b35029e13383111b5a029a0a5c2bb0b46052c6028dcf0c81049e19187ea806700cc039410382a211443498312817b168c1dc8700814f16ac13e40a1814e0282058c095016100f601e8027004a39da01ec03d007e076c05e40dd972a23b459e40d586c6271a031c16500b500b60168063172900b602f802d125e07d45d240638af209bc06a802d03de018c0188b8d03ee2d22031c34300c503563258b9e80c7165c2c6826d04d60c0c18081030c2100b65cf826f005a018c478848d1d31018e06a826f00c60374262801d1685037614e829b05220a7c76b80dc81ab0354031812710be2c6c00b8b36824f007406a8019162903765a188fb17110356018882500c500b60168ba680a308241d38050814b150c31388ee80ff1944388406b84d609c46dc4063805a15ec02fc52f04dd015e3c9862f0f1900b676a802d03ca1ee414e829b05220a7c76b8b96805b15cc2bb8b9f125e0804018802d008a008c03187650ecd00b6016864f0daa015c5b28b61072a007c1da8b5f093e1a745b1405787360ed400f8b971756127c34e8ba0805b00c4135827109a900ae241832d014a055431140058636024c5ff4001819201ac0b98073019200040c080d480030354035824704a6096419d817300fe049c016802b05de0b6c178800100ae001402f84710311015e2e785cd0ad225340c58b8501d22dbc02b80dc831703bc5be40d580d609640b98085024e00b401582ef05e2062c2e68b33169a2d6c25184ed01aa17542298afc83170cec035825305e20bbc0168173010a062c6318001000a0964276812719b1001643b806b02e601fc00285bf05de0b6c1358eb9088a03741c184bb1561062e0938c5a82ab16541fa40d59612189c585406b824e00b401582ef05b60bc4163826b018a021403f81550676263c0c5837d10ee035428a8c2900d632220c5c5cd170a2f245de84a513ba277c31389e081ab09ac16382f105b60bbc015802d024e031403f8155010a263c1be80d50313183467340d586760bbc16d82f104d6079c06a415585da0bbc1418085024e00b401582db05e2263c02c89a3135a267c4d58289135a08544d540d581aa38944c44127805a166206ac98f12fe25dc4c48bbf130e25ec70f86f714fd026669d81f518a9017e5258c3b14a10126631801f1aa500de2fb871e805b03240028049058e06740bb83b103b20b1c024826b000a06740bb83b10676) (ReplayFast.packedGroup 6 0x90c44140a58312239c0c58189089e23ac15f85c300920cc4052848d0a5e150c2a0857311de237c1b586330b3e1fcc46d84fd03a62d7449088e30bea11e40d684b51166235c2638269051513f61a4800706f615fc436444f8312113c277c50b119d113e0c488e686630cc40c4818b108a0714147834903e20d24684428f8026219a145c3170e06025c14741d3869a157c27741cd83a60a2c0e643e39d56063c0c8889c86630d242468d3a8393233c0e48507090108ce11981c98a06140425b41898692123469d804903120cd41f14189831608d40e48049031210ac227858d0a160cc21f4c3c712e618c44a243c78c6e18ac4a44331921e18ac489418983920cbc024838506e606242a482338902070e28389068313184c0c5804904660724197848d0ae60f1c27b85011bfe0cc4248863711161e444ad8951038622ac17c81890ea90cc60e4818b0ae608cc198888b128a12b44904331831607242b983c70a0213dc024833104660adc246852f0026001c00884fd10f2198449d893716ba171c0d685a7096a17842fa84c7117a1bfc134895f17fe1c946f783e9124e062420487fb01261eda27ec1c9031615cc1e3850109ee00b42e68049066208cc15b832f091a0d341a58daf09fa16dc20d871f103a1004256840d0bc2248443487a310e621fc43d887504d202542d483b90b8e376227ec00706f613f402d82270ed113f61c1801102de037c4238304878f012419a8233065e0d342668d9716ba248425c85e10bea11ac0d684eb078e147431a856108f21e344628801125a05bc04b81bb0fb90f1e4b68791119225140b7816302ea1f8440283c70f8113ae31b863912d90a4628e896d0c7225120e4c18b091a0a440e4444f8c5e159c430429184d60cbc0e2834906f60bec0ec85cf054a0aa42e68baf053a08d411287d68393062c0e2848d00920d2414881c9089e13ac0ec8bad066a2e02275cbaf066a2e0a227c1c509d507261a4844f03b22ebc59281c9171513ae00384fc889f2eb459181c917110a4600984d70345062e148818b0b9614bc29f418b83160a442758049069a113c29e83391b2e0cac2898b7f08d6258415d8639127e369423c87ff1256025c324840b123514f6227818b09d614bc024834d0a7a15cc277854d106a143c485454d857618bc4a9895d0b4212d46ea84c68a7b0e141b9854d0ace2582227c18b0522012429e844f052214bc1a585cd0bda09bc321418b8316206c47385898a1e233a148c18b0092162414884810a1e12da2c6c96f0c5625b22c4c18b00921324418853b8a16207a275c18b091a01241a4800706f614ec40d88110b1220e427586371062209c2b98daf0afd162629d8831009212340c5853b0b12172c01681d88b13204440d8349000e0dec26488350c7218bc413883d106236942b9857f80c2090a052c8eb11e6029447345678c6a18bc4b9854312d114ee0c580490a7621b42b382910999159e0248567111a17340ec802d1105159e31788830a1a221a29dc18b091a01241a485670b1215fc2e5853a8b130d242e6853a8aff0d242bf88e711e600b42b984fb03b2238c2ac8bb68aff0d242c4862f12c200b42a181d90afe21622c4c34912d200b42a181d910c215fe1188bae8afb0cb41144567831612340248349000e0dec2b38291048601841b5856112da18e431789451b5e25ca2b0c0490a3a18d43158daf12dd0dae02488ef11d6189c31988f31b5e236a148c38506e6143428485488487328c1488d3a831712341a48d3b088a00441b585530ac20b741c182f301c607fc164848d06922e5c62a8cbf04860cf42be81b30446062c3cb87a88afb0d242b081ef09da328c2b380511aa1159e1c2837306f615cc2b584f50a91090e1648349000e0dec6718347048603a419087c500c2042c6514561870a0dcc2a785051bfd154e1a484450a750dae1a4801306d620c401685430a7a203441481a105e2204c0ca85459716076229fc26f03b114ee5cb81d886d71234024834d107220c42b9853b106a189c319883d104e0c8c31086251b5e17842fa846b08f21f9c40b882304d2025c29f8295055a0b2c16184bd0f36204c41686090e5a0dac11288108a7f375c0a2817103761f1a29dc831107214bc1c2837309ee14044168551105212d42d384c70e061d1417982dd0f8e205c2f2860108a2114c413840d104114e641882c911cd14ae0b7878c8a3b18d431b89408a2b1ef431a87aa86ff1bb41bf44ed800e0dec6de816100c113ae41c862b107913a62e685ed0e3d139e1c2837b071a0b240758570861305b418444d59216243c3138912899b0acc43644c9897620e2262c509033d12e625c895a8977206c31a88348973255c31a88e2896f233c4858635121d12361168579088a03740fb4483849a1e22240c96512c218d4473447188e224fa23fc79102de2512238c9650c662582236c3491a99118e2f6844f92d218bc4b0444586922e62215c9690c5625921f1c34919c50f6600883dd050e02321e2c013000e004433041fd87060f120fbc38506e607f40fb40498692012214bc2970d490f1600880df05d203921d8c72712c6374a1cfc6e10de2127c2fd8e910e990e3616482551bad0ace4458635110d026e04d832d08fa04f43b188e1096109de2d185d8847b0af465540b1877202c436e83c481770b3415982770176))))) (q (q (q (ReplayFast.packedGroup 6 0x12044b68d4f047e04240cc844f088a07bc0c6834900260be41748b671156232425f8ca7061a14dc34d87150e3219b43798655033635b463284591c9e10ba0cdc335009630da0ccc18d12da12040cc819b09f622ac4a884b90b4a12d41bf84ca821301244b6862f12e60d2402f848110ba04240e582b30462077c69d41cb8656158c122410990ba0634024896d0c5e25cc2e682bb0b86017c240802d09d625141a68013069620e40d0819f046a16fc38f881d09e2178446484b904d20c340d681cb0d0a1a243368bff0d861acc7418337099a04242b18daf100908fe0068349047e0a6442e433f869a0d240c78191115625442df84e08483090419f423f8092017c240800d047e1e42227c4eb08fd1116128879085170a2c222430f869a0d24187444592ca0df6285890e8663105c487430f8b6a1382145c175001a0d2400985b305fa0bfc18781a505160a64428428b85fa0bfc00985b3061e06941a4828b05322102145c2fd05fe004c2d9830f034a0d2418a88550a1a0a2c406431586920654684430f869a0d2427085091c7905d602f800d00921f3418781750fba0c5431b86310fc21f8c2d98cbc862b05d43ee87d90313106c008818882eb0c3c02f87cd001a012415d86350c7218bc3f087d90fc632f46d285bb0b7a1f143e987c902961e540ba84b108d611e433587d482eb1f640ba8758861f017c3e68049069a0d2c18783310fba18bc3f187db0b9a0c52198c05f0f9a0c3c1a6834b0b961f6c18ac02d0c0d0c3e024838306e611943f084670c6a10343ee430b92c225a43138964861318b44b04189881a022a02fc18900be00341a4830910aa0c3c185828305310c3e0b6878886170c540b987888613062402f82ed05e60bd4154c049002202240478177082a11c20c4c05f001a0624241885506920aa40ef8298855321541a480131bea0a667578d4e851f0c7c6fc418980be004414782f305da0aa41c28349000e0dec0c4428f80be0e141a4800706f60a3c1a38189863e0c8c190856d00c20622147c32f00be0b3429c82c310aa22946f0896084ab22ac6f0896c8387213c413887911320b844a2409980220e0c07187dd118a20042ce87bc80bf0c2400881c301d60b2c16188c70612070c07582c30596003404c82550092017c42c828f10ba189c19f8860851f004422e41c38612003404c8255000e0dec0e18dbd00c20c841a38299052a0b24016800701a601ca0e1c309001a026412a8049051e0bcc17682f500e2070a147c05f00e21d9212ac3491a9e08b41278259049209543b2878d0ec21da47578ead057e06ac71e81cb05e20b6c342879106161dba04cc00d0692353c009850d061e02641278d43051d0266184830f000e0b34075837b1b7a143427b8501001a0d246a780131bae36cc04c82430f0620fa187c309059a03ac27b800d04b2375c6d9857a86130c3c0068309049e004c280850d0f050c3e184850b001a0d0c02f8848861300341a48d4f005a012418783090686017c19881790ec9017e1a4805e86630034024834d0696004442c884f0c5a18cc430885d0b9a17b417886070c2216ec047430f849e051400683491a9e012417682f305ba0bd42bd833102f205943c687590f221dbc3b5875d0bf60ad406b830e8663004417982f505da0cf4127802d000e0a8c2e68563040202245d880b686130d0c1a482f305ee05c404c885910ba18cc427428f9d5e1d920e1c0110f1a1e443138793031702241658dd6814b11f43b1406380220224207808e80bf02646a7400d891a017c2b9800d044e003414785530386017c2b980a503161234024834904862194445888704ce0ac42d286270c66223443c83230c4210fc23c8daf0bea21d43f68869012e0c5c0318445068d018e2e1834d052a12f443f81ad101500361478553038602942468049069a0d2c008800d05ba0c7416f8dff09a6207415180630553203c1a3400d851e154c0e1805f0ae60294246800d05520c7c3df80ea855300440528553070a0dcc246805f005a15cc0e1828f001a012415483090aa20bcc003837b00c236f4190835b01110c261c283830696001c1bd8331068e0a6414a8643044a17dc6d78060855315cc003837b05460c8c6eb8295044a0e246de400d8092003403182a385460aa44a4862712890aa6316863312e50a8e4b6896f0c522502031c00706f605e4031400d89da0e0c0068007087e25c41be8308851f154c0e1805f0ae600b4052818b038a1234024838507060dcc1a5800705da0b0c16d82ef051e37fc2818331068e051422284ed044a0a8c15480010c8617842fb843f08d612ac4b8812902f20cec487863310b21f74228805886771fec3ec88bd06761eda222c349044e090c44588870ed218cc0bc887886630e141c1834b054a0c8c18e85f70c85070e02f802d0b9607640e1428b87c634220e1c05f0b9600b40e185dd0e3d070e02f80a50a020e141b98551059a15cc24683830692001c16e85f700a6375c21f8971044e090c3b4405f870a0dcc145854903860e141b9828b0a920294246834b0662017c22784450c85113e1c283730a9e0b74176804908e20e0c2fb8323068e05140bb816512ca22943dd87ff01260f42198c38506e6153c052801105960b0c463428b83160714145828f014a0bc40c5834910aa22940c78b890a890a2e17a80a48313) (ReplayFast.packedGroup 6 0xadc0d685a9012a17241dc8269061a2062052c049065e08ca041c0af0066020c087840d0232029420b8912814b0e141bd8401014a36bc08485e1082e052427985010ad505262aa8907103e23d448088f9116a15742d483b904d204fe3a089028233105c2868906821f012431b810e810702bc01980490c6e020c087c049014f090428588fc810702bc01980a70a1a02bc01980a70106140420b84f71202169c298881f10e2240c11882b7035606444fc40a78066026e20b8906810702bc01984170f9e02bc0198417000e0dec03080831092026c3bb4083815e00cc20b816f0eed020648184fb103d00ce0248635065e001c1bd87dd09020a440dc80831002046401988c50bea1d8c1938b5d08f218842668061125a157404b84b9035e020442c852b0f1a026e128807081030cbc0dc83270bea120431a82d905ca03d445382af014e1e340c78669099100ce0418049065e18d42f2809b0a2a00cc1578081114d00ce024813f05220cbc0dc8119006601241978481001a1e341258e65044d00ce09f829102d609a44008311065e12041a6837b099a1e34019885904623a0c35b86b90d6a1a543608337021e06a40d784bd0971043e355810f041d04fe148816b10020c440dc832f09020dec2aa855d0ac612e426681af0f1a00cc42c82311d061a44108403384a200ca04dc269065e012431a82910372046404188010622120415c809301361aac093c1270aba158c25c81af0999049e0d4804909020d3425e84b9035e06b426684c90656091208cc04909020d342e385c9097224b42ae84bd08f20a84312409b809218d4041880106221adc6e24083809206e4148832f09020cb42b0847d1816158c25c84cd035e0cb423e80490c6a029446282690ac2158c566802b18160f8449681590106026c0248635123e16a40d782690f7a0ae404a86a902ce0f0c22484b08107020c04387bd1076229c04a838a815f012431b8635065e004407380af09020a440dc811901121ef4045830f057205344628269061a049c400832d0ac20fdc23e8c0b0ac624b425c83e10311049e049819d075e1ada08cc0e7009218dc057829103720be419784810c6a04fc4008149024e0c4404283fd114e057c4968267055e383c46285c9012e1a6c6e485f50ec62ffc33b86c116ba11ac08c8337040a1332093c14901ce0044047891f061e114c462830d024d02be057841b083a23f2057c0e700920d341a58011113e022c206841107f60fa412087b70702249c40e84f70572053441385c9012a22f449d81ad015e09a418689088313133404a826482bf039c00888a701120abc707869b0cda0674400813f865a057c4884109865a367204cc3e911e623bc31488da80bf0664473400d8486026408480e700be00340248349027e0bec1748283053206244228631109d04fe0cd8049027e08fc04c837d0855066e024813f047e066c1e3423f827e017c02488f311de18a40cd88da827f026402f813f047e0ace27788e68487026408480e70022002e005808e827f026408480e7001a16cc2f684e9027e184211fc0990092066c120850b047e243a120c9650c6e24fa11fc63711f9066e04c810901ce06220a5c19b0fe1026608480e700be0264024814b11de00341a48d4f0bf60e0c1b9846d08ce017c0a5809911de0124475863311b6102c25b417b881e1eaa04cc10901ce01240a5829103720be4423809902960424073805f0609026608480e70092052c14881b905f2017c240800d061e0c1c14183151b5e090424081b9061e0c541a480e7000e0dec15980610486094404c8085018a0dcc073838308ce0d24244879108a61de204cc17b047e026218ac57704010c3e1a6834b050e207217cc3830022038c05280de8373163431a862f12e5052e0dc814b001a017c024834905f60a0c17482990c5e2112174c26b0b7a13a41a482fb05060a64430414b8212039c008808f07ae052a11ac5cd0bda00b438f414b8212039c008808f0b76017c00680490c22018c2f6819b0296236a0dcc0490212017c47581b901ce00341a4806305f60a0c11a428b8022023a0dcc0e70022066c4a085cd0bda06e4016871f0b76191a11fc6350f21069600984c5034908d614c8858839724fc0dcc63912c1066e0cd89490c5e25020cdc6390c6225ba0ccc9690c6224fa0bac64504f9052e31688f2821304240828174821305d402f80130212052c47782fd05fe06640cf81a50a0a239a0ccc05f029623bc00682ff108a0bf44498349168e0c5446f414b86920124006814b0332017c0dc830f11be072c40d81930322066a0e5c50d11cd06e61a48049001a052c0cc85f900be12042c4805f009200341a485f91a9e12ec0dc81c911bd06e629881930337211417c8892829701242fc805f0026052c240858903922d9a0a5c14b002614042868b668297017c4734109829604220cccd230bf6347a0a5c349009200346a785fb1a9904260ba800d0092004c145810905fa0bfc0cc814b034a16e428284630c21052e00682ff05fa01241a4800706f60a6442c88410c7218bc427886110aa369465e83390fd201842dd884b02961e7c0b586690ec906660848175001a0bfc00982fd051601241a4819f168e0a6442c8841101a0aec31785a507c6218442a827d06721a8441f890503710426145817500be0034024834909d6)) (q (ReplayFast.packedGroup 6 0x1eac372840f0d7e234a05ec033000223cc002800b11d6167c024863311b6024c17c800d017a1fcc732813a817b0d2c1a68001006623cc04c881d000a002c475859f009218cc46d80930f9a0e0c1b9810700b2051c3d5840f08ce12c2015c34b069a000401988f30132207400588eb0b3e012431988db01261f3401584030fe601640a387aa813300cc002800b11d6167c024863311b6024c3e6800111e60e0c1b9858b0b82042446984670fe6114c25b83ff0962235c23588d0812700cc4758049000223cc04388d3096e0ffc46b80930b1616fc08488df0fe6025c20c87ab058209dc324872d08d6257c087861e812723ac25b83ff11ae170c240826b0b9a0d341a5871f103a178445982690392143c27c88df099212e425a82bf017a17fa005c03305650016019800500160aca01bc41d119d002e0028011006e024c17982ed0015024e00283430a0237fc009850d0a160684041c289109100de1a18005006e21541c283730a9e0a2414181a4806f0bcc17682a8800b012401b809301320014319800101060f1204cc25902f211c2049c037009200cc24080930aee0daa049c033000a012431988db0126000401980d711e500de02480050c660004019803711e6236c04c80d7895a1d8a04cc049000a18cc019803711b602640b18772813300cc01b8049000a18cc46d8093828a01640b7877280b300cc3f988b30bca012431988db0f9a0b4c06b86b70d7619d4078845311a605ec18b8269000200cc47980490902049c6d5403780920014319814500020e0c0098007002201640738083054611c4330832302c20d6c3fd80df0f6e00dc45e82690bca0c5c0ce833b0d6e11ac6d5843f1816158c49d81af10f1020e024863300b2039c0a28383002205940bc817701be1d743c98757010600dc3b7408381260c8c3c482690bca0c5c16981bb0d6e11ac6d5843f1816158c3c281af0ed1016602c817102f21d6202cc013000e00443ec816d0cc1001601988eb000a020c17688590f1a0bbc3ee838306e605e44a0846508a20a0c02c4083806623ac0248149013211c2002c03311d6229c04c800501060e9c3de4083928200cc475800112de05141c1801102ba05a440080df0fba114401b83d5118900de191879c800b00cc475800112de0c8c1c180110d3619b400287bd02ba05a440080df0fba06743ce88c4800b00044b7800501260254400802b12590016453814507a1000601980490c26020c151830b006e189c4758001000a02660bc878c800b01243138149000a0c74008834705be203a002c0490c4e229c2f185c50706004446283190292026417987dd01c6001441a82c909f6139c075834712ae221c19085591002035c6624005852e16ac158813d110e06ac00283470642200416986b70d161902002c26705260b2c3de8e0f0d3600140868bfe827b0ac4133831f03a603ac4ab82cb035a1ef4707869b0cda2ffc169810d812a2004496847b027902660248627118a052414b88a7063216ac13385e30b8a0d2c42c810d110e0c7c0e980eb12ae0a5415682c90596026411288350f7a1a6c2aa81ad0d5e18645ff846b012a0fd4496410d8092189c42c88c50292229c18c85ab0bc60e0c0088dcb0d6e1ad4345874f01320d1c190880101ca053427d84e712ae15646758619021a33120a6c859114e004c41a819f023308bc3624099855a0b2413e818f106900060418033009200dc31388eb0c260c2c15182ef0586046416d80490c4e23143ee8149068e0a5c190800110021ef404981470131052612c878c82330124313814502ca05dc0b888010f7a1f74049809905b6231204cc5e305a6035c0dd86bb08ea19d449680f108a60fdc48f40378092020c30982a30066004447780370292106404c81710115026601988ef01320bbc08c80490106184c185803311de026416180eb0546052401b838306e6001c1bd801108ce12c41ff848f06420d1c16d82591b7a280a08cc0490106184c185803311de046414b41498092020c30984d4806f020c01988ef0092184c1858037023309643c840378c260124041830b005a00cc47780990b8200dc15182c302320d1a01bc38507060a9418e8036823305e43c840a58b0232aa04cc8ab014a026441c40a58092020c309830b0a1e135204dc179068d0266041896d0b4a11dc3978dc9056a1902041c0490106026c4b28629127d020e285890f0a02020c0248629013224dc20680a508361034008808c8133142c02486290132029e47e840d11e90266024862901060f0447e84f70a1a240c40f80a5112a026420088f88133064c15885a70bc60ee40ba8098814b004420d8546813312d42e2858704ce09a444a82db1169020e30980330092026420b88ce8067012419780330c2618ac04c8331037100ce01989730092020c197896d057602944a885a1014e1db408740a7806625cc024808305220cbc4b682bb014a254425b83ff126216842e18daf0dea2014464831104d2025c40580490902029c28784c8821f12042aa85630aba133425c80af835e1b1a052c049065e020c05284b6814f12040d681ab0972074c26640a58106012419785030901020e019804901060cc4120408386fa00ce0248637015e00cc0538083015e00cc20680a50136105c0e9891308022d742f085f50836143440f88f512021ebc47c88b51206) (q (ReplayFast.packedGroup 6 0x2c0168491069a0d2c00385cb0836140420080a7000a1ebc020890111f216b448782bd012a17241dc85b309d2166c48985e10bde22d413483190102233c052824b10e206ac72a8da0814b001448785cb005a0764002890f0b9600b41a6834b0b66166c2f788b504d2178428089010af6155427b813e8103002c12c817900e5016602c850d1215016627d800b04ae00b4002890f00ae240402c88cf02f20b2427383470af60a940ec40598b4200144878049038a02040058257005a0aec31785d912261cb4397833909d2257c6e488710b7a06bc44a86c70876155442485430af5015e005802d0b72012427489130c5e233c12c8179136d002e02c80f1014a1de43c4802d001616ec27480f700ae0122052c77701ee016420b8419014a0ae415d87bc814b002c05281090b721e02084c0f70f120124084862f0a06253a084c789005a002c274850312a502963c4802d001602943c68119021213a208cc04901ee18bc3c940a58f1a16b4052410f84d616f42cd40998b961082031c63900910166024805901321dcc031877c821b072c4734099801616cc04c877c821316f43b540f780b21dca04cc0590ee6002c3188789046a1e4a031c6390f190166005800d1db201642dd84e90f26018c005805900920264008862d0f1a1054701406380c61df2075c309127d038e2d984e880c7026400582f100c5016602c877881af16ec274409985ee002a02cc0eb0016026402c87890aaa002c2f685cd069a0d2c016855d0b361e142dc85b30b7a1e043c683130ed502663c987890132140c3bb409981321df43c0877701ae1da407181bd09f21e12071c0d70ed203c43c680eb0f02002c387868d15f60bd43b240d781e21e3407585a3038a002c124831f05e2038c3b580d70eae2c7c6ee8e8681e3105c3bb4099809218b43c680990f1103ae3b087890a1e1dda072c44b06dd038e0bb8db081af1d843b581930f0100ce019800511dd0006002800112e502f60c6833e817717341a240af86ca24ca04fc2c112a901ee10f81d680b30c8c11440058bf20012029c1eb1c6d00de1b38b76805703dc03d400b8f2200160058049006e00ac238800504b20162002c053001600140248037005611c4151838d1bae0b0c156829506460ca404f883510b2221c17088a6813f18cc0e140598026001c008878d0c661982029c00b009200dc01582a308e20014008824f05e60bb40c5402b80561064005801100a60b6c16f808880a70004002800b00b2014c3e181070706004446580e5062e16743f182ef115e0e443e1405380b2041c029800b000a027c179838905ba07f43ab876f0b3a1d6204fc0050016014c01b802b013e038c6eb82c3071a02bc0a68886815f002c00280370056014c04f80e31bae0b0c1c682ad0b3e00ac02984f90a0617646ff80bd0e5a1cbc2bd895f1b92155405d882d015e204205dc3e30df609f4450409f871a08b4127825904921e343b087690eca140c2cf8bc703221e0202cc053006e002c0028059013e0e3417c82ef0176093c12c878d0ec21d946f0876a81770be4177838d01c60bcc07e81b50175027e0158053006e002c002800112de202404f8321068e0b24161883d115e140c0e7819312a50166029800b000a0004006805910120c8404f82971cca04e204fc2590f250166029800b000a027c02c832305de0e3414b80e305e6193405dc013033e1f9c3f487ed02321fba04fc00b00a6001400880591bae0b0c044405984b21d742bb8dae80a700ac00580050002001c4b483ff0176170c4958059045a014c45282db05de230c3ed82f904d210643dd82c1012a16743ff8daf08fa155404f804d0e4208741298883106206ac10940538056014c20c87ba80a7014c05dc03712c100ae015890680b3002c0008969064600141a382cb05861eec452805380b21822015c00b000a0004015838d122500ae01b800b000a035c02988350056167c6eb82ad05960b0c3cd80bb1025014e48582bf0eee09640298dd701c62124161887105c22252071cdd7052a0c8c19440d7806e135402440bb8bb201663978dc9074d00de02c8417006d024e1f188291026065440640378016000405d8005001601641668dd70126035c3bb800500160b346eb8059081a0e0c1b9800706f61104036824d00c211f4258846705de2124438881f006e225206bc00703cd02f643d882910a200dc44e409384a61dda02cc059120e1074005841100b2004404985471149024e02c893f0b56246c3dd844d074e1a8c36f8405078624aa02cc00b000a0004008809304e602f405d841d00b102f61668dd704b2026628587768127002c16685010a1a14ec049850b0002244a049c1c500160014024838306e6004c00380111bae093c12c8dff034219843b587810eca0bbc0c885311bd611942518d30806f0ac4170402b84b21d82005c033005600dc0058011119e0166208808c805700cc4758049000a002c44985ab056a18cc46d802b096e0ffc25888d70892102c469864107861b7c351402b80660124475863311b6002c44985ab000223cc235847908fa235c3f98097096e016435f802a80b300cc47582b504f61b8a015c40b11a5002e000803311e61734024834d069609ac00588eb0b3e18cc46d80930f9a026438f881d0bc222cc01588d7017a11ac23e87f300b20b4c04b81470d6e) (ReplayFast.packedGroup 6 0x2cb40a081fb0af2077c131825f063e0614115414197aa04fe00d8c64821b043463a406389ae305c00d8bcd03ca018c0fd8d128277321c60d83b118d207ec2bc81df027604f670681d5115904ee21e8b8700da0bc4131413980ba3b0c04d413790de317a071cc8f01c62f7a096ce6518e5049e00d8c54821f006c638410d80362f7a06bcec300b902961d683930a4a15cc0528d931b32035a02ec05d1cce23fc62a40938756024a071c8cd18e9032e0328c9280bb02f402e8c5b187e04dc00c8bd312ce022c611407f989200846378a0b1d1e01fa045c0c900ee03e43b8405d98260174045806518a5022e02e8c5b021a038c05e80cb00620e5425083b50db21a64032874b167e022a065c0bd18b6043402e80cb0062028c2508395076a1b54370810f1c0a3182087cc2f1842147c0f9874d1861032e04d8c110042305a04dce6518a9022e01188031cbe03e4494809a80bb01745e680191821017605e8c5b021a043c096805d024e37c436986cb05aa138c2b28377117d01765e984a1072a0ed436986cb045a01cc00c835d16760f9402e836307b63b044e289c70a0212c421180cb011504b6762812d026f008462a412d8036310a093cbd502330064620410f89420e541da86d3021e00645e9410f872a313c702851f184215bc0998c4a8137008c04d410d81c6317a084cd211cca327207bcc911cca32d2078c4a1066a252c36c86db0d321a040ab81070f42080c0f88e3281570e9433f845707ca0f040558ece81d7006462140e39cce038c4668c5481c7399c071801912322f5a071c9191885031e01183691cbe031c0ed808b8062392c04540378f6600da06bc60f0a9102f675b8ec3186a007466b40338a3e0e546e98059177606dc36a86d3041a39b432b86cb085a2434019835c804f0d9406487a50ee100961b188bf07b63b04064868f04360dc41bb87a5004a009c28284f5011a364c05982c4811723a404540a386ca008c1d680450ea603241ed8ec1018e37441bb81db0a0a13d42848d930166108c15589250141000600080a28143000405040a7800206c2052c0010281027e0008e50802b000400a408586ce13740f2809f1c620d6404288ba813f0d9c6d3409b838a076c0f58237025a1ce204ace970e262de2049c55b04062caa045c031026e1e82043cba31a05020e0ff828c81030794730806380e2086a02fc1dd00ca07ec2bc84d704c6097c0ea8da880b30a9c6e9405784122eea024c2cf053900ce04b81170cf21b941f5402d81e6388a009c3c106b1004617d8dbe801b0e84339400b8d3a3422003c0e911022ca2002c3951b02366a000c00d000e00cc0028001000e002c4b684110025002e003800b128a000400980110a1e104c41c87c10a06254411e872f0e6e37243c5802d010e1f841fc814f013e24c2016c007107225442d082bf1156064c13e40118ba6015c005c0010816004a000c32f000e002c000832300be0044016804900b2026c002885d0586095429c4057800e015a024c011000e017c02b402d8022001c0058253048e09340248005005a25b2008c011083a004a02fc001000e002c1c1815b04b200141be8005000e0e141b9801312da143c28185510af6158c016404980160e141b98259049a153a016c8391246222c42e80bd0b462a1a000c007000100460088786800f004c003802d00c6017c024406385ee018c01680070026004402480830822107404540638026142c031802d000e002c024814b04b226da031c02d000e004c005804900c605cc20e814a80c7004c016800700c605f40088e0280c70124005816100bf017c285814a805b004401680130832102c045402d85fa004c20c801108160232003c0950bda001c22d85cd00c6029c0094007802600b4288800b0072001c0718253010100b601685b31db213a2016c049014a17342f68063012a38f40168093000e043442a8289068637ac07584a51a1900b61a683491cfd001e06b80a5067217342f680630026143c2818093009238f4016850b069a0d2c30380eb1a1a0e0c003837b094a127c24c8d2f1a4a337c73d871b1c16326a075c84f1132209c6f0894081af17342f68013005a1c7c20c83d8814b029417f85cd0bda018c01680d70515029604a85ed002602942d9861105fe104420b8460814b004c1b480a501c73994037800a814b01242e685ed00c6004c0058011049a3b6408680d7014902562e680950af23b640fb40a78022029620c808c812b0254297826f01ad0256009838306f6025420e8407083202942b982e70afa121a052c00b00920434191835a812b00442e685ed00c60232041c0eb12d10206086804880c70d341a5810e80b3001400581790646093417982dd06b60a5c3f082f911921f042ce864d1009015e23880488027241c016801300ae016403180e30065018e02b8013119e23f4031890a80b3233c47e89130c620122009c05700160164040801306460d6c483802d09d216ec2d984268027020402c805711fa244c483802d009218b448585cb0a1a1404178801303460bd40ec80828103002c12c890680af015c4834059800a243a02bc059103e020448582bf009200144878057120216842ec8735120a025405285430af614642ae89130c5e0bd446740a59216207c480884915f621c40e98518812b002c125825110e21fe44244081903e)))) (q (q (ReplayFast.packedGroup 6 0x8b406e81e91cf200f2029c4af0eb5002e0058053187d002e010800a80a7007c005c00b00a6314a03fc4691c81014e005804b803a341a005c07f003a342403f800b1a2a012c47f839500a602f406f88cd1a621ab4382405380a612cc06f4053802e02ac4668c9f1a621c9c32b86d316f234e2025c8ff0a3e005c0fa83950096025405e870506c62fb401180a31a5e1d4c76083db1cbe032402983750a12108c213864f08f6024a051c1f51d1e14ca04ac04b0966005c0fa83950219012e02581f519360254650404b8a3e07d41ca872704121bf432c865f0df20edc32786e11cda1a641da804b1cd2179c11c8e010c52169c081407f98aa23fc62a807f187e006402e84b317a501fe61f800b00fe30fc00580b5014600645e640a380ae0064071407f8a5e028c643807f1835028e609839503e6318428f88f70cb2195c37086d30a6a03946f6409786ce0e3c1d6804506aa0d5c1ef84cf0429014e0fa8d751c0e34bc0998cb68017025c029800b0146328c07580bd01a200745c580ef018e0422077c3970daa19c446a80fb01ed03ae25780d106d2033c1368b970291028e04b8d3b0016014c04b80d1014635341ca8e71017a03bc68480f11aa5028e00e8c96812f23fc005805301d6025c00e88cd04de028c64f40eb8016014c04b801d01bf005c055c91917dd025e04b80ab172a028c00e8c948157007405540db802e2fd2055c01717d5025e04b801d03ea0e5405580bd00621c140518c9a815707d41b183950966326c0098ca0812f0074550405380ba002c0298c1718862d0c5a281490155014e02e8c3f00322f4c2598c128017036c0298097003a002a06dc053012e1a7462a409780a6025c47f80d1802e2fda04bc053012e0172055c01917ad025e026806f0305014e0298097003a343a029c053012e0344055801d1a3102ae46680ab003a3472055c01d009a0e546a3849f0bf60ed436a86d30de2195c3a980251c9e24341ba80711966041c39f405381a2025c05580c301b609bc466804d072a00745c98d350a5a1d4c760802506f2133c029807081b70d9c1ca81f50026007468b40ab812e034405580c3803a3422055c46b06ce030c05e80ef0155030e06d88cd1be61b4c32b801d1112030c65c40db86ce124c1ca81f5076a004c00e86d30cae222465d80c387b638ba04bcc53012e316a029c3a906ce033c25688d901e60dd430d898d090a041c092812b00a60f941e6890d0bbe196c21386cd06a63a2c1b0409781a2025c06140bb890e10942ee80ba8187315405ac8cd18bd004e24f83b50daa09841cf84bf0025025e1ca83b30da6195c48686cb1b82025c1af85c7020e1b6434c86d50ce22eec103820500ba05140688555187e07cc05a84910926045c49c85210a461394383870d0e1e1ad437483eb0b0a1ac40e3823b065e0b4406d80e704f102d602e839507661b5437886d90da21b4c32b890d0d96370461f81f3012e0d7c2e386830dc22eec103820501862d04067836918ee0e7c130874d01aa02d41dc84c10a461b8c06f86ea818707cc1ca83b30da6195c48686cb1b82025c1af86d50de22eec102805d028a15541b380eb022e10c449c852109ca1c3437486bf073e055422a8c8d01ce17e425683db018503ae1b3839507661b4c32b890d0d96370404b835f0b8e1b6436886d50d061bc45dd8207040a01742aa814707ce148429184e50e0e1c3c06f8b59019e035206fc1f30e021ac413a84c3038e065a06ac5fb07ca070423a83c10c76174c21140d181be034400e8be881a3037c0688bdd17ae15cc026806f01a9037e00b80d1009a01bc00c8c4d188615cc06a40d181a2037c075814f01a2037c07580e7072a07d4025864f0daa2ff41da40f387920a6a075c0ff00b9037e00b811900ba03cc06f40d181a22fdc00b80ea81a303441ca8113029a053e00e8bea829b0e540fa801d021b2fb4760810d17e5044e5ec8bd117aa07cc7608be1021b12fc13040d181a2005c08c80df8aaa0e5438d8019177624f436a86d90da630846248b39166a081c10289390da2195c29085231112243427281130e1e1c2c3588751021a3142068c077117e0dd406f8107121a195c36980d0829718742b6410d866618640864117921a214c1af8dc1063606bc04b81170b0619e20a4c79703d61f92086c49f0219051e1ce8df282770514019412d825a323c06bcc6b0762307a031c05d1d86035c05e8c5b00ba04ec031413d83fe38d209dcdf1027615dc116809b0da6195c486810710a60e546fd8e850d96194c25080311b820d7c2e484e3040615a42e681e509a200bc1b485170a36136c2ef813d1b860104069841b0c3a0c8c53d8adb169e074209ec5cd000620bc30e83271d1a30aa09dc09b009a01c43698657072a37ec74286cb03ca12846e08369008627144cd841b081e272450b89c28137026c60941018046374206bc0bd18b6035c02e8ec30942259c09e8bcf02022b7c083813b17b504f67138adf020e006c613813b18e1035e06b809b179a04e600d8c1680c702f409c80631826316c09e84a11bda1b4c32b890d020e1b54736842912ce0f4c6114141984e006c5e7413d92ce1284617810115be041c645813b88860f4a086c5fb0c79018e02e813718be017409c80bd09ae04ec031810d03ca31840a081fb0af204f20a0cb2d18a5043626b806d021a) (q (ReplayFast.packedGroup 6 0xa401d403d875a08840a54029826a00a41f9891700fa02a405f80728077135c155871d0135002e051800b06ea135c268852f04de15cc0ff8019075a034c01583ed013d00ae297826f0146135c01580190dae15cc29283ad051e13446c9807b03fe020c06880d305e20d1c155812319ea01f405b80ca805700f400c852f04de15cc29283ad1b26028c36b802b0076035c3c7822100fd00ae01e801901461b5c0ff802b01ae1d8c1e7402b8146135c268852f04de15cc0ff8019075a034c01e80490a4a364c05286d700f61e3c110802b010e01cc25889da8057135c05b802b03c61c74091802907de0332015c0b703fe026c44787b30606048c065401980a60064051802b0a5e09bc2b985250752364c14784d109ae002c0ff808301a2034c1ba82f1068e069c67a871d07e601f4092848702ee02a204fc3ab01a9002e26b800a806f079401b403b813e00ea05ac52f04e1014e00c802b014615cc26b803d0a4a07fc302887d109a02d201ec0a30ae6020a015c01901462e1c178843c8033028c297826f00560062000c001028500662b980a303fe134426b852f04de21f406983cb0ae6028c0ff84d700a6149401e80df00de006407080c70ec60f3c258808713b5038663e8017180d00662b980a30106135c0ff887d009213fc00c40498ae6149402440198032028a06fc6d70145035e5bf832d06561e8206ac1290e75033603e80a881970fbc05440a1877a02841fa40b5851e02d2043c087019603347548cf881a714946c9854b0c160542068c2c90135021e0438d8919f9033624e849519ed032e2528ba3093233fa063c9c113d218bc4f640bb858e2212048c3dd012102d616382230ad9021e0f080868147028c0298d0a8147007405140ab8d3a31e2051c05318ad026e0ff827e80b3046c3fe402b86d200aa02bc0c500b1014e02b805280b307fc02c800f1c25015e48c801f00ad0256095871680ff008c0f2807b01a501a63fe80d280cf001469f4057800a352a029cc59000b01fc002400b83fe21aa002c05300160344002400b80ae002c0ee81f91bc9015e02b800b00c703040f28369126a016614180ff0111015e040800a806f137401b4053803e0012019c085019200cc038402b83ca15cc51984d109ae2ecc0ff849b01061ecc4478b05050a1814020859b081210541df401989ae04f2002c00b00563aec0298059005600640028dd30da6195c4868b29020e1e640a0400580ae014c0178063001607741b4822d0032016456f800500561124005818d072a374c40a8bbb0da6195c3658b291bf637041af83bb0ab20fac37386e3120a10d40e685eb14fa1bd453c406380320164005804d028a017e038894680af002c01580570aea317a02bc005005600640a280310016015c0964059813602d4015405786d2135c0f28bb30726183c0ff849b007a0754722888f050a14a4293825d041612f41df845f08021462029cc61000b00ac05a80050136006456f8c5c800b0ea404d802b086e12a4002403d83fe300a015c019028a018a00dc36300790066015801b017a006402c871b0da61b2c6e083e517a60f5c029402b98aa02d400cc07f024e316c02c802b0032002c26880bd167a2f4c38d80cf06d22eec36a86d90da6080c37886d10cae1b2c4868dc106be318c08383e509c6127c06a8c5d075212b405d80948057015c0158c5e80af316c02f83630016137405e839517a6079406780410f66015c631405f826e002a015c39507661b5434f80bd00162f4c62a80cf0055016602c800b1d86049a02cc0a31825015e0f7801280670f6c066402b850603fc0448091001e0f041a881ec8033318405e80570032002c75d8825024e2f4a00cc0bd00be015c11680dd0056317c05e882500fe019c00c80690066006c6374033817a00cc02c8121181d006600c813880ff3b0c0054069983a00cc641406797b200cc5e6402b80d201fc05a851f1ba61b4c03484af00ce02ac01583a3021d00ae257801b168a00ac61340ab80ca2c5c5ed802b015501fe034806517ba02d400d8c7280d3317c0338c5d18b6147c03f405780be02f403480cb016a015c00581e5019e0da449a8e7480af031c09f80c700ae04e2065c06901ae032c634813b1829032e6e986d30cae1c9c60940c781962f32034ce6518aa01a405acebb001501a67328c551ba61b4c365839500160d741f284dd016a0eac0948068816b317c28f80b516a201fc5a540b598be002c49e84e318b613741b1818706ae0dd41bb84390a3e016403f8b5318560f2408e80f505ae0382034c363095a2da41ab405f98c202d405e80c7024e002c06f8bd300d2017a06fcc1300ae314a065c3b117a9031e437800a816b028c00d800b10de3152051c0a3017902ae1d18bce81472f4c431800a812b0ea424783870ae1024e0c0890c8017002c0498c3e80bb0d8c2134019872a24f438d86d30cae1b2c429890d06ba155c237847312b1002e00c800b012601744128bd28127007c00b801d0016025468480a30156024c0a280311a1e003405a8b1d17ca3b041e584d9099e111c2cd40b5801a07a41b180c9126a1dc407c8cb0812702ac0a2803101962c745f18c01075622fc76083cb17e20ddc26c84cf0b3615dc10e8092815702ac56f8d108157032c5f440a38d3a2fa204ac00b003a02f400b8e928127186c2b6403d8aee) (ReplayFast.packedGroup 6 0x108a001c28901450006029801b006e000400e802a800300040648e5300f9000600081dd00060174064843100ae003401080bc800700040f481051151000600f807f0022013403880010006021401e4003809a0044038836501920f6c01387530796010c3d28ec90ebe02341ba83770a120b9417e84270846174423c85f7106500060268001002201c400380030102013c0028365019201440214003800e0134008807100fe009c07380030031001e026801100e2004c042804a800702ac32e88b08003001c033800107b612b406280991cfa0d8c016852d083e0fc41ed80c51cfa12b404c83cb07520d8c45f8ec1084e0dd44198501012a186c05d40018036001c03380a50002000c02c8072800300bc08a8067000e0294001805900ea003c1ed80ff0c7e031473e8029009a0d8c45f8ec106e20ddc04d84230b96140427980ad016601bc0008990805f01f4014c0670e56001a006c10b015d001e05e80570016025c014802f001a006c06d81f5000d00a605e800b012e006c03b8033001a00a2017c0bd0016025c01a801b006600bc00d800d009500ce1b68018805f0034026805e801b02f40058097003600bc023800d00d600cc21887cb0dde19bc6f4400d803600bc023800d00f9011e01b80358092019a017c01b005e013405a806d016a00d4023806680ef00bc033805d088612a407e817e80931a7402e404780ee0f6c2218047045a037405c80f907a60c947638771011e04bc10b88b705b60b8c053825a805f02f400d802f009201ce00b8082809300bc033869d0122022c03c800d009100be00d802f006f005c031402f8036019c34e80b5006e1834017403780ce1a74005807b0126003404f402f80ce1a740178111069e00dc24b87f500e619f4377815302ae38a415c85fd016101ce32b86a7014100de0888073086602bc01b40b181620e9205ac08b00cd02be48686590ce203a406c40ad8bbe13cc75240ab82223962010c0ff0041001e003807c814324340354051838a0142004c0090141026e004809a800b001467d40a9800a34aa04fc0051af9025e0028d60812700146c34091800a3612044c0051b15020e0028c0881030014678407d800a330203dc00519a101e60028cce80e70014666406b800a332a031c00517f501760028d5e80af00146aa4053800a3292024c0051af500de0028d78806700146bf4031800a3372015c0051a1900960028d2c80373164002c07b003e015c01b800b000a3564012801b002200c401b80bd00f6001401980490056014c02e80811a49017600e807a80a72e7404b402b80f6009400d8011017a00cc024800500561a746544033803602da015c025003600ac0028037001631ec026801d0066349a015c02500360044026807b00e200ac02e8053000a009400d801d010a346a029c049015500ae012801b002202f200dcec30056006c05e807b006e002c00287ad00a5006e012801b006d017634e8024806f009434e8036809307d40294037815600944668037017a00944128010806f012402e8399004a01ec38281ef006d01761cc800500c6017462240638f5a1c1202ec01d18ad01665b6801080a712846ef8e06805b177c02e402b91fe02aa012c053002e01ea010c1f90e45004603388cd002215ec033801106ca033c0128ec10a0a140449a80af02de1dc2009c0731ad5004600888cd004200460098011096600ca009c02b0026001463d801d1a4d00ae6b08013802212cc019802d002600ac0168013003a01f2016cd3f002700b400c801109660d9434e805900c63044624839b016a004a031c1f3003201640088365096600b4054800500260e6c60c405980221a741b284b3005a00640fa801d000a349464c839b002500b6041801106ca027a008c01100ae007c03d80119a7e00446a58e65194900466b0802d095a11ac0678145005e01642248e5b0022020c4fb8ab5094e02b202ccc59005a00646af81f501fe048425685fb003e331c6b7843101da287452982f5012500b601680591aee007c63f4059819e01e2016cd61005a11240678019028a00bc2fd898501ce02444ba89eb015a184433185ed0bde19b44f68b9b137100b603183690032112401680ff00d6033c0488145005e030c02c8083018e18442c785e10bda17bc065808900ea24d40ed80c104020c02065c14505f60bc44fb8ac5151a2a5c05686310cc62ad4336816305a6298a063c0830bf6080456140c393ea02b4331866d0892030c04185fb143a294c17a82eb0c2228bc51385e11b41030e640801d1a5500ee01d8ac480b33a6c640402d81fe01ac0678091088e38bc03b8ea10c22047c1408623005a08642e5840d0822364402c817c805b058416d802c81830d0419e82aa8127030407f817d020e024a048c287012102de0028d3c80232e441eb8010815700146ab40a9800a02aa052c0ff0ee9028e1008ac0813f080454d409b801e0282041c1f303ea311a033c07f00ce007c62c407f80ce352a03ec00518cd019e033807b800a315a039c0051ad1019e00f8057800a3522024c0051ab500f600e8d108057001468d4021807a00ac010804880a700145fc4049803e30fa01ecc550056030a01dc62f152d00ae26b80568053019c69e40199aba00146b1400b8a4a15cc00c802b007a14bc13783ad1b26028c36b807b09a2135c0ff80d30016))) (q (ReplayFast.packedGroup 3 0x6fc20d800d0a35000e000806506e2008c03083751cde0894195898d091e10042bd80190512080401d8002801b0004032857a80170004032869d00120d9414f8289040215ec0008065002212c40438ab480131d7c00080650016080414480231086087c49283650002008c0228015001a210c10f8807000a1a7426f835500820dd40048e7900d100260008023075a016c421880700ca004428085630d920d6c2458009010e1a5c55d8ab7152a18bc044400d8002008c421821f075a016c403800509be00e41aa835906ee07ac15580078a0a364a002c69d0002019400880230ebe0d9405f81310a123af41b280bf07e2) (q (ReplayFast.packedGroup 2 0xa2425f800700ba006c00e8031165e02a44788024800f137c01188b900aa0274003803e800b000c19685cd000a000426f87fd00020d9408040038002008c032800906ca0d5414f837106ea01840058003036606fc098800d090e10242bd851a801b0004004836506aa002c011837100c20a7c00181b30262) (ReplayFast.packedGroup 1 0x6c00b80630002000c73283db00fd000e0338b6b0d3a000c002875f06ca0d5414f837106ee0d9400080650022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21115 : (runProg 6 (evenMask 217) (s21115,get4 s21115 0) p21115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h52 h56 h70 h74 h85 h94 h99 h104 h108 h116 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21115 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4244,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z5069 u56 56),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u108 Z2255 108),(R (R Z6815 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u74 Z497 74),(R Z4406 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u94 (R u74 Z1345 74) 94),Z5388,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2425,(R (R Z7013 u70 70) u104 104),Z2425,Z2425⟩,Z3475⟩,⟨⟨(R u74 Z710 74),(R Z4568 u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u94 Z1547 94),(R Z5812 u56 56),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2684 116),Z7477,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3776⟩,⟨⟨Z828,(R Z4761 u8 8),Z828,Z828⟩,⟨(R u101 Z1897 101),Z6310,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2917 57),(R (R Z7790 u99 99) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4280,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1194,Z5100,Z1194,Z1194⟩,⟨(R u108 Z2272 108),(R Z6918 u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u91 Z554 91),Z4452,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),Z5474,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2450,(R Z7094 u128 128),Z2450,Z2450⟩,Z3568⟩,⟨⟨Z754,Z4614,Z754,Z754⟩,⟨(R u91 Z1585 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2706 37),Z7526,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3824⟩,⟨⟨(R Z932 u66 66),(R (R Z4803 u8 8) u36 36),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1971 37),(R (R Z6426 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2948 57),Z4066⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4320,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1231,Z5163,Z1231,Z1231⟩,⟨(R u101 Z2316 101),(R Z6947 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3333⟩,⟨⟨(R u74 Z602 74),(R Z4498 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1404 27),(R Z5503 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2548,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2548,Z2548⟩,Z3615⟩,⟨⟨Z775,Z4664,Z775,Z775⟩,⟨(R u94 Z1644 94),(R Z6061 u70 70),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2792,(R (R Z7572 u21 21) u85 85),Z2792,Z2792⟩,Z3875⟩,⟨⟨(R u91 Z982 91),(R (R Z4855 u8 8) u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2117,Z6656,Z2117,Z2117⟩,(R u121 Z2982 121),Z4116⟩⟩,⟨⟨⟨Z352,Z4368,Z352,Z352⟩,⟨Z1252,Z5215,Z1252,Z1252⟩,⟨Z2377,(R (R (R Z6969 u21 21) u70 70) u85 85),Z2377,Z2377⟩,Z3390⟩,⟨⟨Z668,Z4534,Z668,Z668⟩,⟨(R u94 Z1530 94),(R Z5749 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2592,Z7408,Z2592,Z2592⟩,Z3716⟩,⟨⟨Z811,(R Z4712 u56 56),Z811,Z811⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z6134 u99 99),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨Z2840,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2840,Z2840⟩,(R Z3988 u8 8)⟩,⟨⟨Z1029,(R Z4888 u8 8),Z1029,Z1029⟩,⟨(R u74 Z2161 74),(R (R Z6730 u70 70) u128 128),(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z3105,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4252,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,Z5079,Z1158,Z1158⟩,⟨(R u108 Z2259 108),(R Z6858 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3201⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4414,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1363 27),Z5445,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2431,(R (R Z7026 u70 70) u128 128),Z2431,Z2431⟩,Z3510⟩,⟨⟨Z725,(R Z4578 u36 36),Z725,Z725⟩,⟨(R u94 Z1551 94),(R Z5848 u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u116 Z2688 116),(R (R Z7491 u21 21) u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3787⟩,⟨⟨(R u65 Z872 65),(R Z4766 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1902 101),Z6362,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2930 121),(R (R Z7807 u104 104) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4292,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u85 85),Z5135,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2276,(R Z6926 u70 70),Z2276,Z2276⟩,Z3267⟩,⟨⟨Z560,Z4462,Z560,Z560⟩,⟨(R u91 Z1391 91),Z5480,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2462 108),(R Z7139 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3574⟩,⟨⟨Z759,(R Z4634 u56 56),Z759,Z759⟩,⟨(R u91 Z1596 91),Z6006,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),(R Z7540 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3841⟩,⟨⟨Z936,(R Z4807 u8 8),Z936,Z936⟩,⟨(R u101 Z1998 101),(R (R Z6444 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2952 57),Z4078⟩⟩,⟨⟨⟨(R u2 Z264 2),(R Z4332 u36 36),(R u2 Z264 2),(R u2 Z264 2)⟩,⟨Z1236,Z5172,Z1236,Z1236⟩,⟨Z2329,(R Z6953 u70 70),Z2329,Z2329⟩,Z3341⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4508,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1425 91),Z5507,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2563 u52 52),Z7356,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3633⟩,⟨⟨Z780,Z4672,Z780,Z780⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6070 u70 70) u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2800,(R (R (R Z7588 u21 21) u85 85) u99 99),Z2800,Z2800⟩,Z3879⟩,⟨⟨Z1001,(R (R Z4865 u8 8) u36 36),Z1001,Z1001⟩,⟨(R u108 Z2145 108),(R Z6672 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 (R u27 Z3015 27) 57),Z4140⟩⟩,⟨⟨⟨Z396,Z4376,Z396,Z396⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5221,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2381,(R Z6976 u70 70),Z2381,Z2381⟩,Z3436⟩,⟨⟨Z673,Z4542,Z673,Z673⟩,⟨(R u94 Z1534 94),(R Z5760 u36 36),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u116 Z2621 116),(R (R Z7420 u21 21) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3722⟩,⟨⟨Z815,(R Z4720 u56 56),Z815,Z815⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6242 u21 21) u85 85),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2854,(R Z7643 u99 99),Z2854,Z2854⟩,(R Z3996 u8 8)⟩,⟨⟨(R u116 Z1034 116),(R (R Z4898 u8 8) u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2185,(R (R Z6793 u21 21) u85 85),Z2185,Z2185⟩,(R u57 Z3118 57),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4260,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1170 u21 21),Z5086,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2263 108),(R Z6887 u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4426,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1378 91),Z5452,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2435,Z7054,Z2435,Z2435⟩,Z3538⟩,⟨⟨Z733,(R Z4586 u36 36),Z733,Z733⟩,⟨(R u27 Z1559 27),(R Z5870 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2693 116),(R (R Z7496 u21 21) u85 85),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3810⟩,⟨⟨Z896,(R (R Z4780 u8 8) u56 56),Z896,Z896⟩,⟨(R u101 Z1937 101),Z6382,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2936 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),(R Z4300 u56 56),(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨Z1203,(R Z5148 u36 36),Z1203,Z1203⟩,⟨(R u37 Z2285 37),(R (R Z6931 u70 70) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3274⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4470,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1396 27),Z5487,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7307 u21 21) u85 85),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3579⟩,⟨⟨Z764,Z4644,Z764,Z764⟩,⟨Z1615,(R Z6040 u70 70),Z1615,Z1615⟩,⟨Z2771,Z7554,Z2771,Z2771⟩,Z3860⟩,⟨⟨(R u91 Z964 91),(R Z4823 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6546,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2956 57),Z4086⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4348,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1243,(R Z5187 u56 56),Z1243,Z1243⟩,⟨Z2345,(R (R Z6958 u70 70) u128 128),Z2345,Z2345⟩,Z3376⟩,⟨⟨(R u108 Z610 108),Z4518,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5552,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u116 Z2571 116),(R Z7374 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3663⟩,⟨⟨Z793,Z4688,Z793,Z793⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6082 u70 70),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2804,(R (R Z7595 u21 21) u85 85),Z2804,Z2804⟩,Z3884⟩,⟨⟨(R Z1014 u52 52),(R Z4870 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u74 Z2152 74),(R Z6717 u70 70),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 (R u91 Z3041 91) 121),Z4154⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u104 104),(R Z4384 u36 36),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5320,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2392,(R Z6996 u70 70),Z2392,Z2392⟩,Z3443⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4550,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u94 Z1539 94),(R Z5777 u36 36),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2674 116),(R Z7445 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3743⟩,⟨⟨Z819,Z4730,Z819,Z819⟩,⟨(R u101 Z1889 101),Z6276,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2858,(R Z7735 u99 99),Z2858,Z2858⟩,(R Z4006 u8 8)⟩,⟨⟨Z1107,(R Z4902 u8 8),Z1107,Z1107⟩,⟨(R u108 Z2203 108),Z6804,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3142 121),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4270,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1182,Z5095,Z1182,Z1182⟩,⟨(R u108 Z2267 108),(R (R Z6892 u70 70) u99 99),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3237⟩,⟨⟨(R u91 Z541 91),Z4444,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),(R Z5467 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2443,(R Z7086 u99 99),Z2443,Z2443⟩,Z3550⟩,⟨⟨Z749,(R Z4606 u56 56),Z749,Z749⟩,⟨(R u27 Z1566 27),Z5966,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2697 116),Z7502,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3817⟩,⟨⟨Z920,(R Z4784 u8 8),Z920,Z920⟩,⟨(R u37 Z1961 37),(R (R Z6412 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2942 121),Z4058⟩⟩,⟨⟨⟨Z186,Z4308,Z186,Z186⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5155 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),(R Z6943 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3283⟩,⟨⟨(R u74 Z593 74),Z4482,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1400 27),Z5492,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2519 121),Z7317,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3594⟩,⟨⟨Z771,Z4654,Z771,Z771⟩,⟨(R Z1629 u30 30),(R Z6047 u70 70),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2780,(R Z7565 u128 128),Z2780,Z2780⟩,Z3866⟩,⟨⟨(R u91 Z973 91),(R (R Z4845 u8 8) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u57 Z2067 57),(R (R Z6598 u99 99) u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2977 121),(R Z4106 u56 56)⟩⟩,⟨⟨⟨Z347,Z4360,Z347,Z347⟩,⟨Z1247,Z5192,Z1247,Z1247⟩,⟨(R Z2353 u38 38),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3384⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4526,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1499 u85 85),(R Z5671 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u116 Z2581 116),Z7399,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3694⟩,⟨⟨Z807,Z4702,Z807,Z807⟩,⟨(R Z1762 u66 66),(R (R Z6097 u70 70) u128 128),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2824,(R (R (R Z7602 u21 21) u85 85) u99 99),Z2824,Z2824⟩,(R Z3980 u8 8)⟩,⟨⟨(R u116 Z1022 116),(R Z4882 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z2157 108),(R Z6725 u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R (R Z3076 u44 44) u52 52),Z4164⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4396,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1329 u30 30),(R Z5353 u36 36),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2414,(R (R Z7003 u70 70) u99 99),Z2414,Z2414⟩,Z3463⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R Z4560 u36 36),(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 Z1543 94),(R Z5788 u36 36),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u116 Z2679 116),(R Z7463 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3757⟩,⟨⟨Z823,(R Z4753 u8 8),Z823,Z823⟩,⟨(R u101 Z1893 101),(R (R Z6297 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u116 Z2898 116),(R (R Z7770 u99 99) u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩,(R Z4016 u8 8)⟩,⟨⟨(R u94 Z1132 94),Z4988,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u108 Z2251 108),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3158,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨(R u108 Z2256 108),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3192⟩,⟨⟨(R u74 Z498 74),(R Z4408 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u94 (R u74 Z1350 74) 94),Z5401,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2427,(R Z7022 u70 70),Z2427,Z2427⟩,Z3489⟩,⟨⟨(R u94 Z713 94),(R Z4572 u36 36),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1548 94),Z5814,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 Z2685 116),(R Z7478 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3780⟩,⟨⟨Z829,(R Z4762 u8 8),Z829,Z829⟩,⟨(R u101 Z1898 101),Z6312,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2926 57),(R (R Z7796 u99 99) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4030 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4284,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u85 85),Z5101,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2273 108),(R (R (R Z6919 u21 21) u70 70) u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u91 Z555 91),(R Z4454 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),Z5475,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2451,(R (R Z7097 u21 21) u85 85),Z2451,Z2451⟩,Z3569⟩,⟨⟨Z755,Z4616,Z755,Z755⟩,⟨(R u91 Z1586 91),Z5990,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2708 37),Z7528,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3830⟩,⟨⟨(R Z933 u66 66),(R Z4804 u8 8),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1972 37),(R (R Z6430 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2949 57),Z4068⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4326,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1232,Z5165,Z1232,Z1232⟩,⟨(R u101 Z2317 101),(R Z6949 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3335⟩,⟨⟨(R u74 Z603 74),(R Z4500 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1421 91),(R Z5504 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2559,(R (R Z7326 u21 21) u85 85),Z2559,Z2559⟩,Z3616⟩,⟨⟨Z776,Z4666,Z776,Z776⟩,⟨(R u94 Z1646 94),(R Z6062 u70 70),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2794,(R (R Z7573 u21 21) u85 85),Z2794,Z2794⟩,Z3876⟩,⟨⟨Z985,(R (R Z4859 u8 8) u36 36),Z985,Z985⟩,⟨(R (R Z2140 u10 10) u44 44),Z6664,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4120⟩⟩,⟨⟨⟨Z384,Z4370,Z384,Z384⟩,⟨Z1253,(R Z5218 u56 56),Z1253,Z1253⟩,⟨Z2378,(R (R (R (R Z6970 u21 21) u70 70) u85 85) u128 128),Z2378,Z2378⟩,Z3432⟩,⟨⟨Z669,Z4536,Z669,Z669⟩,⟨(R u94 Z1531 94),(R Z5754 u36 36),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2594,(R (R Z7413 u21 21) u85 85),Z2594,Z2594⟩,Z3718⟩,⟨⟨Z812,(R Z4714 u56 56),Z812,Z812⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6146,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2841,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z2841,Z2841⟩,(R Z3990 u8 8)⟩,⟨⟨(R u116 Z1030 116),(R Z4891 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u74 Z2162 74),Z6734,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z3106 57),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4254,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,Z5081,Z1167,Z1167⟩,⟨(R u108 Z2260 108),Z6869,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4416,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1364 27),Z5448,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2432,(R Z7029 u70 70),Z2432,Z2432⟩,Z3512⟩,⟨⟨Z726,(R Z4580 u36 36),Z726,Z726⟩,⟨Z1553,(R Z5849 u56 56),Z1553,Z1553⟩,⟨(R u116 Z2690 116),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3789⟩,⟨⟨(R Z878 u85 85),(R Z4769 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1903 101),Z6364,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2931 121),(R (R Z7811 u104 104) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4294,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1200 u85 85),Z5136,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2278 37),(R Z6927 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3268⟩,⟨⟨Z565,Z4464,Z565,Z565⟩,⟨(R u91 Z1393 91),Z5481,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2465,(R (R Z7144 u99 99) u128 128),Z2465,Z2465⟩,Z3575⟩,⟨⟨Z760,(R Z4636 u56 56),Z760,Z760⟩,⟨(R u91 Z1597 91),Z6018,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2738 101),(R Z7543 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3854⟩,⟨⟨(R u27 Z941 27),(R Z4810 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1999 101),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2953 57),Z4080⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4336,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1237,(R Z5174 u56 56),Z1237,Z1237⟩,⟨Z2332,(R Z6954 u70 70),Z2332,Z2332⟩,Z3353⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4512,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1426 91),Z5508,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2565 u52 52),(R (R Z7362 u99 99) u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3642⟩,⟨⟨Z783,(R Z4678 u56 56),Z783,Z783⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6078 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2801,(R (R (R Z7589 u21 21) u85 85) u104 104),Z2801,Z2801⟩,Z3880⟩,⟨⟨(R Z1011 u52 52),(R (R Z4866 u8 8) u36 36),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6688 u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4146⟩⟩,⟨⟨⟨(R Z400 u70 70),Z4378,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5276 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2382,(R Z6979 u70 70),Z2382,Z2382⟩,Z3437⟩,⟨⟨Z675,Z4544,Z675,Z675⟩,⟨(R u94 Z1535 94),(R Z5767 u36 36),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u116 Z2624 116),(R (R Z7421 u21 21) u85 85),(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3724⟩,⟨⟨Z816,Z4722,Z816,Z816⟩,⟨(R u37 Z1879 37),Z6254,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2855,(R Z7644 u104 104),Z2855,Z2855⟩,(R Z4000 u8 8)⟩,⟨⟨(R u116 Z1035 116),(R (R Z4899 u8 8) u56 56),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z2193 u44 44),Z6794,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3124 57),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4264,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1173,Z5087,Z1173,Z1173⟩,⟨(R u108 Z2264 108),(R (R (R Z6888 u21 21) u70 70) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3211⟩,⟨⟨(R u27 Z518 27),Z4428,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),Z5453,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2437,(R (R Z7082 u21 21) u85 85),Z2437,Z2437⟩,Z3539⟩,⟨⟨Z735,(R Z4588 u36 36),Z735,Z735⟩,⟨(R u27 Z1560 27),(R Z5871 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2694 116),(R (R Z7498 u21 21) u85 85),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3811⟩,⟨⟨Z898,(R Z4781 u8 8),Z898,Z898⟩,⟨(R u101 Z1939 101),Z6392,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2939 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z172,Z4302,Z172,Z172⟩,⟨Z1206,(R Z5150 u36 36),Z1206,Z1206⟩,⟨(R u37 Z2291 37),(R Z6932 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3276⟩,⟨⟨(R Z590 u44 44),Z4472,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1397 27),Z5488,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2488,Z7308,Z2488,Z2488⟩,Z3589⟩,⟨⟨Z765,Z4646,Z765,Z765⟩,⟨Z1624,(R Z6044 u70 70),Z1624,Z1624⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7556 u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3861⟩,⟨⟨(R u91 Z967 91),(R Z4825 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6550,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2973 121),Z4090⟩⟩,⟨⟨⟨Z331,(R Z4354 u56 56),Z331,Z331⟩,⟨Z1244,(R Z5188 u56 56),Z1244,Z1244⟩,⟨Z2348,(R (R (R Z6959 u21 21) u70 70) u85 85),Z2348,Z2348⟩,Z3378⟩,⟨⟨(R u108 Z611 108),Z4520,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1470 u30 30),Z5557,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2578 116),Z7383,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3689⟩,⟨⟨(R Z799 u8 8),Z4692,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1755,(R Z6084 u70 70),Z1755,Z1755⟩,⟨Z2805,(R (R (R Z7596 u21 21) u85 85) u128 128),Z2805,Z2805⟩,Z3891⟩,⟨⟨(R Z1015 u52 52),(R Z4873 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u108 Z2154 108),(R (R (R Z6718 u21 21) u70 70) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3052,Z4156⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z4388,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1307,(R Z5323 u56 56),Z1307,Z1307⟩,⟨Z2395,(R Z6998 u70 70),Z2395,Z2395⟩,Z3446⟩,⟨⟨(R u74 Z698 74),Z4552,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u94 Z1540 94),(R Z5778 u36 36),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2675 116),Z7447,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3746⟩,⟨⟨Z820,Z4732,Z820,Z820⟩,⟨(R u101 Z1890 101),Z6286,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2886 116),(R Z7736 u99 99),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R Z4008 u8 8)⟩,⟨⟨Z1108,(R Z4903 u8 8),Z1108,Z1108⟩,⟨Z2209,(R Z6805 u128 128),Z2209,Z2209⟩,(R u121 Z3143 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4272,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1183,Z5096,Z1183,Z1183⟩,⟨(R u108 Z2268 108),(R Z6895 u70 70),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3251⟩,⟨⟨(R u91 Z544 91),Z4446,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2444,Z7089,Z2444,Z2444⟩,Z3563⟩,⟨⟨Z751,(R Z4608 u56 56),Z751,Z751⟩,⟨(R u27 Z1570 27),Z5974,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2698 116),(R Z7503 u99 99),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3818⟩,⟨⟨Z922,(R (R Z4789 u8 8) u36 36),Z922,Z922⟩,⟨(R u37 Z1962 37),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2945 121),Z4060⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4310,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5156 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2310 101),(R Z6944 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4486,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1401 27),Z5493,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2523 121),(R Z7319 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3595⟩,⟨⟨Z772,Z4656,Z772,Z772⟩,⟨(R u94 Z1634 94),(R Z6048 u70 70),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2781,(R (R Z7568 u21 21) u85 85),Z2781,Z2781⟩,Z3868⟩,⟨⟨(R u91 Z977 91),(R Z4846 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2076 57),(R (R Z6600 u99 99) u128 128),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2978 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨Z348,Z4362,Z348,Z348⟩,⟨Z1248,Z5193,Z1248,Z1248⟩,⟨Z2367,(R (R (R Z6965 u21 21) u70 70) u85 85),Z2367,Z2367⟩,Z3385⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4528,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u94 Z1527 94),(R Z5710 u36 36),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u116 Z2582 116),Z7401,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3696⟩,⟨⟨Z808,Z4704,Z808,Z808⟩,⟨(R Z1763 u66 66),(R (R Z6100 u70 70) u128 128),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2830 u56 56),(R (R (R Z7603 u21 21) u85 85) u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩,(R Z3982 u8 8)⟩,⟨⟨(R u116 Z1025 116),(R (R Z4885 u8 8) u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6726 u70 70),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R (R Z3077 u44 44) u52 52),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4400,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z5375 u36 36),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2415,(R (R Z7006 u70 70) u99 99),Z2415,Z2415⟩,Z3465⟩,⟨⟨(R u74 Z704 74),(R Z4562 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u94 Z1544 94),Z5796,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2680 116),(R Z7466 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3763⟩,⟨⟨Z824,(R Z4756 u8 8),Z824,Z824⟩,⟨(R u101 Z1894 101),(R (R Z6298 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7771 u99 99) u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,(R Z4022 u8 8)⟩,⟨⟨Z1134,(R Z5020 u36 36),Z1134,Z1134⟩,⟨(R u108 Z2252 108),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3172,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,Z5073,Z1154,Z1154⟩,⟨(R u108 Z2257 108),(R Z6839 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u94 Z3193 94)⟩,⟨⟨(R u74 Z501 74),Z4410,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u94 Z1351 94),(R Z5412 u56 56),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2429,(R Z7024 u70 70),Z2429,Z2429⟩,Z3508⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R (R Z4574 u36 36) u56 56),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u94 Z1549 94),Z5829,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u116 Z2686 116),(R Z7482 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3784⟩,⟨⟨(R u65 Z859 65),(R (R Z4764 u8 8) u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1899 101),Z6328,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2928 57),(R Z7803 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4286,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u85 85),(R Z5105 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2274 108),(R Z6920 u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u91 Z557 91),(R Z4456 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),Z5478,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2455,(R (R (R Z7099 u21 21) u85 85) u104 104),Z2455,Z2455⟩,Z3570⟩,⟨⟨Z757,Z4622,Z757,Z757⟩,⟨(R u91 Z1591 91),Z5992,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),(R Z7533 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3833⟩,⟨⟨(R Z934 u66 66),(R Z4805 u8 8),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1973 37),(R (R Z6438 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2950 57),Z4070⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4328,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1234,(R Z5168 u56 56),Z1234,Z1234⟩,⟨(R u101 Z2320 101),(R (R Z6950 u70 70) u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3337⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4504,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1422 91),(R Z5505 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2560,(R (R Z7330 u21 21) u85 85),Z2560,Z2560⟩,Z3619⟩,⟨⟨Z777,Z4668,Z777,Z777⟩,⟨Z1649,(R Z6064 u70 70),Z1649,Z1649⟩,⟨Z2795,(R (R Z7575 u21 21) u85 85),Z2795,Z2795⟩,Z3877⟩,⟨⟨Z989,(R (R Z4861 u8 8) u36 36),Z989,Z989⟩,⟨(R (R Z2141 u10 10) u44 44),Z6668,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u57 (R u27 Z3012 27) 57),Z4124⟩⟩,⟨⟨⟨Z385,Z4372,Z385,Z385⟩,⟨Z1254,Z5219,Z1254,Z1254⟩,⟨Z2379,(R Z6972 u70 70),Z2379,Z2379⟩,Z3433⟩,⟨⟨Z670,(R Z4538 u56 56),Z670,Z670⟩,⟨(R u94 Z1532 94),(R Z5755 u36 36),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2616 u52 52),(R (R (R Z7415 u21 21) u85 85) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3719⟩,⟨⟨Z813,(R Z4716 u56 56),Z813,Z813⟩,⟨(R u108 Z1859 108),(R Z6166 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2850,(R (R Z7618 u21 21) u85 85),Z2850,Z2850⟩,(R Z3992 u8 8)⟩,⟨⟨(R u116 Z1031 116),(R Z4892 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2170,Z6765,Z2170,Z2170⟩,(R u57 Z3112 57),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4256,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1168,(R Z5084 u56 56),Z1168,Z1168⟩,⟨(R u108 Z2261 108),Z6871,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u94 Z3203 94)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4420,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1365 27),(R Z5450 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2433,(R (R Z7030 u70 70) u128 128),Z2433,Z2433⟩,Z3515⟩,⟨⟨Z728,(R Z4582 u36 36),Z728,Z728⟩,⟨(R u27 Z1554 27),Z5850,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2691 116),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3791⟩,⟨⟨Z883,(R Z4776 u8 8),Z883,Z883⟩,⟨(R u101 Z1904 101),(R Z6370 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2934 121),(R Z7836 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4296,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1201,Z5137,Z1201,Z1201⟩,⟨(R u37 Z2281 37),(R Z6929 u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3270⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4466,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1394,Z5482,Z1394,Z1394⟩,⟨(R u108 Z2468 108),(R (R Z7294 u21 21) u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3577⟩,⟨⟨Z761,Z4640,Z761,Z761⟩,⟨(R u91 Z1598 91),(R Z6030 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2740 101),(R Z7544 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3858⟩,⟨⟨(R u27 Z945 27),(R Z4811 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z2000 101),Z6454,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2954 57),(R Z4082 u36 36)⟩⟩,⟨⟨⟨Z300,Z4342,Z300,Z300⟩,⟨Z1241,Z5177,Z1241,Z1241⟩,⟨Z2341,(R Z6956 u70 70),Z2341,Z2341⟩,Z3372⟩,⟨⟨Z608,(R Z4514 u36 36),Z608,Z608⟩,⟨(R u91 Z1427 91),Z5529,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u116 Z2568 116),(R Z7371 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3645⟩,⟨⟨Z789,Z4682,Z789,Z789⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6080 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2802,(R (R Z7591 u21 21) u85 85),Z2802,Z2802⟩,Z3881⟩,⟨⟨(R Z1012 u52 52),(R (R Z4867 u8 8) u36 36),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z2148,(R Z6713 u70 70),Z2148,Z2148⟩,(R u121 (R u91 Z3038 91) 121),Z4148⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u104 104),Z4380,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5315,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2388,(R (R Z6992 u70 70) u99 99),Z2388,Z2388⟩,Z3439⟩,⟨⟨Z680,Z4546,Z680,Z680⟩,⟨(R u94 Z1537 94),(R Z5772 u36 36),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u116 Z2627 116),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3735⟩,⟨⟨Z817,Z4724,Z817,Z817⟩,⟨(R u37 Z1885 37),Z6270,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2856,Z7646,Z2856,Z2856⟩,(R Z4002 u8 8)⟩,⟨⟨Z1036,(R (R Z4900 u8 8) u56 56),Z1036,Z1036⟩,⟨(R u108 Z2197 108),Z6800,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3132 121),Z4200⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4266,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1180,Z5090,Z1180,Z1180⟩,⟨(R u108 Z2265 108),(R Z6889 u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3219⟩,⟨⟨(R u27 Z522 27),(R Z4432 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z5457,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2438,Z7083,Z2438,Z2438⟩,Z3540⟩,⟨⟨Z739,Z4594,Z739,Z739⟩,⟨(R u27 Z1564 27),(R Z5954 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2695 116),(R (R Z7499 u21 21) u85 85),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3814⟩,⟨⟨Z901,(R Z4782 u8 8),Z901,Z901⟩,⟨(R u37 Z1959 37),(R (R Z6402 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2940 121),Z4052⟩⟩,⟨⟨⟨Z184,Z4304,Z184,Z184⟩,⟨Z1212,(R Z5151 u36 36),Z1212,Z1212⟩,⟨Z2299,(R (R (R Z6933 u21 21) u70 70) u85 85),Z2299,Z2299⟩,Z3277⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4476 u36 36),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1398 27),(R Z5490 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2490 57),Z7310,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3591⟩,⟨⟨Z768,Z4650,Z768,Z768⟩,⟨Z1626,(R Z6045 u70 70),Z1626,Z1626⟩,⟨(R (R Z2777 u38 38) u56 56),Z7558,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3862⟩,⟨⟨(R u91 Z970 91),(R Z4842 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6558,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2974 121),Z4094⟩⟩,⟨⟨⟨Z334,(R Z4356 u56 56),Z334,Z334⟩,⟨Z1245,(R Z5189 u56 56),Z1245,Z1245⟩,⟨(R Z2350 u38 38),(R (R (R Z6961 u21 21) u70 70) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3380⟩,⟨⟨Z618,Z4522,Z618,Z618⟩,⟨(R u94 Z1476 94),Z5570,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u116 Z2579 116),Z7386,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3690⟩,⟨⟨Z800,(R Z4694 u56 56),Z800,Z800⟩,⟨(R Z1760 u66 66),(R Z6092 u70 70),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2806,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z2806,Z2806⟩,(R Z3974 u8 8)⟩,⟨⟨Z1018,(R Z4874 u8 8),Z1018,Z1018⟩,⟨(R u108 Z2155 108),(R Z6719 u70 70),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R (R Z3073 u44 44) u52 52),Z4160⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4392,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1322,Z5325,Z1322,Z1322⟩,⟨Z2401,(R Z6999 u70 70),Z2401,Z2401⟩,Z3456⟩,⟨⟨(R u94 Z700 94),(R Z4556 u36 36),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1541 94),(R Z5782 u36 36),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2677 116),(R (R Z7460 u99 99) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3749⟩,⟨⟨Z821,(R (R Z4747 u8 8) u56 56),Z821,Z821⟩,⟨(R u101 Z1891 101),Z6288,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2889,(R (R Z7740 u99 99) u128 128),Z2889,Z2889⟩,(R (R Z4010 u8 8) u36 36)⟩,⟨⟨Z1111,(R Z4917 u56 56),Z1111,Z1111⟩,⟨(R Z2222 u99 99),(R (R Z6806 u21 21) u85 85),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u121 Z3144 121),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z4274 u36 36),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1184,(R Z5098 u56 56),Z1184,Z1184⟩,⟨(R u108 Z2269 108),(R Z6896 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3257⟩,⟨⟨(R u91 Z546 91),Z4448,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),(R Z5472 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2445,Z7090,Z2445,Z2445⟩,Z3564⟩,⟨⟨Z752,Z4610,Z752,Z752⟩,⟨(R u91 Z1580 91),Z5976,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2699 116),Z7509,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3820⟩,⟨⟨Z924,(R Z4796 u8 8),Z924,Z924⟩,⟨(R u37 Z1969 37),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2946,Z4062⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4312,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1229,Z5159,Z1229,Z1229⟩,⟨(R u101 Z2311 101),(R (R Z6945 u70 70) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3288 u56 56)⟩,⟨⟨Z596,Z4488,Z596,Z596⟩,⟨(R u27 Z1402 27),Z5496,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2537,(R (R Z7320 u21 21) u85 85),Z2537,Z2537⟩,Z3596⟩,⟨⟨Z773,(R Z4658 u56 56),Z773,Z773⟩,⟨(R u94 Z1635 94),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2790,(R (R (R Z7569 u21 21) u85 85) u99 99),Z2790,Z2790⟩,Z3873⟩,⟨⟨(R u91 Z979 91),(R Z4847 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2106 121),(R Z6608 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2979 121),Z4112⟩⟩,⟨⟨⟨Z349,Z4364,Z349,Z349⟩,⟨Z1249,Z5213,Z1249,Z1249⟩,⟨Z2371,(R (R (R Z6966 u21 21) u70 70) u85 85),Z2371,Z2371⟩,Z3386⟩,⟨⟨Z665,Z4530,Z665,Z665⟩,⟨(R u94 Z1528 94),(R Z5747 u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u116 Z2583 116),(R Z7403 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3708⟩,⟨⟨Z809,Z4708,Z809,Z809⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R Z6118 u21 21) u85 85),(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,⟨Z2837,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z2837,Z2837⟩,(R Z3984 u8 8)⟩,⟨⟨Z1027,(R Z4886 u8 8),Z1027,Z1027⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6728 u70 70),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u116 (R u108 Z3092 108) 116),Z4180⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4402,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1331 u10 10),(R Z5381 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2418,(R (R (R Z7008 u70 70) u99 99) u128 128),Z2418,Z2418⟩,Z3469⟩,⟨⟨(R u94 Z707 94),(R Z4564 u36 36),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1545 94),Z5799,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2681 116),(R (R Z7467 u104 104) u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3764⟩,⟨⟨Z826,(R (R Z4758 u8 8) u36 36),Z826,Z826⟩,⟨(R u101 Z1895 101),(R (R Z6300 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2915 57),(R (R Z7773 u99 99) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4024 u8 8)⟩,⟨⟨(R u94 Z1136 94),Z5065,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u108 Z2253 108),(R (R Z6812 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3175,(R Z4238 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1156,Z5076,Z1156,Z1156⟩,⟨(R u108 Z2258 108),(R (R Z6855 u99 99) u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u94 Z3194 94)⟩,⟨⟨(R u74 Z504 74),Z4412,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u94 (R u74 Z1352 74) 94),Z5424,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2430,(R Z7025 u70 70),Z2430,Z2430⟩,Z3509⟩,⟨⟨Z724,(R (R Z4576 u36 36) u56 56),Z724,Z724⟩,⟨(R u94 Z1550 94),Z5841,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u116 Z2687 116),(R (R Z7489 u21 21) u85 85),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3786⟩,⟨⟨(R u65 Z866 65),(R Z4765 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1901 101),(R (R Z6350 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2929 57),(R Z7805 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4034 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4288,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u85 85),(R Z5134 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2275 108),(R Z6922 u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3265⟩,⟨⟨(R u91 Z558 91),Z4460,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),Z5479,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2457 u44 44),(R Z7128 u99 99),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3572⟩,⟨⟨Z758,Z4624,Z758,Z758⟩,⟨(R u91 Z1592 91),(R Z5994 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),(R Z7536 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3835⟩,⟨⟨(R Z935 u66 66),(R Z4806 u8 8),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1974 37),(R (R Z6442 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2951 57),Z4074⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4330 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1235,Z5171,Z1235,Z1235⟩,⟨(R u101 Z2322 101),(R (R Z6951 u70 70) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3339⟩,⟨⟨(R u74 Z605 74),Z4506,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1423 91),Z5506,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2562 u52 52),(R Z7354 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3620⟩,⟨⟨Z778,Z4670,Z778,Z778⟩,⟨(R Z1657 u128 128),(R (R Z6066 u70 70) u99 99),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2797,(R (R (R Z7577 u21 21) u85 85) u128 128),Z2797,Z2797⟩,Z3878⟩,⟨⟨Z1000,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1000,Z1000⟩,⟨(R u108 Z2144 108),(R Z6670 u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 (R u27 Z3014 27) 57),Z4128⟩⟩,⟨⟨⟨Z387,Z4374,Z387,Z387⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5220,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2380,(R (R Z6973 u70 70) u99 99),Z2380,Z2380⟩,Z3434⟩,⟨⟨Z671,(R Z4540 u56 56),Z671,Z671⟩,⟨(R u94 Z1533 94),(R Z5759 u36 36),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2618 u52 52),(R (R Z7417 u21 21) u85 85),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3721⟩,⟨⟨Z814,(R Z4718 u56 56),Z814,Z814⟩,⟨(R u116 Z1860 116),Z6238,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2853,(R (R Z7620 u21 21) u85 85),Z2853,Z2853⟩,(R Z3994 u8 8)⟩,⟨⟨(R u116 Z1033 116),(R Z4895 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z2181,(R (R Z6780 u21 21) u85 85),Z2181,Z2181⟩,(R u57 Z3117 57),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4258,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1169 u21 21),Z5085,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2262 108),(R Z6885 u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u94 Z3204 94)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4422,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1377 27),Z5451,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2434,(R Z7034 u70 70),Z2434,Z2434⟩,Z3536⟩,⟨⟨Z729,(R Z4584 u36 36),Z729,Z729⟩,⟨(R u27 Z1558 27),(R Z5869 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2692 116),(R (R Z7495 u21 21) u85 85),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3792⟩,⟨⟨Z894,(R Z4777 u8 8),Z894,Z894⟩,⟨(R u101 Z1936 101),Z6378,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2935 121),(R Z4042 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z4298 u56 56),Z141,Z141⟩,⟨Z1202,(R Z5144 u56 56),Z1202,Z1202⟩,⟨(R u37 Z2284 37),(R Z6930 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3271⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4468,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),Z5485,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2474 108),Z7297,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3578⟩,⟨⟨Z763,Z4642,Z763,Z763⟩,⟨Z1606,(R Z6038 u70 70),Z1606,Z1606⟩,⟨Z2753,Z7552,Z2753,Z2753⟩,Z3859⟩,⟨⟨(R u27 Z954 27),(R Z4812 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6456,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u57 Z2955 57),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z4344,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1242,Z5181,Z1242,Z1242⟩,⟨Z2342,(R Z6957 u70 70),Z2342,Z2342⟩,Z3373⟩,⟨⟨(R u108 Z609 108),(R Z4516 u36 36),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1428 91),(R Z5550 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u116 Z2570 116),(R Z7372 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3661⟩,⟨⟨Z790,Z4684,Z790,Z790⟩,⟨Z1712,(R Z6081 u70 70),Z1712,Z1712⟩,⟨Z2803,(R (R Z7594 u21 21) u85 85),Z2803,Z2803⟩,Z3882⟩,⟨⟨(R Z1013 u52 52),(R Z4869 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u74 Z2150 74),(R Z6715 u70 70),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R (R Z402 u70 70) u104 104),(R Z4382 u36 36),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5318,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2389,(R Z6995 u70 70),Z2389,Z2389⟩,Z3441⟩,⟨⟨Z686,Z4548,Z686,Z686⟩,⟨(R u94 Z1538 94),(R Z5773 u36 36),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2646 u99 99),(R Z7444 u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3742⟩,⟨⟨Z818,Z4728,Z818,Z818⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6272,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2857,(R (R Z7733 u99 99) u104 104),Z2857,Z2857⟩,(R Z4004 u8 8)⟩,⟨⟨Z1095,(R Z4901 u8 8),Z1095,Z1095⟩,⟨(R u108 Z2200 108),Z6803,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z3138 121),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4268,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1181,Z5093,Z1181,Z1181⟩,⟨(R u108 Z2266 108),(R Z6891 u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3234⟩,⟨⟨(R u27 Z531 27),Z4442,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),(R Z5460 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2439,Z7085,Z2439,Z2439⟩,Z3545⟩,⟨⟨Z747,Z4598,Z747,Z747⟩,⟨(R u27 Z1565 27),(R Z5956 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2696 116),(R (R (R Z7500 u21 21) u85 85) u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3816⟩,⟨⟨(R Z905 u17 17),(R Z4783 u8 8),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u37 Z1960 37),(R (R Z6410 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2941 121),Z4054⟩⟩,⟨⟨⟨Z185,Z4306,Z185,Z185⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5153 u36 36) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),(R Z6936 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3280⟩,⟨⟨(R u74 Z592 74),Z4478,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1399 27),Z5491,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2516 121),Z7314,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3593⟩,⟨⟨Z770,Z4652,Z770,Z770⟩,⟨(R Z1627 u30 30),(R Z6046 u70 70),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7564,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3863⟩,⟨⟨(R u91 Z971 91),(R Z4843 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6564,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2976 121),Z4096⟩⟩,⟨⟨⟨Z335,Z4358,Z335,Z335⟩,⟨Z1246,Z5190,Z1246,Z1246⟩,⟨(R Z2351 u38 38),(R (R (R (R Z6962 u21 21) u70 70) u85 85) u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3382⟩,⟨⟨Z621,Z4524,Z621,Z621⟩,⟨(R u94 Z1483 94),(R Z5616 u36 36),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u116 Z2580 116),(R (R Z7398 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3691⟩,⟨⟨(R Z801 u8 8),Z4700,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1761 u66 66),(R Z6096 u70 70),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2819,(R (R (R Z7599 u21 21) u85 85) u99 99),Z2819,Z2819⟩,(R Z3976 u8 8)⟩,⟨⟨(R u116 Z1019 116),(R Z4876 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6721 u70 70),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R Z3074 u52 52),Z4162⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4394,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1328 u10 10) u30 30),Z5326,(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨Z2404,(R (R Z7000 u70 70) u128 128),Z2404,Z2404⟩,Z3460⟩,⟨⟨Z701,(R Z4558 u36 36),Z701,Z701⟩,⟨(R u94 Z1542 94),(R (R Z5785 u36 36) u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 Z2678 116),(R Z7462 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3756⟩,⟨⟨Z822,(R Z4752 u8 8),Z822,Z822⟩,⟨(R u101 Z1892 101),Z6294,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2892 116),(R Z7742 u104 104),(R u116 Z2892 116),(R u116 Z2892 116)⟩,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z1114,(R Z4962 u56 56),Z1114,Z1114⟩,⟨(R u108 Z2250 108),(R (R Z6808 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3155,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z4276 u36 36),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1193,Z5099,Z1193,Z1193⟩,⟨(R u108 Z2271 108),(R Z6898 u70 70),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u91 Z550 91),Z4450,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1385 91),Z5473,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2449,Z7092,Z2449,Z2449⟩,Z3566⟩,⟨⟨Z753,Z4612,Z753,Z753⟩,⟨(R u91 Z1584 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2703 37),Z7525,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3823⟩,⟨⟨(R Z930 u66 66),(R Z4801 u8 8),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1970 37),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2947 57),Z4064⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4316,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1230,(R Z5161 u56 56),Z1230,Z1230⟩,⟨(R u101 Z2313 101),(R (R (R Z6946 u21 21) u70 70) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3331⟩,⟨⟨(R u108 Z600 108),Z4494,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1403 27),Z5497,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2541,(R (R Z7322 u21 21) u85 85),Z2541,Z2541⟩,Z3613⟩,⟨⟨Z774,(R Z4660 u56 56),Z774,Z774⟩,⟨Z1640,(R (R (R Z6052 u21 21) u70 70) u85 85),Z1640,Z1640⟩,⟨Z2791,(R (R (R Z7570 u21 21) u85 85) u104 104),Z2791,Z2791⟩,Z3874⟩,⟨⟨(R u91 Z980 91),(R Z4848 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2112,Z6654,Z2112,Z2112⟩,(R u121 Z2981 121),Z4114⟩⟩,⟨⟨⟨Z350,Z4366,Z350,Z350⟩,⟨Z1250,Z5214,Z1250,Z1250⟩,⟨Z2376,(R (R (R Z6968 u21 21) u70 70) u85 85),Z2376,Z2376⟩,Z3388⟩,⟨⟨Z666,Z4532,Z666,Z666⟩,⟨(R u94 Z1529 94),(R Z5748 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2586,Z7405,Z2586,Z2586⟩,Z3713⟩,⟨⟨Z810,(R Z4710 u56 56),Z810,Z810⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),Z6130,(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,⟨Z2839,(R (R (R Z7606 u21 21) u85 85) u104 104),Z2839,Z2839⟩,(R Z3986 u8 8)⟩,⟨⟨(R u116 Z1028 116),(R Z4887 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2160,(R Z6729 u70 70),Z2160,Z2160⟩,(R u116 (R u108 Z3098 108) 116),Z4182⟩⟩,⟨⟨⟨(R u74 Z488 74),Z4404,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u94 Z1344 94),Z5383,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2420,(R (R Z7010 u70 70) u104 104),Z2420,Z2420⟩,Z3472⟩,⟨⟨(R u94 (R u74 Z709 74) 94),(R Z4566 u36 36),(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u94 Z1546 94),Z5805,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2682 116),Z7474,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3775⟩,⟨⟨Z827,(R Z4759 u8 8),Z827,Z827⟩,⟨(R u101 Z1896 101),Z6301,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2916 57),(R (R (R Z7775 u99 99) u104 104) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4026 u8 8)⟩,⟨⟨(R u94 Z1139 94),Z5066,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2254 108),(R (R Z6813 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3181 u30 30),(R Z4240 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21115 ok21115)
