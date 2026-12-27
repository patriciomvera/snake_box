import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s33966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590849) (lf 6936696432321592819738) (lf 57349)) (node (lf 105014166282383) (lf 954870333990141982) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 8412724189696705167388) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621479582) (lf 120958292295748) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 9740205152083657170950) (lf 3408153) (lf 990888681219162148) (lf 9740205152083657170950)) (node (lf 3154452519) (lf 954873085252239432) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 8855301941074556616748) (lf 17114325151) (lf 17114325151)) (node (lf 8121016361) (lf 84671522357256) (lf 8121016361) (lf 8121016361))) (node (node (lf 99516071190661) (lf 3195211) (lf 122060555403356) (lf 99516071190661)) (node (lf 61026184060943) (lf 123155772080156) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528713) (lf 8855473108646722584676) (lf 4899528713) (lf 4899528713)) (node (lf 7584210993) (lf 8781370831999322030092) (lf 7584210993) (lf 7584210993))) (node (node (lf 18143888236557) (lf 3416479) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568025198314593337364) (lf 138551351017536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 1071955127135223822) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477880) (lf 8191075022739054264334) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1335429) (lf 141304358969537) (lf 999883785980379162) (lf 1335429)) (node (lf 35736342749213) (lf 1116999921246863400) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714816837451367415836) (lf 8855464062964560855070) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101321377) (lf 15972810803) (lf 15101321377) (lf 15101321377))) (node (node (lf 1206980094170578948) (lf 3293473) (lf 14898937892) (lf 1206980094170578948)) (node (lf 2751782921) (lf 1144030866671910996) (lf 2751782921) (lf 2751782921)) (node (lf 141300197744829) (lf 9150620983040286703660) (lf 141300197744829) (lf 141300197744829)) (node (lf 909419) (lf 1152996279987765256) (lf 909419) (lf 909419))) (node (node (lf 10268893319) (lf 3195229) (lf 10268893319) (lf 10268893319)) (node (lf 16040583343) (lf 94569274638376) (lf 16040583343) (lf 16040583343)) (node (lf 5302181903) (lf 806222407751811080) (lf 5302181903) (lf 5302181903)) (node (lf 2007251) (lf 846753700323491852) (lf 2007251) (lf 2007251))) (node (node (lf 51129237020685) (lf 13087653934) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564851) (lf 125359358771296) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 12013748250) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 9530015758) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 9482770506746634698944) (lf 990879885126041632) (lf 4630618117)) (node (lf 123705863954589) (lf 1116999921649516590) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472877) (lf 7822257249148155150376) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778806341) (lf 5460866824533992112136) (lf 6778806341) (lf 6778806341))) (node (node (lf 96217938911367) (lf 3522869) (lf 140749300564016) (lf 96217938911367)) (node (lf 12550791341) (lf 1080989267981631588) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933595545760) (lf 9150539925943575281722) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1639371844128374828) (lf 8781641045777941495816) (lf 1639371844128374828) (lf 1639371844128374828))) (node (node (lf 88520954929301) (lf 3342691) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124826914795126824) (lf 105564659515436) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916691) (lf 806222408020246540) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 120955675049996) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914654638229) (lf 17047249022) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362543129) (lf 139654620758136) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 1153057305031344160) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664395965) (lf 8117261028144852451348) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9597689991) (lf 3178765) (lf 1071944679626932256) (lf 9597689991)) (node (lf 10699552943005363372067) (lf 963877535123947578) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523358271) (lf 9371972902526925963304) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 78074452492296) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3375425) (lf 14764703812) (lf 1220629)) (node (lf 33538393350157) (lf 94568200896536) (lf 33538393350157) (lf 33538393350157)) (node (lf 11953940565910645915652) (lf 9150611991234194735176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203907735783) (lf 5903651734897633214476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590831888008332066826) (lf 3342703) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1080961229026328744) (lf 116560312827956) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 121510330785941) (lf 9396215820) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040562678857908) (lf 81373390077966) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022454287) (lf 878288799225069596) (lf 18144022454287) (lf 18144022454287)) (node (lf 11584834534455804051482) (lf 8486258964412544385052) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690001951) (lf 12013928496) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099733975230) (lf 96766955749396) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548869) (lf 70926621089889) (lf 846761396367818778) (lf 548869)) (node (lf 122606218076303) (lf 1144021518340046878) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064438813) (lf 8486529180390187106332) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329693) (lf 130853897093188) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 110512261111941) (lf 3162395) (lf 990895278289027108) (lf 110512261111941)) (node (lf 11342766243) (lf 1035937878545055816) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 8412616112101741101100) (lf 70922862567473) (lf 70922862567473)) (node (lf 7584129065) (lf 9445426594857286320136) (lf 7584129065) (lf 7584129065))) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 140752387571806) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 138548935098396) (lf 11879702695) (lf 11879702695)) (node (lf 745551) (lf 9150666049822886068324) (lf 745551) (lf 745551)) (node (lf 8657969201) (lf 76970377641996) (lf 8657969201) (lf 8657969201))) (node (node (lf 33537051025429) (lf 3383707) (lf 33537051025429) (lf 33537051025429)) (node (lf 846777897163571348) (lf 125357748158536) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6241869907) (lf 806241100255068180) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 78069889269774) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597575) (lf 141304224751841) (lf 120956614574106) (lf 1597575)) (node (lf 53330676293663) (lf 878307491996762156) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 8264916056523206393896) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345474209) (lf 17180917811) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 95118293049477) (lf 3309861) (lf 1153042459476590628) (lf 95118293049477)) (node (lf 2751766537) (lf 1117010368419266646) (lf 2751766537) (lf 2751766537)) (node (lf 106115557171377) (lf 9372062976718496792620) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846282987) (lf 8781442887394336833544) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3342685) (lf 10671546503) (lf 10671546503)) (node (lf 8781505959783715618958) (lf 105564391079976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16175079625) (lf 98415417786376) (lf 16175079625) (lf 16175079625)) (node (lf 2023603) (lf 8781496932788888633356) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663781805736280076) (lf 13423370312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564823) (lf 139653010145376) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 1153057304628690970) (lf 1810525) (lf 1810525)) (node (lf 8658067517) (lf 120955809267726) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 7305703374689027883040) (lf 9463472261)) (node (lf 106113677893785) (lf 900827139937992756) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971869) (lf 8412580081105698816040) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778560549) (lf 6936606350433440595976) (lf 6778560549) (lf 6778560549))) (node (node (lf 95668115988614) (lf 3506487) (lf 990895278289092668) (lf 95668115988614)) (node (lf 12550791331) (lf 1080990367493259366) (lf 12550791331) (lf 12550791331)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 9445804897225986129928) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349909) (lf 3178861) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318524526761) (lf 123156845821996) (lf 97318524526761) (lf 97318524526761)) (node (lf 8043744303020015894674) (lf 806232303625043980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 8191345237617185357836) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719763613) (lf 878304192119652376) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120639513) (lf 6346436649659320827928) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 12013043748) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606779068) (lf 720657308803399700) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 10134610055) (lf 3293453) (lf 120957017227296) (lf 10134610055)) (node (lf 29139809902627) (lf 1116999922454822970) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228243487) (lf 9371981909726180720680) (lf 4228243487) (lf 4228243487)) (node (lf 1108016365720846502) (lf 6493920521460625080328) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46732801187861) (lf 3547567) (lf 999920069864292420) (lf 46732801187861)) (node (lf 4094009381) (lf 131951596797976) (lf 4094009381) (lf 4094009381)) (node (lf 98530627489893313900199942) (lf 8412724220483030745172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773485231) (lf 7305604284502109274124) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421711769747) (lf 3506547) (lf 87421711769747) (lf 87421711769747)) (node (lf 434227) (lf 123157785346106) (lf 434227) (lf 434227)) (node (lf 134154714497172) (lf 1112511163147206668) (lf 134154714497172) (lf 134154714497172)) (node (lf 974935) (lf 693632410356760590) (lf 974935) (lf 974935))) (node (node (lf 52229017165839) (lf 954870333855924252) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819341499) (lf 9150359765465805717532) (lf 12819341499) (lf 12819341499)) (node (lf 105785658228184424664121374) (lf 891816092325429308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841401) (lf 9932668948) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 155659) (lf 116061638510497148659695712) (lf 1071941381091786778) (lf 155659)) (node (lf 7010483411371519295630) (lf 878307491728326696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977629) (lf 9298275991627431346204) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 1112511167039520838) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 900812293645844612) (lf 3293467) (lf 120952453627940) (lf 900812293645844612)) (node (lf 11745419427) (lf 1144024269602144328) (lf 11745419427) (lf 11745419427)) (node (lf 96716463925156082222497824) (lf 8412679162496524402732) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121098313) (lf 87970057289736) (lf 8121098313) (lf 8121098313))) (node (node (lf 7822230220957885309060) (lf 3424597) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318524477583) (lf 105563719991326) (lf 97318524477583) (lf 97318524477583)) (node (lf 876635) (lf 9372081021903331885156) (lf 876635) (lf 876635)) (node (lf 16175194289) (lf 999876089398722572) (lf 16175194289) (lf 16175194289))) (node (node (lf 51131384569883) (lf 3277185) (lf 51131384569883) (lf 51131384569883)) (node (lf 1098981675319574676) (lf 123159530176596) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6376087579) (lf 135799618699284) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 1152999578522648590) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 873787397950718084) (lf 141304224555201) (lf 8191345245313766752282) (lf 873787397950718084)) (node (lf 53330676293657) (lf 1026927928967725100) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 9150359772062875484200) (lf 139100906021045) (lf 139100906021045)) (node (lf 106993846205060452603936802) (lf 1112511168515915868) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 11544002701) (lf 3211569) (lf 103365904662576) (lf 11544002701)) (node (lf 101716705222793) (lf 1035951072684589152) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728433) (lf 7822284277342989189172) (lf 141300197728433) (lf 141300197728433)) (node (lf 8389533803) (lf 8781496930589865377800) (lf 8389533803) (lf 8389533803))) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 126455112319016) (lf 62125695688745) (lf 62125695688745)) (node (lf 1966304) (lf 1112492471180820488) (lf 1966304) (lf 1966304)) (node (lf 1859795) (lf 999876089398984716) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 15033983072) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023575) (lf 138553766936676) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 792721503333777440) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389369917) (lf 9445723835731228196878) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 846764695439769632) (lf 1006706695)) (node (lf 864779649745649816) (lf 1035935128759353396) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401697948) (lf 9150485872852442087464) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16376439010) (lf 9445363544462503018504) (lf 16376439010) (lf 16376439010))) (node (node (lf 1812127763) (lf 3440955) (lf 122058407919676) (lf 1812127763)) (node (lf 128654538801314) (lf 1117024662070427760) (lf 128654538801314) (lf 128654538801314)) (node (lf 1630403) (lf 9298239982621621616704) (lf 1630403) (lf 1630403)) (node (lf 69826438291503) (lf 5903624713299868942348) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 720660063086346376) (lf 3309933) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030849705) (lf 138550008840236) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 806241099718197260) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 9445732841830971326476) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730829) (lf 963877532842246168) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711622837) (lf 8264852999531353325596) (lf 16711622837) (lf 16711622837)) (node (lf 139103053717661) (lf 974884) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023726687) (lf 8781370836397368541204) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13356032135) (lf 3244303) (lf 8191345248612301635616) (lf 13356032135)) (node (lf 55528894341157) (lf 963877535526600768) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 6862999537914772619308) (lf 12953575599) (lf 12953575599)) (node (lf 7584145509) (lf 81372987424776) (lf 7584145509) (lf 7584145509))) (node (node (lf 83418980840616371454885892) (lf 3260741) (lf 1153043558988234820) (lf 83418980840616371454885892)) (node (lf 11879686285) (lf 94568469331996) (lf 11879686285) (lf 11879686285)) (node (lf 127008023044231) (lf 8486529217773582450784) (lf 127008023044231) (lf 127008023044231)) (node (lf 1144046262788374702) (lf 8781343810401557757964) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 120409073901723) (lf 3424633) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482931) (lf 139650460008506) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 1153057303689166860) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 84671925010446) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550798358) (lf 1035935127148740636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 138001394393243) (lf 8412553052910864777244) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025195679) (lf 1071960077420576828) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023808625) (lf 8117459186528457113620) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 548899) (lf 141304359002337) (lf 103364428267546) (lf 548899)) (node (lf 8191210140627843072142) (lf 1008913530189774888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 8412471989217083588638) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321437) (lf 14764925020) (lf 15101321437) (lf 15101321437))) (node (node (lf 106507) (lf 3490079) (lf 990900775847247908) (lf 106507)) (node (lf 15503515783) (lf 1035944475614822484) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268019740704) (lf 8855464070661142249516) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282160192310947151912) (lf 74771354386440) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 5838675991) (lf 3408215) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221903) (lf 125354929586206) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925339) (lf 9372063014101892137072) (lf 1925339) (lf 1925339)) (node (lf 111830139851395718072385586) (lf 792710504794947596) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477261) (lf 13087522846) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564857) (lf 138552693194836) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 135800021090330) (lf 16846135515) (lf 16846135515)) (node (lf 17114816699) (lf 846754799835119630) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483101701) (lf 141303419248833) (lf 846764694902702112) (lf 2483101701)) (node (lf 10625756967207516225560) (lf 878307492130979886) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138605) (lf 7084360464600666636328) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 1153057309057876060) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593097067773902854) (lf 3375413) (lf 108863462883376) (lf 9961593097067773902854)) (node (lf 101166412513416) (lf 1144037459110920203) (lf 101166412513416) (lf 101166412513416)) (node (lf 141300197695649) (lf 9371972909123995729972) (lf 141300197695649) (lf 141300197695649)) (node (lf 8389533797) (lf 120955406614536) (lf 8389533797) (lf 8389533797))) (node (node (lf 31337759285257) (lf 3490145) (lf 31337759285257) (lf 31337759285257)) (node (lf 62126769446957) (lf 139649252048936) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933395) (lf 1071955126732570632) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 8117459182130410602508) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186381) (lf 16107724912) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825639465) (lf 136355548954736) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861204) (lf 16577200160) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067049149) (lf 6936669407425293664276) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 891800691847757856) (lf 1543626759)) (node (lf 1008911880453062808) (lf 1144021519816441908) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1564735) (lf 8486529186987256873000) (lf 1564735) (lf 1564735)) (node (lf 1999077) (lf 639585916293333000) (lf 1999077) (lf 1999077))) (node (node (lf 14161191059) (lf 3277117) (lf 8781641074365243818044) (lf 14161191059)) (node (lf 1417261) (lf 1144050657881211000) (lf 1417261) (lf 1417261)) (node (lf 11953940565910847266882) (lf 8412670170690432434248) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 110621361578709332567638062) (lf 81373255860236) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 828750302635262088) (lf 3244399) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132504104607917) (lf 131953073193006) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135043605) (lf 891811141905858572) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 666610812592488462) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414157133615939724) (lf 1080971123154092056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416524441) (lf 6862945485923151052828) (lf 12416524441) (lf 12416524441)) (node (lf 1135028616763703452) (lf 122057803939876) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304358887647) (lf 81368424153108) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9740061028098481635332) (lf 3391763) (lf 9445804910420125663264) (lf 9740061028098481635332)) (node (lf 88255274414894044026257412) (lf 1080971125838446656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 7084387488397454164012) (lf 12819325087) (lf 12819325087)) (node (lf 8121098343) (lf 9445399573259522048008) (lf 8121098343) (lf 8121098343))) (node (node (lf 117108525670547) (lf 3211591) (lf 130855172161606) (lf 117108525670547)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 1035945575395639430) (lf 9150666047623862812768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 925807) (lf 6936696424625011425292) (lf 925807) (lf 925807))) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482805) (lf 125357211287616) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 9529876494) (lf 122609976533143) (lf 122609976533143)) (node (lf 140754200477940) (lf 6493974567954688507918) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 105014166282395) (lf 1144021518205829148) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 9150485866255372320796) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 1466436) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023743041) (lf 140747421515796) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 90117) (lf 70926889525345) (lf 87971265249306) (lf 90117)) (node (lf 122606352326799) (lf 1026927928028200990) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 9150593952646429409308) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465621446814) (lf 120954265763908) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 9740205152083657170948) (lf 3424537) (lf 1071953475719790628) (lf 9740205152083657170948)) (node (lf 6912548903) (lf 963880284506996808) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 6912811049) (lf 8117261021547782684680) (lf 6912811049) (lf 6912811049))) (node (node (lf 117110136316053) (lf 3244363) (lf 130856648556636) (lf 117110136316053)) (node (lf 61026049777679) (lf 125354795368476) (lf 61026049777679) (lf 61026049777679)) (node (lf 4899512329) (lf 9150621013826612281444) (lf 4899512329) (lf 4899512329)) (node (lf 70926084202545) (lf 9445453618654073847820) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 33537319477275) (lf 3441021) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568007182266614972436) (lf 139650862661696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 1153057303823384590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 9445453619753585475598) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597573) (lf 141304358904001) (lf 1071941381092048922) (lf 1597573)) (node (lf 53328528793629) (lf 1135014319756378152) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714830349899516968988) (lf 6641602578033813061672) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490593) (lf 15973376110) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1206988890263601156) (lf 3391779) (lf 15972810788) (lf 1206988890263601156)) (node (lf 26940786647049) (lf 1026938375871692886) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691323553) (lf 9298239971626505338924) (lf 106115691323553) (lf 106115691323553)) (node (lf 876643) (lf 96766150443016) (lf 876643) (lf 876643))) (node (node (lf 14429659287) (lf 3244381) (lf 14429659287) (lf 14429659287)) (node (lf 16040452239) (lf 95668786282536) (lf 16040452239) (lf 16040452239)) (node (lf 7449862223) (lf 806225706286743560) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 7305757406889440149516) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569877) (lf 13087703092) (lf 51131384569877) (lf 51131384569877)) (node (lf 1466535) (lf 126458870415456) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 10335739930) (lf 14698569883) (lf 14698569883)) (node (lf 8658067579) (lf 1071934784022282254) (lf 8658067579) (lf 8658067579)))) (node (node (node (lf 2483200005) (lf 9482770504547611443392) (lf 1071944679626670112) (lf 2483200005)) (node (lf 106113677910169) (lf 1135014320159031342) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472861) (lf 8412553059507934543912) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778806309) (lf 5682227753418909384712) (lf 6778806309) (lf 6778806309))) (node (node (lf 10604372102) (lf 3359031) (lf 8191345257408394657840) (lf 10604372102)) (node (lf 15772016813) (lf 1117018065000661092) (lf 15772016813) (lf 15772016813)) (node (lf 9445602264933595480224) (lf 8486529196882861523002) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1639378441600843820) (lf 9445723832432693313544) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 84122774184073) (lf 3178857) (lf 84122774184073) (lf 84122774184073)) (node (lf 11216124835161333678124) (lf 109962706092076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698602707) (lf 1112467182681440268) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 122055186694156) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682645) (lf 878287699444989976) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120705081) (lf 139654889193596) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 98418102239268) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 720657306655916052) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 108862389141536) (lf 10134560903)) (node (lf 1368227) (lf 1008913531397734458) (lf 1368227) (lf 1368227)) (node (lf 4228341807) (lf 8855473075661373751336) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 8781289765007005958152) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29139004497941) (lf 3408193) (lf 14898937924) (lf 29139004497941)) (node (lf 4094042157) (lf 105563317338136) (lf 4094042157) (lf 4094042157)) (node (lf 1630279) (lf 9150620998433449492552) (lf 1630279) (lf 1630279)) (node (lf 132507192058031) (lf 693631310845132812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590957989897477251082) (lf 3359091) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1080969475564880044) (lf 138550545711156) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134705007206549) (lf 16577036300) (lf 134705007206549) (lf 134705007206549)) (node (lf 991351) (lf 8191020979543525720078) (lf 991351) (lf 991351))) (node (node (lf 52229017165851) (lf 878300893853155356) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751533025091634) (lf 9150341751067296202780) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701855) (lf 16577331248) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881518900173848766) (lf 846758098370002964) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 155655) (lf 70926621089857) (lf 84666959036442) (lf 155655)) (node (lf 122608365592731) (lf 774711499381112872) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860077) (lf 9150611967044938924060) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051105) (lf 135805658841156) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 110512261243017) (lf 3195163) (lf 1071960072789655588) (lf 110512261243017)) (node (lf 11745435815) (lf 1080973874818842696) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 8855337969871575646252) (lf 70922862567457) (lf 70922862567457)) (node (lf 8121000009) (lf 720650709586149384) (lf 8121000009) (lf 8121000009))) (node (node (lf 7822230220957885309074) (lf 3342675) (lf 140753461313646) (lf 7822230220957885309074)) (node (lf 12819243183) (lf 139648446742556) (lf 12819243183) (lf 12819243183)) (node (lf 876623) (lf 9298240002412830916708) (lf 876623) (lf 876623)) (node (lf 8657969201) (lf 891789696731217932) (lf 8657969201) (lf 8657969201))) (node (node (lf 51129237069845) (lf 3408255) (lf 51129237069845) (lf 51129237069845)) (node (lf 1098981675520925874) (lf 126457259802696) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869851) (lf 846775146168942612) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 9529753614) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335443) (lf 141304224751809) (lf 122056126218266) (lf 1335443)) (node (lf 35736342732825) (lf 954870334929666092) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472891) (lf 8412490009113151242280) (lf 139101174472891) (lf 139101174472891)) (node (lf 17248821409) (lf 17181335680) (lf 17248821409) (lf 17248821409))) (node (node (lf 94568470126724) (lf 3326245) (lf 1071978764487606308) (lf 94568470126724)) (node (lf 3825606697) (lf 1144031966183538774) (lf 3825606697) (lf 3825606697)) (node (lf 106115557171361) (lf 9372080991117006307372) (lf 106115557171361) (lf 106115557171361)) (node (lf 1958123) (lf 846751501300236296) (lf 1958123) (lf 1958123))) (node (node (lf 14429708439) (lf 3162463) (lf 14429708439) (lf 14429708439)) (node (lf 1450033) (lf 116559507521576) (lf 1450033) (lf 1450033)) (node (lf 16107962568) (lf 806241099449761800) (lf 16107962568) (lf 16107962568)) (node (lf 2056419) (lf 891789696731480076) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397525) (lf 14228676692) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023615) (lf 126459138850916) (lf 2023615) (lf 2023615)) (node (lf 53332555817045) (lf 98417028399136) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889361469) (lf 122055320911886) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 96767761055776) (lf 10000343173)) (node (lf 123705863938201) (lf 954870335466537012) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905906333) (lf 9298023796645367906344) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564549) (lf 76974940848136) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3522871) (lf 1153024867290349628) (lf 1204243)) (node (lf 15772016803) (lf 1117019164512288870) (lf 15772016803) (lf 15772016803)) (node (lf 581699) (lf 9150593972437638709312) (lf 581699) (lf 581699)) (node (lf 69826572574823) (lf 6493893502061884063756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101715094446217) (lf 3195245) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783085) (lf 125355869110316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1112477078286237708) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 8781641047976964751372) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386137229) (lf 878307490654584856) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 7084360455804573614104) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218709) (lf 108863664209956) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054572732) (lf 87970862596116) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 122056528871456) (lf 11208351879)) (node (lf 29140078370853) (lf 1144021520219095098) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 9150666016837537234984) (lf 8523341871) (lf 8523341871)) (node (lf 1108012517094375590) (lf 6936642379230459625480) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 1071977664975962180) (lf 83417800140907063963435012)) (node (lf 3020201997) (lf 138548666662936) (lf 3020201997) (lf 3020201997)) (node (lf 98531217785703672605851654) (lf 8855446078252865290324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452463) (lf 84671790792716) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 125356808634426) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 1071955127001006092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2040055) (lf 6493947546356924235790) (lf 2040055) (lf 2040055))) (node (node (lf 17044242358287) (lf 963877533110681628) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559963) (lf 9297933718055750565916) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424395685918) (lf 12617932860) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023841393) (lf 990873288056537108) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 286731) (lf 116061638510497148122693696) (lf 1153006175592415258) (lf 286731)) (node (lf 8191075032088930599054) (lf 900827139132686376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311925) (lf 9372062967922403770396) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 1071965574978715718) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 7379454317793297612932) (lf 3326235) (lf 122052099473444) (lf 7379454317793297612932)) (node (lf 15503515811) (lf 963886881576763476) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241712) (lf 8412724198492798189612) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121098281) (lf 9445453616455050592264) (lf 8121098281) (lf 8121098281))) (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (node (lf 131403519221927) (lf 116558836432926) (lf 131403519221927) (lf 131403519221927)) (node (lf 12175328519692063621130) (lf 9150666050922397696102) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 17248952497) (lf 1071933684510392332) (lf 17248952497) (lf 17248952497))) (node (node (lf 18143888187405) (lf 13087473688) (lf 18143888187405) (lf 18143888187405)) (node (lf 516153) (lf 125358553464916) (lf 516153) (lf 516153)) (node (lf 104576584825608357357961242) (lf 12013699092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 792711604306575374) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 141303956250849) (lf 9445723842328297963546) (lf 1089541)) (node (lf 10625612834976808796184) (lf 1080971124496269356) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 9371720700947792756776) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 1153042459476590643) (lf 15504023779) (lf 15504023779))) (node (node (lf 94568470126724) (lf 3260721) (lf 11811717168) (lf 94568470126724)) (node (lf 828759099802173576) (lf 1080987068958376032) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197728417) (lf 9298023803242437673012) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584178221) (lf 9127362568) (lf 7584178221) (lf 7584178221))) (node (node (lf 13745439023113) (lf 3342687) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446959) (lf 131952670539816) (lf 62126769446959) (lf 62126769446959)) (node (lf 16107962568) (lf 98415418048520) (lf 16107962568) (lf 16107962568)) (node (lf 1859763) (lf 1071933684510654476) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 15302418532) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361316282518) (lf 139653278580836) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 1112485875721568288) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 9445804900524521013262) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 103364830920736) (lf 1543577607)) (node (lf 1008894837821505688) (lf 1080971125033140276) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401632412) (lf 8412670153098246389800) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876194) (lf 5460875831733246869512) (lf 1876194) (lf 1876194))) (node (node (lf 82814444134824463330082835) (lf 3506491) (lf 130854501072956) (lf 82814444134824463330082835)) (node (lf 128655344124076) (lf 1135039060579942512) (lf 128655344124076) (lf 128655344124076)) (node (lf 1728707) (lf 9372026958916594040896) (lf 1728707) (lf 1728707)) (node (lf 61029808201775) (lf 6936642381429482881036) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 828750302635278484) (lf 3342701) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132504104607919) (lf 139649520484396) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327672045637) (lf 846775145632071692) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114357) (lf 9445804899425009385484) (lf 16712114357) (lf 16712114357))) (node (node (lf 6936696433977169445004) (lf 1008913529116033048) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526441) (lf 8412426952121298173980) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232520916) (lf 2023460) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 115457138711704186634747966) (lf 9445453623052120358932) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1122313) (lf 3260687) (lf 8781641058972081029152) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 1008913531800387648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 7084360466799689891884) (lf 12953575583) (lf 12953575583)) (node (lf 8121016421) (lf 8117233999950018412552) (lf 8121016421) (lf 8121016421))) (node (node (lf 83418980840616371656237060) (lf 3293509) (lf 1153052355081388100) (lf 83418980840616371656237060)) (node (lf 12684992653) (lf 95667980976156) (lf 12684992653) (lf 12684992653)) (node (lf 1035945575462789314) (lf 9150612004428334268512) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144046262788341934) (lf 9445426597056309575692) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1532083) (lf 109964048269376) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248573974) (lf 98415820439566) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 8191048001141289992206) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 1080971123422527516) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325083) (lf 9150422815860589019164) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862871) (lf 108863664209988) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808609) (lf 120956211920916) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002305) (lf 8117414153830718210074) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 1026927928699289640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810909) (lf 9297933719155262193694) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 16577691740) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 122891) (lf 3178785) (lf 999907975236206628) (lf 122891)) (node (lf 8486285992611741450374) (lf 1080980471888609364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228420168508112928) (lf 9150611975841031946284) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13282196226605658472488) (lf 9127100424) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 5838725143) (lf 3490135) (lf 5838725143) (lf 5838725143)) (node (lf 11745419407) (lf 136350046027806) (lf 11745419407) (lf 11745419407)) (node (lf 15705260226) (lf 9372081028500401651824) (lf 15705260226) (lf 15705260226)) (node (lf 2023669) (lf 7305703363693911605260) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521677) (lf 13087604776) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515687) (lf 139652204838996) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 806241100657721370) (lf 14832853147) (lf 14832853147)) (node (lf 16846250171) (lf 103363622961166) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630585349) (lf 9482770506747171700960) (lf 87965493919776) (lf 4630585349)) (node (lf 10625756967207516209176) (lf 963877534318641198) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138589) (lf 8412526037910170271784) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 1112519964743286878) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9961593105863866925062) (lf 3391797) (lf 120958090969136) (lf 9961593105863866925062)) (node (lf 828759099802173576) (lf 1144037459110920259) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197630113) (lf 9298023806540972556346) (lf 141300197630113) (lf 141300197630113)) (node (lf 8389533741) (lf 122054918258696) (lf 8389533741) (lf 8389533741))) (node (node (lf 10330428900450345598996) (lf 3514795) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446953) (lf 95669054717996) (lf 62126769446953) (lf 62126769446953)) (node (lf 102157552558725185994768402) (lf 1112519958971924488) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389599349) (lf 8191246158425383026700) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572230797) (lf 16644595832) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 138554572243056) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 1112511164489383968) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719069) (lf 693635711039127572) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764852231) (lf 3227913) (lf 10737975328) (lf 4764852231)) (node (lf 1335331) (lf 878307492936286266) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 8855464068462118993960) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 6493893499862860808200) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 3309885) (lf 13288128580) (lf 10403111059)) (node (lf 33538393350181) (lf 1144052856904466556) (lf 33538393350181) (lf 33538393350181)) (node (lf 11953868501719538221060) (lf 9150593976835685220424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132507192090855) (lf 8117234002149041668108) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269787) (lf 3260783) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 138550143057966) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308438262509879364) (lf 1112497969007476748) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443547861) (lf 6493920524759159963662) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414155484147122316) (lf 1116999920173121560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711622825) (lf 7084306414808068325404) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232471708) (lf 130853897093156) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140203773386943) (lf 9932406804) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205143286557491204) (lf 3227925) (lf 846773490995822628) (lf 9740205143286557491204)) (node (lf 88255274414894044227608580) (lf 1116999922857476160) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 8412553061706957799468) (lf 17114325179) (lf 17114325179)) (node (lf 7584145481) (lf 693629111821877256) (lf 7584145481) (lf 7584145481))) (node (node (lf 86321931657349) (lf 3227975) (lf 140750776959046) (lf 86321931657349)) (node (lf 26941189316623) (lf 109961632350236) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 9372026976508780085344) (lf 1646665) (lf 1646665)) (node (lf 8657969263) (lf 720652910756888588) (lf 8657969263) (lf 8657969263))) (node (node (lf 981886983952621714) (lf 3219847) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538930286629) (lf 126456722931776) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 12013649934) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 6936696425724523053070) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326811) (lf 878296495940796446) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 8412670146501176623132) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612319) (lf 974916) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023611969) (lf 9445723839029763080212) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155653) (lf 70926889525313) (lf 8117288053041151606810) (lf 155653)) (node (lf 87421577519247) (lf 1080971123556745246) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 9298167905236374257692) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915530088606) (lf 135804450734148) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 110511187370119) (lf 3490073) (lf 103358656905252) (lf 110511187370119)) (node (lf 3154436131) (lf 1008916280780783688) (lf 3154436131) (lf 3154436131)) (node (lf 35738356162593) (lf 9298023798844391161900) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121098341) (lf 8191047997842755108872) (lf 8121098341) (lf 8121098341))) (node (node (lf 117110136348821) (lf 3260747) (lf 140752253354076) (lf 117110136348821)) (node (lf 11142112670088899641358) (lf 131951865233436) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13490512009) (lf 9298194966416557129828) (lf 13490512009) (lf 13490512009)) (node (lf 1056881) (lf 792710503452672012) (lf 1056881) (lf 1056881))) (node (node (lf 51129505521691) (lf 3539325) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916265447573) (lf 116561655005256) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 98416223092756) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 792711602964299790) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1204359) (lf 141304358772929) (lf 1153006175592677402) (lf 1204359)) (node (lf 35736342749209) (lf 1144021519011135528) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187765) (lf 7084324435803647606824) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821469) (lf 15972884590) (lf 17248821469) (lf 17248821469))) (node (node (lf 1206988891270258698) (lf 3195173) (lf 17180917796) (lf 1206988891270258698)) (node (lf 3288670245) (lf 1035945575126450262) (lf 3288670245) (lf 3288670245)) (node (lf 141300197744817) (lf 9372026947921477763116) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007723) (lf 8117360100739585015816) (lf 1007723) (lf 1007723))) (node (node (lf 10671546515) (lf 3277149) (lf 10671546515) (lf 10671546515)) (node (lf 131403384938639) (lf 98967321215016) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 1112470480947937288) (lf 6375989263) (lf 6375989263)) (node (lf 2056439) (lf 103363488743436) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 13087752250) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466519) (lf 136354475212896) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 16577151002) (lf 16846119067) (lf 16846119067)) (node (lf 8389615709) (lf 1152999578522910734) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 4630683653) (lf 9482761497348356702400) (lf 1153009474127298592) (lf 4630683653)) (node (lf 123705863954585) (lf 878304193998700596) (lf 123705863954585) (lf 123705863954585)) (node (lf 103915996946589) (lf 9297996775047603634216) (lf 103915996946589) (lf 103915996946589)) (node (lf 827461) (lf 630578717038575624) (lf 827461) (lf 827461))) (node (node (lf 11678113926) (lf 3408183) (lf 8781641067768174051376) (lf 11678113926)) (node (lf 12550774947) (lf 1135032463510175844) (lf 12550774947) (lf 12550774947)) (node (lf 9445602264933327044768) (lf 9298194943326812946490) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1639378441198141484) (lf 8781650052977196253192) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 88520954929289) (lf 3211625) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124835161333678120) (lf 116559775957036) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430134419) (lf 806229005090111500) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 130851279847436) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914654638221) (lf 878297595049787416) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 5829873772398985314328) (lf 3825541145) (lf 3825541145)) (node (lf 123709890977949) (lf 103366105989156) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975676) (lf 6493974571253223391252) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 8117459193125526880288) (lf 11208302727)) (node (lf 15235080355) (lf 1026927929907249210) (lf 15235080355) (lf 15235080355)) (node (lf 4228341791) (lf 9150620980841263448104) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 5682263782215928414216) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46731190542357) (lf 3440961) (lf 15972810820) (lf 46731190542357)) (node (lf 3288702989) (lf 116558433779736) (lf 3288702989) (lf 3288702989)) (node (lf 56630687899719) (lf 9371981927318366765128) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735727) (lf 6936669403027247153164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957988797898440714) (lf 3391859) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1080969475564880040) (lf 105565599039546) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 134155184283858) (lf 990890333708189708) (lf 134155184283858) (lf 134155184283858)) (node (lf 1040503) (lf 8781316789903305113614) (lf 1040503) (lf 1040503))) (node (node (lf 18144022421519) (lf 878307490923020316) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 9297915703657241051164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 990890336124108848) (lf 69825364418591) (lf 69825364418591)) (node (lf 9408965512754617893054) (lf 103364025614356) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286727) (lf 70926620958785) (lf 891797393312612378) (lf 286727)) (node (lf 122606218043535) (lf 878296496611885096) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860061) (lf 9298185919634883772444) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 13289021510) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 756688309476966532) (lf 3244315) (lf 108856349327396) (lf 756688309476966532)) (node (lf 11342766215) (lf 1117002671837872200) (lf 11342766215) (lf 11342766215)) (node (lf 35737953509409) (lf 9150485875051465343020) (lf 35737953509409) (lf 35737953509409)) (node (lf 8120999977) (lf 6493974564656153624584) (lf 8120999977) (lf 8120999977))) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 9445804943405474496604) (lf 7822230218758660702340)) (node (lf 11879702671) (lf 92369580261406) (lf 11879702671) (lf 11879702671)) (node (lf 647179) (lf 9298276031209849946212) (lf 647179) (lf 647179)) (node (lf 17248952559) (lf 9395535884) (lf 17248952559) (lf 17248952559))) (node (node (lf 33537051025421) (lf 3539327) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759956) (lf 138551887888456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376087635) (lf 81368424275988) (lf 6376087635) (lf 6376087635)) (node (lf 17114833147) (lf 990869989521391630) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597587) (lf 141304224686305) (lf 130852219371546) (lf 1597587)) (node (lf 53328528777241) (lf 963877534184423468) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 8486276985408123666472) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214564941984) (lf 17180917879) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10470137988) (lf 3440943) (lf 1153052355081388068) (lf 10470137988)) (node (lf 3288670217) (lf 1026943873429831776) (lf 3288670217) (lf 3288670217)) (node (lf 141300197728441) (lf 7084387492795500675124) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925347) (lf 103363220307976) (lf 1925347) (lf 1925347))) (node (node (lf 14429642887) (lf 3211615) (lf 14429642887) (lf 14429642887)) (node (lf 26941189365801) (lf 123156577386536) (lf 26941189365801) (lf 26941189365801)) (node (lf 1835208) (lf 1112485874110955528) (lf 1835208) (lf 1835208)) (node (lf 2056403) (lf 9395798028) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397517) (lf 14362894422) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 131956697071716) (lf 1368215) (lf 1368215)) (node (lf 68725987057755) (lf 792721498770374688) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389566557) (lf 130851414065166) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 8117360113933724549152) (lf 10000375941)) (node (lf 123708011454621) (lf 1008913530995081268) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084401006900703232156) (lf 8412616109902717845544) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778560549) (lf 8190984947447971807240) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 3359035) (lf 108864268189756) (lf 1543675923)) (node (lf 15772115119) (lf 1135033563021803622) (lf 15772115119) (lf 15772115119)) (node (lf 680003) (lf 9371954901322555981888) (lf 680003) (lf 680003)) (node (lf 62129856897071) (lf 78074720927756) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715631349897) (lf 3244397) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849709) (lf 131952938975276) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995625029) (lf 98415686221836) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 9445723834631716569100) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572181645) (lf 900827138058944536) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622761) (lf 7822284261949826400280) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928797) (lf 417828) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609204125884) (lf 8117288049742616723476) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 130852622024736) (lf 13355835527)) (node (lf 55528357437477) (lf 900827140743299136) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 9298275998224501112872) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720617126) (lf 666607516205088776) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 83418980732527781374738436) (lf 3195205) (lf 1153042459476590660) (lf 83418980732527781374738436)) (node (lf 4094009357) (lf 139648178307096) (lf 4094009357) (lf 4094009357)) (node (lf 98531217821735768159698950) (lf 8855464092651374805076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144046262788374758) (lf 8117261023746805940236) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (node (lf 417827) (lf 136351925076026) (lf 417827) (lf 417827)) (node (lf 134155184283796) (lf 1112519959240359948) (lf 134155184283796) (lf 134155184283796)) (node (lf 2089207) (lf 6936669404126758780942) (lf 2089207) (lf 2089207))) (node (node (lf 34636696870927) (lf 1008913529384468508) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107355) (lf 7084360458003596869660) (lf 12685107355) (lf 12685107355)) (node (lf 123710025195735) (lf 990895284127760444) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023841377) (lf 1153002877057794068) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 286739) (lf 141304359002361) (lf 96767358402586) (lf 286739)) (node (lf 8191210140627843104918) (lf 954870334661230632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 9372080982320913285148) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585337444088922144) (lf 14764703795) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 900812294652502150) (lf 3490077) (lf 140746078847012) (lf 900812294652502150)) (node (lf 11745419399) (lf 1008922877850550356) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288241696) (lf 8486511174787770613804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7583899689) (lf 792708304429416456) (lf 7583899689) (lf 7583899689))) (node (node (lf 2080579607) (lf 3539285) (lf 2080579607) (lf 2080579607)) (node (lf 105015240155279) (lf 117658348077086) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794243) (lf 9372026979807314968678) (lf 1794243) (lf 1794243)) (node (lf 140753663541424) (lf 1152998479011020812) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 33537319477269) (lf 10469531676) (lf 33537319477269) (lf 33537319477269)) (node (lf 93696104730989123072213014) (lf 131955623329876) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 1071955127537877012) (lf 14967087323) (lf 14967087323)) (node (lf 17114816747) (lf 96766553096206) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 872488965) (lf 141303956250817) (lf 9445804907121590779930) (lf 872488965)) (node (lf 10625756950164884652056) (lf 1116999921515298860) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 8412499016312405999656) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772459235) (lf 1153042462899437660) (lf 15772459235) (lf 15772459235))) (node (node (lf 1171471) (lf 3309873) (lf 990888681219326000) (lf 1171471)) (node (lf 101166882300070) (lf 1117015865977405536) (lf 101166882300070) (lf 101166882300070)) (node (lf 106115288670369) (lf 8412724202890844700724) (lf 106115288670369) (lf 106115288670369)) (node (lf 8389484645) (lf 990866690986770440) (lf 8389484645) (lf 8389484645))) (node (node (lf 18143619768329) (lf 3375457) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 136350717116456) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 16577003528) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1152998479011282956) (lf 1728691) (lf 1728691))) (node (node (lf 103914386186389) (lf 15436636262) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515577) (lf 131956831289446) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 98417028661280) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768221) (lf 5903651739295679725588) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 8117414157129253093408) (lf 2617319431)) (node (lf 1008911880453079196) (lf 1116999922052169780) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298010295745849426076) (lf 8412724196293774934056) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16376439010) (lf 5682236760618164142088) (lf 16376439010) (lf 16376439010))) (node (node (lf 10134659219) (lf 3522875) (lf 140750105870396) (lf 10134659219)) (node (lf 128655344107682) (lf 1144046259834699888) (lf 128655344107682) (lf 128655344107682)) (node (lf 1859779) (lf 9298276011418640646208) (lf 1859779) (lf 1859779)) (node (lf 110621361578709332567834702) (lf 666609715228344332) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 828746454143238280) (lf 3162479) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106114751766697) (lf 105564793733166) (lf 106114751766697) (lf 106114751766697)) (node (lf 51132995510293) (lf 98415686483980) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 5682263785514463297550) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117288054694580748428) (lf 1026927927625547800) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953526425) (lf 9371657643955939688476) (lf 12953526425) (lf 12953526425)) (node (lf 1008927827197329564) (lf 120958292295716) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138711704186634616894) (lf 792714901499183124) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852209159) (lf 3293455) (lf 9445723845626832846880) (lf 40133852209159)) (node (lf 88255274414894044227608610) (lf 1026927930309902400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 8412526040109193527340) (lf 17114341567) (lf 17114341567)) (node (lf 6913040457) (lf 8191020976244990836744) (lf 6913040457) (lf 6913040457))) (node (node (lf 86321931657363) (lf 3342661) (lf 120959567364166) (lf 86321931657363)) (node (lf 103915728511117) (lf 98966515908636) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 9298185957018279116896) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1144045712696983726) (lf 720652908609404940) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981871590655615122) (lf 3506553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466531) (lf 116561118134336) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 806241099852414990) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710259515448) (lf 9445426598155821203470) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521357615255) (lf 1116999920441557020) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 7822284264148849655836) (lf 16845856923) (lf 16845856923)) (node (lf 123710025162911) (lf 135802974158916) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023808577) (lf 122055723565076) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1106053) (lf 141304358969585) (lf 10335322138) (lf 1106053)) (node (lf 1318945) (lf 1035935127954047016) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 9150539910550412492830) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212065) (lf 14899634270) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 221195) (lf 3211553) (lf 1071965570347876388) (lf 221195)) (node (lf 1384489) (lf 1117009268907638868) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 9298185928430976794668) (lf 106115691421873) (lf 106115691421873)) (node (lf 13282196226605524254760) (lf 990866690986508296) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 10268893331) (lf 3490139) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 138549069316126) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 806221308240166920) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 96766418878476) (lf 2056437) (lf 2056437))) (node (node (lf 51131384602653) (lf 11543085067) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515671) (lf 123159664394326) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 98416626008090) (lf 14967070931) (lf 14967070931)) (node (lf 16846119099) (lf 8781496933888400261134) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409392645) (lf 9482770506747171700928) (lf 891800691847495712) (lf 1409392645)) (node (lf 88521357631641) (lf 1008913530592428078) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472885) (lf 9297969753449839362088) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 1153043562411065438) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105864873598986) (lf 3424565) (lf 122057602613296) (lf 9961593105864873598986)) (node (lf 101166882300040) (lf 1144037463741677664) (lf 101166882300040) (lf 101166882300040)) (node (lf 7121298999747529801888) (lf 8412670162993851039802) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8389435437) (lf 130851011411976) (lf 8389435437) (lf 8389435437))) (node (node (lf 10330428896601853558792) (lf 3539297) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11215908654132681343016) (lf 98967589650476) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150867) (lf 1153019920025387016) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 8781541968785162420236) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719730843) (lf 16912449603) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 139654083887216) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 1071955128343183392) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719037) (lf 7305604288900155785236) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764917767) (lf 3293449) (lf 990879885126303776) (lf 4764917767)) (node (lf 2617548835) (lf 900827140340645946) (lf 2617548835) (lf 2617548835)) (node (lf 4362592303) (lf 9150611973642008690728) (lf 4362592303) (lf 4362592303)) (node (lf 7449927779) (lf 6936615357632695353352) (lf 7449927779) (lf 7449927779))) (node (node (lf 14161240211) (lf 3326269) (lf 990900775847247940) (lf 14161240211)) (node (lf 26941055082509) (lf 85772107743256) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953940559313576148996) (lf 8486529204579442917448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203907735787) (lf 8781316788803793485836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437673631771) (lf 3285391) (lf 32437673631771) (lf 32437673631771)) (node (lf 864788446912544936) (lf 102266661453876) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12544308438262509879316) (lf 9395658764) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547829) (lf 6936642382528994508814) (lf 16443547829) (lf 16443547829))) (node (node (lf 8117414157133615890572) (lf 1135014318682636312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16711622809) (lf 7379454319987958022172) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 140749501890596) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 990873288056274964) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205152082650513412) (lf 3277077) (lf 96761587040292) (lf 9740205152082650513412)) (node (lf 1368103) (lf 1135014321366990912) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 9150422824656682041388) (lf 12819226783) (lf 12819226783)) (node (lf 7584145449) (lf 6936669400828223897608) (lf 7584145449) (lf 7584145449))) (node (node (lf 99516339658901) (lf 3293511) (lf 9445723866517553774662) (lf 99516339658901)) (node (lf 61026184060967) (lf 116558702215196) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899528773) (lf 9372063005305799114848) (lf 4899528773) (lf 4899528773)) (node (lf 7584210993) (lf 87970325725196) (lf 7584210993) (lf 7584210993))) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (node (lf 33538661720085) (lf 131954281152576) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 9530433550) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 720654010268516366) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357582479) (lf 878300893987373086) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 8265105201110486532124) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144037465621479638) (lf 2023492) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889590897) (lf 9445804903823055896596) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 286725) (lf 70926889394241) (lf 8781370839695903424538) (lf 286725)) (node (lf 105014032031887) (lf 1116999920575774750) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 9371954881531346681884) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 135804584968260) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370117) (lf 3522841) (lf 12616957988) (lf 110511187370117)) (node (lf 6912598055) (lf 1026930679290298440) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 9371810775139363586092) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584129097) (lf 8781343808202534502408) (lf 7584129097) (lf 7584129097))) (node (node (lf 6641530511650192507012) (lf 3293515) (lf 130856782774366) (lf 6641530511650192507012)) (node (lf 11142328850567594819598) (lf 136349911810076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13490503816) (lf 9371981942711529554020) (lf 13490503816) (lf 13490503816)) (node (lf 925745) (lf 846753699786424332) (lf 925745) (lf 925745))) (node (node (lf 15944730714125) (lf 3359103) (lf 15944730714125) (lf 15944730714125)) (node (lf 134702859460757) (lf 123158724870216) (lf 134702859460757) (lf 134702859460757)) (node (lf 6376104027) (lf 135799618437140) (lf 6376104027) (lf 6376104027)) (node (lf 8389615707) (lf 846754799298052110) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335431) (lf 141304224751857) (lf 108861986488346) (lf 1335431)) (node (lf 53328528793625) (lf 878300894926897196) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187757) (lf 7822194198753371848744) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101304993) (lf 16577839214) (lf 15101304993) (lf 15101304993))) (node (node (lf 9887652997285959254020) (lf 3227941) (lf 1071977664975962148) (lf 9887652997285959254020)) (node (lf 3825541157) (lf 1080981571400237142) (lf 3825541157) (lf 3825541157)) (node (lf 141300197744801) (lf 9298276000423524368428) (lf 141300197744801) (lf 141300197744801)) (node (lf 8255299691) (lf 8191147077034557440008) (lf 8255299691) (lf 8255299691))) (node (node (lf 14429642899) (lf 3293533) (lf 14429642899) (lf 14429642899)) (node (lf 131404458745999) (lf 102265856147496) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 1112473779482869768) (lf 7449731087) (lf 7449731087)) (node (lf 2023635) (lf 8117414146134136815628) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663781805736280084) (lf 13087801408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564839) (lf 138553498501216) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 1153019921233346586) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067549) (lf 108861181181966) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 792721499911225376) (lf 4630814725)) (node (lf 123708011454623) (lf 878307492533633076) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971885) (lf 7379562412976084877352) (lf 139100905971885) (lf 139100905971885)) (node (lf 827429) (lf 6493884492663606050824) (lf 827429) (lf 827429))) (node (node (lf 11678236815) (lf 3424567) (lf 12617023548) (lf 11678236815)) (node (lf 15772115117) (lf 1144039662764933220) (lf 15772115117) (lf 15772115117)) (node (lf 9445602263833815416992) (lf 8265042170506912530496) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639378441600794668) (lf 9445732839631948070920) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 88520954912905) (lf 3309929) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124835161333661736) (lf 117659287601196) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698569875) (lf 1112473779751305228) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 140746884644876) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506840682637) (lf 878300893584719896) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639529) (lf 7084252369413516525592) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 135802302988324) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345000124) (lf 6936696429023057936404) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3260685) (lf 9445624766435030515744) (lf 13355786375)) (node (lf 1859747) (lf 1080971125435793466) (lf 1859747) (lf 1859747)) (node (lf 8523341883) (lf 9298194933431208296488) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846534) (lf 666607514057605128) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801155093) (lf 3522881) (lf 17180917828) (lf 46732801155093)) (node (lf 33538124849165) (lf 125354526933016) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768226848834) (lf 9150666034429723279432) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131407411994799) (lf 693631312992616460) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590957989897410068490) (lf 3424627) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1080969475564863656) (lf 116560715481146) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 120960574963860) (lf 999897532962947084) (lf 120960574963860) (lf 120960574963860)) (node (lf 974951) (lf 9445399576558056931342) (lf 974951) (lf 974951))) (node (node (lf 34636831121423) (lf 900827138327379996) (lf 34636831121423) (lf 34636831121423)) (node (lf 11585104751532957909018) (lf 8486276978811053899804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 103366106054716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2105473) (lf 8117414150532183326740) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548871) (lf 70926084087873) (lf 10335059994) (lf 548871)) (node (lf 122608365592719) (lf 878300894658461736) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977645) (lf 9150620974244193681436) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313249) (lf 16577511494) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 900803497552822404) (lf 3277083) (lf 557092) (lf 900803497552822404)) (node (lf 15503532199) (lf 1135017070347386952) (lf 15503532199) (lf 15503532199)) (node (lf 70922862469153) (lf 8412670155297269645356) (lf 70922862469153) (lf 70922862469153)) (node (lf 6778593321) (lf 720650711733633032) (lf 6778593321) (lf 6778593321))) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 94568603549726) (lf 16040468655) (lf 16040468655)) (node (lf 876611) (lf 9372063007504822370404) (lf 876611) (lf 876611)) (node (lf 141303419363505) (lf 990868890009763852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51129237069837) (lf 3178881) (lf 51129237069837) (lf 51129237069837)) (node (lf 1098979476296319124) (lf 139651399532616) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8255168603) (lf 98416223354900) (lf 8255168603) (lf 8255168603)) (node (lf 16980599019) (lf 999877188910350350) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597603) (lf 141304224686273) (lf 140747824168986) (lf 1597603)) (node (lf 53330676293661) (lf 1008913530458210348) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665309) (lf 8855211866882985787432) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 17181892736) (lf 6913040483) (lf 6913040483))) (node (node (lf 11543879812) (lf 3178801) (lf 846773491532791856) (lf 11543879812)) (node (lf 97318121824393) (lf 1035951066443415563) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557105825) (lf 9297996781644673400884) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056427) (lf 8117414143935113560072) (lf 2056427) (lf 2056427))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 125355600674856) (lf 35737416622121) (lf 35737416622121)) (node (lf 1966280) (lf 846775145363636232) (lf 1966280) (lf 1966280)) (node (lf 2056371) (lf 990868890010025996) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638235) (lf 15033172035) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023591) (lf 136354743648356) (lf 2023591) (lf 2023591)) (node (lf 68725718605909) (lf 806241101060374560) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566525) (lf 140747018862606) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1105927) (lf 3326211) (lf 8781442900588476366880) (lf 1105927)) (node (lf 123708011454617) (lf 1026927929504596020) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697964) (lf 8486403086197690269736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16376439010) (lf 8781280757807751200776) (lf 16376439010) (lf 16376439010))) (node (node (lf 1812111379) (lf 3391803) (lf 120958896275516) (lf 1812111379)) (node (lf 102266259734690) (lf 1144040762276560998) (lf 102266259734690) (lf 102266259734690)) (node (lf 811075) (lf 9150666030031676768320) (lf 811075) (lf 811075)) (node (lf 69826572574767) (lf 5682263784414951669772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6789122479188201341064) (lf 3260781) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 136350985551916) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995624981) (lf 135799081566220) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114405) (lf 8781650055176219508748) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730837) (lf 954870333587488792) (lf 121508719730837) (lf 121508719730837)) (node (lf 12416622745) (lf 7895918118056491204636) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 1466404) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089087) (lf 8191075026037589147668) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3211535) (lf 140748226822176) (lf 13355901063)) (node (lf 55528894308389) (lf 954870336271843392) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 9372080988917983051816) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 7305577260705321746440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840616371656237074) (lf 3227973) (lf 1071978764487606340) (lf 83418980840616371656237074)) (node (lf 12685025453) (lf 92369446043676) (lf 12685025453) (lf 12685025453)) (node (lf 127008023060679) (lf 9298185950421209350228) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080995317913796782) (lf 8191048000041778364428) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 120407194820755) (lf 3408249) (lf 120407194820755) (lf 120407194820755)) (node (lf 417811) (lf 138550948364346) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 1153019920293822476) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 693632412504244238) (lf 2023655) (lf 2023655))) (node (node (lf 52228882915343) (lf 1026927927893983260) (lf 52228882915343) (lf 52228882915343)) (node (lf 16845873339) (lf 8412526031313100505116) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862875) (lf 1112510066856788028) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023841345) (lf 108861583835156) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 548883) (lf 141304359002353) (lf 846761396904886298) (lf 548883)) (node (lf 8191210140627843104910) (lf 963877533915988008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311901) (lf 7822176178857304195102) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088905760) (lf 14765416540) (lf 1585337444088905760) (lf 1585337444088905760))) (node (node (lf 900812294652502148) (lf 3359007) (lf 13288128548) (lf 900812294652502148)) (node (lf 15503581351) (lf 1026937276360065108) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288176160) (lf 8486529189186280128556) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8120770601) (lf 846751500763168776) (lf 8120770601) (lf 8120770601))) (node (node (lf 1677910023) (lf 3359063) (lf 1677910023) (lf 1677910023)) (node (lf 131404458762415) (lf 123155906297886) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925315) (lf 9298276037806919712880) (lf 1925315) (lf 1925315)) (node (lf 958547) (lf 6936768482219049484300) (lf 958547) (lf 958547))) (node (node (lf 51129505521685) (lf 13087506460) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515699) (lf 136353669906516) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 98416625745946) (lf 14832853203) (lf 14832853203)) (node (lf 17114816731) (lf 8781442890692871716878) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1409359877) (lf 141303956119745) (lf 792721498568949792) (lf 1409359877)) (node (lf 10625756967207516225564) (lf 1144021519279570988) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 6862999535715749363752) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 1153042459476811868) (lf 15772475619) (lf 15772475619))) (node (node (lf 9961448981879698046982) (lf 3326257) (lf 1153018270220582960) (lf 9961448981879698046982)) (node (lf 96768366002312) (lf 1135030264486920288) (lf 96768366002312) (lf 96768366002312)) (node (lf 141300197695665) (lf 9150611980239078457396) (lf 141300197695665) (lf 141300197695665)) (node (lf 8389484589) (lf 108860778528776) (lf 8389484589) (lf 8389484589))) (node (node (lf 18143619751945) (lf 3440993) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695672361) (lf 138549740404776) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 1112511162878771208) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 108861046964236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230805) (lf 16107044931) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543157) (lf 136354877866086) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 12013797408) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768189) (lf 693635708891643924) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 8781496943784004911136) (lf 4764803079)) (node (lf 1008911880453079192) (lf 1135014320561684532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808193998979228) (lf 9298167911833444024360) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16376439010) (lf 5903597689503081414664) (lf 16376439010) (lf 16376439010))) (node (node (lf 10403094675) (lf 3178813) (lf 8191345264005464424508) (lf 10403094675)) (node (lf 128655344124066) (lf 1135043458626453624) (lf 128655344124066) (lf 128655344124066)) (node (lf 55531042054213) (lf 9372062987713613070400) (lf 55531042054213) (lf 55531042054213)) (node (lf 110620845065368920025317422) (lf 7305577262904345001996) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 828750302635278472) (lf 3211631) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030833321) (lf 126455514972206) (lf 132503030833321) (lf 132503030833321)) (node (lf 64327672045589) (lf 135799081828364) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549845) (lf 5903624714399380570126) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414157133615939732) (lf 1035935126880305176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711688377) (lf 6641584557038233780252) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520860) (lf 135804450734116) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304358985951) (lf 846758097832935444) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 40134926082057) (lf 3326223) (lf 8781650066171335786528) (lf 40134926082057)) (node (lf 88255274378863047984037892) (lf 1035935129564659776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 9297969755648862617644) (lf 12819325103) (lf 12819325103)) (node (lf 6913040425) (lf 8781316786604770230280) (lf 6913040425) (lf 6913040425))) (node (node (lf 99516071190675) (lf 3162439) (lf 122059079008326) (lf 99516071190675)) (node (lf 103365905588364) (lf 102265050841116) (lf 103365905588364) (lf 103365905588364)) (node (lf 1035937878814244998) (lf 9371972933313251541088) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974385) (lf 6493974566855176880140) (lf 1974385) (lf 1974385))) (node (node (lf 981886983952629915) (lf 3539321) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466515) (lf 123158187999296) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 98415820701710) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 720654008121032718) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521357615247) (lf 1135014318951071772) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 8486403079600620503068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862815) (lf 557107) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023743073) (lf 130851816718356) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204357) (lf 141304358969569) (lf 990876586591420442) (lf 1204357)) (node (lf 18144022470681) (lf 1080971124227833896) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899919622172) (lf 9371954882630858309662) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 17248821471) (lf 16577708126) (lf 17248821471) (lf 17248821471))) (node (node (lf 1155085) (lf 3277089) (lf 14764703780) (lf 1155085)) (node (lf 26940786663433) (lf 1135023667417153620) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421857) (lf 9371972904725949218860) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925227) (lf 1071931485487136776) (lf 1925227) (lf 1925227))) (node (node (lf 10671562903) (lf 3178845) (lf 10671562903) (lf 10671562903)) (node (lf 12819226767) (lf 139648580960286) (lf 12819226767) (lf 12819226767)) (node (lf 7449731143) (lf 1112466082901360648) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 8117360102938608271372) (lf 2007267) (lf 2007267))) (node (node (lf 33537050976269) (lf 13087637548) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023609) (lf 139652339056726) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 135800021352474) (lf 16846151899) (lf 16846151899)) (node (lf 9372081034554964132026) (lf 891790796243107854) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483134469) (lf 9482770506747171569856) (lf 10737713184) (lf 2483134469)) (node (lf 106113677910173) (lf 1080971124630487086) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557073053) (lf 7084387486198430908456) (lf 106115557073053) (lf 106115557073053)) (node (lf 827491) (lf 1153057309192093790) (lf 827491) (lf 827491))) (node (node (lf 81605370723245044522893318) (lf 3506485) (lf 130853695766576) (lf 81605370723245044522893318)) (node (lf 11745468579) (lf 1035953271707844708) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933595545776) (lf 8486457139288823463994) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1639378441600843876) (lf 140746616209416) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 10330428900450345598984) (lf 3162467) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 91882494649641645491191848) (lf 102266124582956) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14698586323) (lf 1153057303420731400) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 9445624755439914237964) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521223348365) (lf 16913031292) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543145) (lf 138555109113976) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 1112519960582537248) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224522429) (lf 84672327663636) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4765048839) (lf 3326217) (lf 999887084515262496) (lf 4765048839)) (node (lf 6644080675) (lf 954870335869190202) (lf 6644080675) (lf 6644080675)) (node (lf 4362592287) (lf 9298185926231953539112) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 639585918440816648) (lf 7449927751) (lf 7449927751))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 1153030364848504900) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 92369177608216) (lf 3288703013) (lf 3288703013)) (node (lf 97926681115941660810297348) (lf 8855464086054305038408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507192090799) (lf 9445399575458545303564) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50029859676187) (lf 3309935) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827497320616) (lf 105565196386356) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12544308434414017740820) (lf 12013633548) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443416757) (lf 666610814739972110) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 1144021517937393688) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 8412471988117571960860) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 98418102403120) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106302) (lf 1153002877057531924) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 11811553316) (lf 79791760605869319544422404)) (node (lf 2751782947) (lf 1144021520621748288) (lf 2751782947) (lf 2751782947)) (node (lf 17114325167) (lf 9297996777246626889772) (lf 17114325167) (lf 17114325167)) (node (lf 8121016393) (lf 693629113969360904) (lf 8121016393) (lf 8121016393))) (node (node (lf 117108525703317) (lf 3162443) (lf 8781650087062056714310) (lf 117108525703317)) (node (lf 34637904994319) (lf 117658213859356) (lf 34637904994319) (lf 34637904994319)) (node (lf 40136939708425) (lf 9372081019704308629600) (lf 40136939708425) (lf 40136939708425)) (node (lf 8657969263) (lf 8117288045344570212364) (lf 8657969263) (lf 8657969263))) (node (node (lf 18143888236565) (lf 3391869) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568025198314593337380) (lf 136352327729216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 16577052686) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905708437688) (lf 87970459942926) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 122606352326807) (lf 878307491057238046) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026781) (lf 9371909845535072895004) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008928926708973726) (lf 120952453627955) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889590881) (lf 720660605190799386) (lf 70926889590881) (lf 70926889590881)))))))
set_option maxRecDepth 524288 in
private def p33966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c449b4889911225e4475529789aa1ab428d52958d5e1ab439b5293804e0b3a948c32324c148162ca9204a3d71dc48f5528f890e08da946c2d7004e0322945c3df05ad4a260fd924aa50f033c07552858c4e14b2941c02d0a3505de2d08176a503099c16b52318c4648c293fc70d24fb1f64378527b8e9a1f2a93cc4d50e6d49de0d680ac987b31141fd8c3ca4eb18242de527386f209ea8fac62b24151436286850923e949c60a3808ea4df007c0bc526d8c3e14c2935c061018923664ae88d890d7237c4355269826201ea44fc95d113d499e355926585ee0b4a931c97b1241498635586f0a4bf0074061525da2ce16f292dc6ab0a3549663ab87c4a4af06742de525581ae1f32929c061018549461ef924f8d560b5a926c0d7249716840ba5249838e02b2923c035014549163b8876d0bf9490e1d187330cd1490601d86490552251e4a384dca47f072412c523d8632031291dc03500f948e61f68176a46f060490c80cf23dd223e4ae888ea46b1c3c37852338c8e40ea918c7d90c011ede3db87bd0e6d48be323908ea45b0a948bd522b85d63e2a914d21f0145489e3d882ed034a1b0c89280a4a44b25444935223894e12e41d9522186ee0dd4018521fa24a1b0a139c2a304e5487601a82ad22f1486e19180c4916b24c445a51e9808247a290cc099007a064c05052178122023c1ec8152a42b07f410083b2a42700f405391250d8125464988950a42314642ff46dd8dba146a907c1270af946d63b6847b23691f863b687e0a41b0dc407e83cf0719482e3868530a41301ec436c86d12f2215a903c39d0732086a902c61d0bad24264848512a39f11d425f485b92d6216a8c6c76b23191e063b58780930f473c4c3494b92f6252a8dbd1b707011df61ee877ca40711d441184c487cb0dac0ae83e4a4030dac1f251ff873a0e6410851fd9312261a3bdc76b07b61dea8fdc59103de05828fcc3a9098947de12684c2a3eb033c0b051f3a3ce028a8f8c86f11db25ec47651ef82c247b68948860a3d347a405051eb8a7a15fa8f4c4db23cf21ac46f88f4a3cb23ec4b58870917b25cc45e51e381ce0e02466c989119947860c78fbaa3bf0a3c335488191020e028eec76b0ef5476e3b5877ca3b31d543e151d78ed60f6c3be51d587a611d41ad84bea3a7040c2ea4917a39e245a460c1a31dd9214e42988c087030da41c051c98eda1e343ee490f9302243a09ed1c9027947461b8843d07961d641c651cf931225b28e6c5f70425472e472897192e625c28e4c85112e90e461b88390a38f1e343e24217917625ba109c2130752085a8e2c18b1dc1470e11a91c190c646fe4bd889ca37b1d54327872b0f853ee67dc818f1fcd46ee3ac87c691cf214c473488392e6220a8dcc76b0ea60f443bd4881910204ea4b1c87f0275215642a89630e31220645d8880a36f238c45dc981117546d63cc87e085430ee41b482a9054244d41c148c390aa230c1ca513382760e54899887ea3670a5c371866c9f6b066c7da51b18e5e0eca8d7c8e1092122160c781811f9921464288884a35b0dcc3b687990e6d0e2e1b8838a871f0dc41c751ab8f4e42d2231c46323531e241f1c36b07c5469e4c48916a34b1e343ef51a3838609628d0c0ed187f23c443ec95d10f930e629e85688f9b166c0ba438986e20e223e4c7cd0e3a1f225edcbdb1872101461f51818ee2048c29e857ca28b1d5c3e54659872a44cc47046538ed64602263c76f22890566329871f0cb105460ac839d02a1130e2638399098533ee6668cfb101633f28cfc399074e0ae268bcccf1a2e1fbc68c519d83f6466e06b8174a3331d6c327519782ae05540dfc1bf096f013405644a5896e12941d95195a2de19144a3c8f30d3221364268946a3272534477c96b11dd46461d384be8ae71da42b9518f809a0734056518d87ae1e0227bc4d109ed15b63b583db0f01159e2b387210ad9462e38e872d0ac946261ec812302ad0af6147866c856f0adc1cd82bca30f0f6c3bf5185820615a28c1c3dd0f0146061ee877ea2ff0a5c3198668a2fb1d3c3bc517b807e0b748bcc0a322ef0d048bac86312f622c28a6c501229945ce383916ca2e30c3c377516f8992191401d84dc9097028c432884b11de13728b6c6450d8145ae2de916990ce459e4ae8924a2cb1324326804709b9458e3aa8736a2c300e4154807ca2bf1d5432a515d828e041a8adc0470992137413c88a991e60fae49888a883f30fac0fc8172a2b3016c8abc301017545562d0851aa24700fc89180a2a2a71ec436240a38132028a8a8c021228d453e02382a309fe453602b807c8efb1d343be40bb813602ea8a5c047054a192413b51498e2214ba8a3c2f1015d451631c82930cd1450e18680c4a28316bc362513f8122023c89ec3d9056944ee1ea84c4a27326044b248f792f223da89bc6fd0d8144d61ca88b922672624461513189fe43ea897c05b0175447e240878d223d44b6430912b92f221b20a2c145076544a64bc8888a24f222c4bd886ea24b25444988868a24709dc43288a792d6229a49cc93b1271448629a8570a23f1db42fb88190fc1447607a80fb0061446e23d879907ed126622f8229093144663b686eb222f0a5c3374c6b98d6344c3448c6498d719c433b8c6a99cf19c433a8ce6a22b0a3c3345113824615f2888c06f09f1443e1db83fb0925) (ReplayFast.packedGroup 6 0x4d760678160a6b70a741b25359853a0d029abc7a70e121b1a9aac555008a223489488ef123e4c549a9c6b50b7d4d464449314a69f0094047534d8e62195a9a5c2f125d94d26475858b11454d1e12d924ea68b0be405d534380ce00c29a0c7a70e121b0a953c483254d4cfe98384dca67b1d7499dc3cf07154ce627f84daa66f4bec04653358d82464c98a533380a2455a998c5190dd94cbe343868900f94cb60d5919aa657233c47153298dea180c993c65b0ade13b2992c30d018d4c8e2c38908a64301b417c80c8a63f162c0b1531d89761c3c1b2498d91aa263298dc1a1007a029a98cc6c3262f14442de499183562642918c5a124614c562aa84e0a607257c36b52c9a252162c0b0801711454ab62c592ab819e0592920c65f09d548de4af88fca42700d405051fb828e4b228f7c59112b947a602880b8a32b0b949235185828205241d9512180a202ea887c06d2435339e03680c89323035c0844989860244ba4c0c1ef12760ac600580b8855f0abc15883b292ff01b4061497b80a2218489580ba92f3244c2ad428587be4a3213fc28504fe0d024b9c3732559251e26489468d531c94354496b813247a24b4c09d246d259e281924092cb0264909484b8082212a4aec03d23dd255626492aa9283140c8ca493f89924c0a49dc09d23f522160c3888492631d7c8c244db8992136a26fc4c909bd138626484e089b3132426c44dd899213721f3c36b07cd0f861b583e08ae31da42b8492b8ed244823bac7630ee91f563b287d48fa71d943e944ed899613b20b3c09d02cd059604e816482c702740b144e78996139a275c4cb09d524463398ce682c302740b040bd813602f21bfc36906fd0e0e1b48382816f026c05b40bf813602fa05cc09b017113a626584e891d3116c88740a181320282052c0990149029e04c80a691ab23a446a488791d2221a480c973120121e64b9887891bf25cc488401b91be006a46ec8df11b922ae46f88aa9127237c449487791be21da463c97b118d22964bd88a48b2724ec2c9491b9276246a489c93b1225225649d8894923b26044b2426193020982069c98101a5242e4c0897e919f260446748979312225a46dc93111b5241e4ae8990909325ac42448fb92d623ea47fc97911fd228e4bc88a2908f25e4423490592f22552481c97912551c664b487189203259c38c4631928218c247fc93f0c61164e48e85928a77242c29d4513920a144a464c9030a25231e4808512918b241c28948a391fe144a1cac8c9072921e64638394909f23141ca426191460982069c87901a5006e427801a9093212400d4847908e006a989c4c90a06191401d92f6a25f148404d912e8efb1dac3be5243906a46328efc76f23bd483e2a2920ea34b1db48d251b38ede46ca8eac82323a9460e3b59182a2fb1dac8be51878ed6461a8bfc76f22fd0af63b782bca2df140c8b744f989a213e2279c4d109e5444626891108fbb1db43ee47e58eda1f923efc76d0fbd152626985488eff1dac3bf47798ed61de23f1c76d0fc5037e1bb80de871b0dc41c6466b8ede19aa88bc76f222d19be3b7866e8ccf1dbc33351158ede4452334c76f0cd119b63b7866c89eb134427a463b89aa18ea889c771222515ee3b8857a8b071dc42c1457d8ee215f22c0c7710b011ca63949242a623209c8eb530f8a961752986c06d22854c2e4ad892f92ba24ba8f7c099030e033c8f780a6a61300ac1628178a60f23b442c52818b324a02982c3110765257e498895e8db31f4436c530380820bac326884aa6031e4c16a52ff81362164437807b017204c40ef8252a5f7018c97d431789460c5c1b252fd85e202c297dc06507654be635086d8a5ef137497ad1930d814bce0e392f1809202b2977c6451e41217e46f885e812f06c43e64095812a007404b52ed8d560c3c16852eb8c4a14c2974c7b10b794b9e02b923aa2730e5438c913911890c96035832501894b9610283b2a503165c39b493d83b22bc2465c93d072a23a4465527b908249ec421488b92f6222a8dfc6ad250108ee2de823b124346fc49052d78b42082496b52e3a0023be477281851e4d400680081810336406a800d055031e4002970c2ad010137be42c886392f6218a6f6cded1bde0eca958c03525614b7e24790d4a19743243d390caa2370dcc88d52dd94e629fc3f98a7a924b24944ae88f0a5b716542ea52d987a6096296bc17525ab00940615031a0623d240c88eeea06306340d29030a5a71e5c3f052d18f621b0a637c035055a028c8ba834698af31b462b87f318dd4b3e161851aa59b45d41a152cb863e0eca964c04b01194b1e3b880690b014ab62eb85d50f261d5c95643f786e611e41fb4ee19dc206640c1819d1dd93b8696381a503223b82963ceff031a4012962c61f24151aa639586a90cd61bd2961cb8316ee1fcc5bf52c18c1e16f295fc37307ed4af619186ab05a115fe3b8857ea577227c11952b9890e0d0a95bc6af0e6d0b1e163851aa56b122420f52b38d560b4a45bc8df116d4ac6156914c92cb259438c528d86461aac946489992762262957d12911ad4ab62b092970e6d4aae020864510954aa608f9216a49b2df42948b728107082492640818106000404052a78262095a952c3a909794a8e27d852aa543219c44f823aa53f0f4c15a529d8bfa4a6e3b8812b0afd21ee4b5887aa533)) (q (ReplayFast.packedGroup 6 0x540e0289361a6c2218291ac7d9246954061049252a9ff0b9437e86c2a9fb077c2ff54fb85f249faa7cc2b102c153de0c7858b02c153d60d094c129e745a42dd447785aa0b4423b831d076553c602d84eaa9df1a8437e83010dad505e0bf9416a9db060417280a4a9d714640b882d6825304a408f808ea9d30104a3b513d811e0244145913ca9cf459c2e054e58fa217a2a71c1d129c30bd405854df803e02b24b0c86b12c1487e90f80a689d3016c27454dd8b4207ec2ff54dba55a03c420385bea9b31ec42df53698b164da2a6bc9250b7d5356282852ca9a7224c49454d1a236493aa67c149096a0962a66c9250b754e4e0a3804b094612bc25a93b725f603549c954cb83ee030aa64c14b298f0e1408354c590d221d405180010171530e01582d4a98300f40d080a0a97f063ca5ec041014152ee26480410aaa0684050886110ca219c45188ef22ce4d4e9a984e0a9730a7491d54b781ae52d61f68178a9671b8ca58c2970cd152be018922105220eca3c8c115044e04fa3c7c78f0f22146aa56c46b0fa50c9e19394ab8402031a8c3c1c70ba9210642188410e9a461aa33c03f0c8e519aa54c6270a61529e3c59200a94b11bc95f54a380da0312a50c7850fa5527e2308494a93b1c7439085f30afa0ea43f0549b8dc21f8a906c6dd0fbd1c9e38d87270ad1338e224920c98a3039c09d4c4f82d60fda626cce318a2313c3398c4c99c7338c346868119b9338e671867719c1472e40083c30eea472c24a54998f1a1f8293ac58724e9514604d81ef0b22514405c54978b2a146aa4ac03f29270bac051549180020282a47c647224551b6265946ca91b1a6442688fca91712043f25489837602c2a43c5d50bb616143d09485914625243615211a42217f424087dea84350848cd5483836252062cd85d4a8ff14642ea547d809a073405953d9806e4f62a3dc5a10366466aa3cc03528ef066c05054758b3605e242bd36110ad46760d5919c9093212443254738406030aa38c4bb04b151be0f080b8915722ac4a9546da4821a84a1b40d381a6213aa35c057273b00d49ce546992961b02a33c6c128cb449405154638b16231a9bfc0cf26fd518601e80a2a8bf4f1c39b545da25622baa2dc61b0bad516629281e901794bde26486450e0e4bdaa2bd12b287151562d08218a8a725344a9885b114e22dc13b8347001a08ac03c545190ee2422a27c75d07154ebe35593ae918b4c0c462544d801a01f28a7c4ff0076453aa25d3ad0bcd51263839312a88f1e4c95f544585be1a84a1e9412a88722a413b544190be01f2106c20d01854cfe01382d0a29f453c326933ea87f002c03c541b8b3e506aa1ec951118950ee023864d09c150e602d8521017150de47d88c8a86b179c2b784f4a8670c0405e54318092451a8abc52722ad50be0dd80aca85b15549c7892526f950ae3d3860f0b81509e47888f510fa217ca1380eca853175c2ea87570f1e1cdaa13c00b00f5509606793f688f71e6423d87dea847014402293d9260e4e3aa10c47902f14e3e022938ea83f07a430593f2a83b4df49f488771251506e357851aa8331b5c4af8874a82f00dc02893d910b2215c445912b27d54aa6954808ea82b07848f454138c9a44daa08c86b014d503e0958580a26f1a8489b540d80c2450aa05c52311454c160619305018950261e7838ca80f4ef405352cb86364b2aa02c20d041e0eca982c47d2609500e2a2857ea6fb182c9be5401836e035c0bc53ff8b2a174a9fec85910c6484a9fdc8b906fd4fe61cc8214a7ef078c2c88160a73b064c9ce93d8a5cb01a403583b2a483147c9204919840e4b92489c9130e31243e29a85710aba243c48c535f8b1607849af8160a7eb052c97d53f3a7d24fc611a93ef913e21ca9f6c07107654fa629293e8a7d70784286c50d01714fa60f480b8a7cf13f49ee53e580b614840f0818127c702e489680a08d9b1a8436686c0a7c30f3c0ab53df80a201ea9eec0410c8a4f6e9de80a0a7b304dc03d53d78d5645529ead1e726294f4e43e8866a7a30b7405153cf8d3e0b5a31dc2670c754f360f7895ca7974eec89753c98a4a07bc05e53c7820e1d7c08453c58f260fda9e1c20324a54f061e6838a89cf147c32f84e6a77f010416e864901464ef68f384dca77721bc9dcc86301454ede08381090ebe0e2a9dac0cf030e24ea9d9c4eb05f2196c37752738a96135c939810aa76321ac48453af86460b5a9d6c8c712594eae33493a98e6215f29b9c51f26e54e9e2d283f502f14e962929120a73314949cc411189d64794897410b8222007c08553a38b32166c95f53a1806a0aa49ba930724754e7e2d18736a73b37bc050539b834215544b5539983de02e29cbc55501d94e4627e9390a72b45dc0535393855e02329c8c64909b94e3e2aa84daa71b2184053538ba25a029a422c84510861e343f2538988f61e643f25387818601a41d953858a7a15f2999c52726654e0e4478512a7030ab4281807d260e136a9bfc5911212224c0b0537d8b0e16ea0a2c14d02894dee47a937990d602829b9c64909fa4dca9bbc8f711d54dd6324850309b94dce26e865f11d623dc275537188ee4afa9a8d35126d14cd60229334a6df150406f536d80ce023a9b5c7d90bf94da6067818b02c14d9e3ce83f6a6cb0ecc9b1c125025200c29b0d12b01714d7e44788730171) (ReplayFast.packedGroup 6 0xb944aa527989a649e2a20c503055a51048b756498376166c05680b1003e008c1638178ac8f1d6499d542582fe5092b22c1b30105590e3a88778ac8301e40068276ac7f0a8c59052b1806a4ac46f7956aac7b132c2c3851d114558ee2fb87e0ac731404a36519d8b424672b1bc5870b7d4d9e292943482e305c49b35443a8861372accc1e90a4a182c2c39598ac6b149405c5441a88223d2b19c53d0af558c6122808ea817161ca05562f8a024902b16c6a10df21b02b15c061247958a616e80a6a7e707a49f956278d524afa4c6c2432a991f4e233878b07c626343e9525fa4be02b2b12c0d702e5588e3158530ac4306840cf8eae8dd31ba428d561f8f121eca971c74907013b8677092e2ac3b178449554098ebe040ca04561b8792322ab0cc73b0ee9585e89280a48277046409d5615919a46a2b09c745070158461e5960f8eb20e2ab06c82b07ae476ab05c0fd03a558264669200aab30724b00473f8e7e5562b03c74d0ef158163c49200ac0711fc3f15503aa06484aa49c0412926479ca1d51cb8e76472aac1c47f293147b62c5958323da0292b00c7bf0bad57fe3c587d4abfb07a481553fd806a01449fe807cabf71d7c61c55f98d124f6a08bc753022d57c6af88160abef033c07855f587a20e3208bc3d10efd034608b80d0a76714849d955f38e2252a2068c11501a257c628480b8abdf57bc801818f20d157be0c0819b205157b6af68181030e3f2aaf6cfbf0326400aaf5c6270ba957a642d8078abcf579c7bf81e31f55579e0f781e120d557960c58eeaabc723bc464554b89a2134caa552a9936200c2410c3d71042473a094c47d011e024409492a902960a2c1d955e1868645d405355df800a0582aeec34722ea0292aedc7510ca547968f29240ab3356642f355d98ada460c04655d7887e130aaeac0bd28ba0d0aae9c19b0149561e0249586aba300fc9e855cf8b3652d2ae6c7c10e6d570e2ca95c2a473166c0de9238ab970ecc96583e9059d52de1f6817281a3034408a816097db06d4a5b405380a62fb2ae4c05300f1571e0368030ab8b175c2ea851b0f821ee42b09278ab87186430055c1836612daadfd333060256f2aa4c5252a9156f6a2e8340ab770bcc05855b985e602caadbc5170de925ce4b98178ab1b1224ac655b58c4214b2ad9c82f04b156c63398b34ab5f0f3c1c455ad8d561bd2ad5c067012156a602d9240ab4f145c01855798632528a0f2c2f12af1016602c81e50171215e42b807aab4b035c99685a30f9a568e9e385650211568601384c709ed13ae28f84eaab3f199c336872b237e4a5c1d385a1257d5676282959b80ce13daaccc93310ee02e2acbc2cf2b2b00ac0bc55938262181c12b5591809202baac7c17b00560b3a8bbd177014956363d5841ea47f12bc91f558b83764bc2ac4c0db03ea05d2ac3c1c5015556160da8082ab07063c0b05581a2d20292abfc7b10d42487aabec4410f91079e0f391e8aaf70fb416943838b4a0fc41c144e98a4213a29d9c05b225623dc9d980baaaf30c34057801d018955de2c5818502c155d60ce860b0b0e4ba2ab9c0492ae30bcc057556f8332029aa7ec04109b550d62c389032256182c9f481e9009e50d2274c8f72256016c27480b90ade53f29d0c50300a24e82275c05709d555b630c852caad70b94051530f82fa4c3a2dcc4db124a16e2ab4c8f312a21afaab3c12b0af9485e04784f50246485aab2c19b26f316f49bc8928aac703742a45561840625faaafc8ef09b1557616c80aeaab7066ca79d4f3014931461dd8c509257046c4955559877a1dd29f6c06f27d9555e3a983d1071552060dd9480aaab260443055538b2a17f289cc18d130132c602b84ff00f52fb602a88c2979700ac010810c8abb14d42ae4bc797da2f1c07280e319612f1e5e58bc6979b134428d4bcb979603a45e6462f8c5e44e2aa8c1812979553e03684f4aa9b0f54260554b824615fa941c3a90732055a1c1d28302f1085e10b838297eb14842744af595ba2bd40738afc97db2f1c5f680e717e924ee067893aaa9307bc8f4554785ce029a57dcafb15fa135c5814b87970e2e4426b8ba0aa8b071c058552b8f82193a646c1cf0215322e39e877498ff172c3ab87c298f317dc24087e298ef191c3228f888ec71d8c1e4811510f131ce6458c890d0a32320b2c0cf007a54ac0b24c7198e2321463b83fb18fd31c66388c79080e31ca638c401082631c2487c5e1121d54a60819528823b048408e8030aa870104051520980a2482405d55418dc613da190cd7300a234a218ec31d06420ecaa9fc1c92a7b1efc2ed553b854a316a4c0d129225614944c05539854a0df413d553786fa3d7aa9ac64509b954ce26e88a9915209eaa98d30722994f6e02093daaa5f15f427c552d86ea099c94049678992259aa95c88f10ce029aa87d50f1e2d41ee17682eb20f554a63af838eaa4f014405b552588fa11e492755238ea21dfa485c78529421ecc485898aaa4347f449a40bf80b6148405f4bf185c254625f7cc0d17de101c5f8551f881a057480c551d85ca0b7c1718f06aa3723344be5519808247cc26d55178ede1db4376551580a201f2a89c5190166008416a5511831a0292a87c2e91e094e0601d938090971324425550d8c8a191c6e4550b819e06249e4d3c92a13449c49d550785ee0b52a82c70d0a55))) (q (q (ReplayFast.packedGroup 6 0x8e6306848f0471163e353858f11455d8e14b866caec306049fb55218faa5484308575f8392176abaec3cb07655d6e3249442aeb30dcc1ba924eaeaf19349a8c58b26a15d26ba49276aeab148cb57575381b21592a22c523288954c601d916f055a54c2ba8c6a11189534eba394d326d15d3e91286c6ae9b23ac8b2574ba71e2494ba35749803a532ab9fd1650c9a0ba4b9f42518186009408383cb04a15d1e2c58555031616ea302c57f0c095d168b28e9aae8705645d6548585c602742c59484ae830b8c3d886c6ae7f1ec4b83573d83ee0fb4946573b85b24dc2b9cc7b1032216f2b9bd11b24cd5cd616b82d105ee5cce213843304b15cc640d91a4ae5f07dc04b572d88ae0b04228572ba8120e343ac85daae5315042b4572785160ad28adc471097d03ae01d813706fa0654075915aa50f060c09b837d250d5c9626e9723a3261b12b90c6a128155c7e3d085da81d70054075571d8d42147c451544d8d42147c46354278076459432682df054623d4a21885f28990a160ef8284a72f00ec09b938f0aaa065ca134c3fa71e30fc9cb571b85c652163d894849167227c459571988ea1f8a38cc8dd0845164e2c98718ae2f4e3c2aa819729cf539c478571583c616442f457138aaa41a2b88d0690f62414ab87c0d704295c36256844ea8b71654a2d491387be107a2aec53512261572b85c6a10d854c6617187b1033a4c62ad6c76d0ede0c8cad657098d421bf4b7d53038a3e4c0a928c02b01964942981c65f0c8a1bf435084dd25ea251c479832d26055c1e479970592a21b1a9bfc09d26fd5c0e239843f09795c0622d83fb23955bfe32692f4adfb193483f56fb808e193416f92f4adf30f342228388adef012c0a180d502115bd60da8178ade7047c1d952b985c64ae2b78c8f724815bbe47696eda2ca3c32b75c6a125e94c861a181df26414a3e0c1928ea72f061401d8137019e4e5ab74c2e325a14b5610492d502f55b9e26b85beadcb05c416b535d82fe4d72928d25102cd5b8e17c94a2a90b1a8437e948491bb23744a9534787be4d1ab20c137284a224444683eb10b65902b70d6d50d8d5b7e04e8591288b1324a2256dd891e183411b56db923e55d2b6cc0470c9a504c4558276adaf254436245e783c616442f35383813a16449c19424adab5b4c1a3551385e649be1f681b92a2649bc05956d3929622c2a25c5870c16512ab57c09d2d5d5a6e2d0969aada30fb422956cf88f20852b66c64d05be1b02b65c47309795b260d99624ad8f123c1a356c5833a182caba8921251d5b0e3dd9280a803166ca0056c18c1e401624582369f6b01840368506910b22147da8193034240127dac8851f6a3f02b5fc1dd2d360762106c06904195af62c5818f0b794c160359304ad770c5406350d78ede1dc403684f8a00305f40cc81932002435c0418fe69f8f5aec0d281a11f8d5aee82a819f1f995ae682b81a520e553362aa94cd271d5ade29e8564ad6b029c8f384da91134e3c4449368ad67385c2aa8d92ad63066c9be56af8b22228ab56c35101895aae02b9682ad5316440f18162ad4f0dc41b98454ad4b0ddc1b98178ad4741040c78ffead43166c5f6569f836207dc96a87cca73f16949cf569d80c247929b8c2d526e20b42101c203018d5a6e06b817aad331c743958654a70f48549c356978ee204ac1d95695889e05ac22b569386c20d8cb48c3d305715a3e01380c48db3148c36c4d158cbe1bfc3e88d14ad1b047c0a94577824e15daa21c047288556960d595a4aaff0bb4abf5539808654e2a28c52528a14fae0bf93eaa6bf06149af5351808a4d42964c09d259147b60c791eca79b16449e64165830e0592a33c2eb28cd4dce0239372a6ab14449aa52278132489ab33c0372ccd09ce01c8272aadf00d4ab7551185da5442a64c2e520f54e6e02594c8a7231c4c9755375808e4e4247fc03926e918c6264939a899f133c47f436d899e18c2130c36d04c114ee266853aa62b011498a498d88e62632a78c52129e157fe23395feaa7f18a4a9f54a788ce529a918c1fb24614ab60c592aca5eb4bd426e5611887a584231dc6ad0c7554a61e7952899c71d64671568b824647aa907c771241d5a263a7877aad0f13f426e53d180824f42b42cbc1170620045e1568389fa4902b40c11f043159fe282852eacfb166c0d885d6acf70f2c26256798e424772b35c6fd0dad4f469e882dd10d20facb3541f980ce47920fac0d703f212bc0d58bed07da0bbc28c962505aa113416981f5004e00841c294aea9cb1824a724577824615dcad156778096023ab3ac4af2ce70c3c1b15671861e55ea4c8c04b028e2642424c36f06da010442494bcacdf1414942566d8c6644529eac04127aa5302b35c36d06d200fc13c530fa9fa4c3ca5e496b899225aab34c5552875599e1b783692ccb04dc0755255836e4952b31c6250a5509ce1b6836904e55986414877cacbf1c1c360541385be504ab2ec59b037a1762a16c197285907e60d781f8acb307ecb2c565b85de0fa418582ceacb316840d78174a9eb182c2c394f4acaf24a443594c0a4e3186429851e5809649c28acc05b0a4247948ac565587ba4772b29c65f128d485e02480670a0a485a945c25b05f24a2ab28d12d2a9102066f78080a5ff014497f564f81ee00c22e1c5c30a35593602893e88f6721544be87b2ac97) (ReplayFast.packedGroup 6 0xb1c9ee895505b23e3418680c506c60d8403596909f1b2e242948ba1045a08bc03d8b79009e0d4c06242c782be45bc47a886b11e625440fc80411f1a0c64053830d261a3edc062802700523ffcaca819f031a5abcb5c8fd1200e50042cd82c6ab2b5abc82b4fff85a21a7cbe286f722d93ede18682ef018a009c035806925da0b446de8dbf0d3e572c8b684a90dee0d8a7c6d16f11d623dc0fc82d905d60c3498680c5207a009cb5592ed2085057e8b788f510be21ac475864527ba255416c82ed127e44ac0fc84c91f1a057c90c8fb7030224fc843962b201d057e0be8f772072014491d829d02be0fb4abd82cf0a3256520afc0991ffe5a8c0af90430e224bb41af86ab24c200bc2589497236a0b4a0afd12b0d42149c05c815f11453e3649f81f900820be4be392192f423e347ac57a180a24f7c10f80b69f1b24fc7c697a0af8f0be47bb9121061e149c82157c58a0e14babe1c61f20e15ef68ed91dd0ea21762baec6070a653f761b8975c9faf0c3c9274fb79fae361e6c38d8502fa06040cd8fb71fba0fb491c859b02f200ac06d80dd2cb60b5410c86ad0c3250a2b92d6a1201d3e360c0819b1ed25a847c656eb8fb249861879260ac572fb428c957aa75707e449f8e8aa15707e481f43118f52122c21142038f9e4b0c3fa87fb174907e60fc90ab24d607e485594a3040613ec18897812261080e0fc8203215649aa101c1f92dd60c440fc82032156528c88585072f01080e0208203063142761b9837505ad0c6635086450df24bd2188c1f9213a0c4418c962b2e490c460fc940d03f24274b9284fb2f220c44ab0897f00da553c27b81fd27555c96a519790a13b07e4a0681f9213a5bae18c94a32d5f141c8a450ab861a07e284ec705040607e4020909d2f62137497a88f311ea1a7c4a8886b0d8e029c3d087a90f4e05f418680c5018e009c16882d705de05c484590d8a13b010432296eaa1371e84b5a420383f24c3417582d903f20104264864509ba23ac84d909d061a031410180c7004e42ac0fb82d10a3a404434f96aea13723dc26486a1061a031410180c7009e07dc920900d2eaa426ab3ac7a92f1d4d4e326972486cf3ae427f90f483f35e1c1b3967526a65ef4af9910503f25f0632291e683f35efc27d84fd1ff207e487d57bda6a65e1c88586f92f0e4d4c88596752f795efe2818ebeaf7b1914bdf5131a2623afa8f3d31b23ce4c529a9c36709f645249a957b989fa43d2bc8c50309fa3ada9a9c70506ce13ec9a985332cea189cbdc87a72f221a84bd89465a8ca1b1abdcd09f2206193435086fb2f794d4ebdc967506ce1bdcbe084fb2f865e4435084fd21f2019c8f2864526a63fdabc8c7a72f215f0e3d38ebd28ca5e3abe0c6f72cea0d9cbdd909f0c9a440cbdfc6a12f7b519436057bb89f64a12bdcc50306cd5ede3269334af6b149445157b38f4e5e3abd8c64d21450d7e18782ef06bd5ebe17792ecae0b5c14434567585b20bac17697af0e2259d484357af86ce13f428182eb09f65e1c74d86452146429484b966f00ce427c8f287a71fb6371c8c99314af5b144cbd5d1670b7d5ea61b883b2af4f1cb43e157a588620b52bd1c7a7219d4d269a4938eaef31e8484556738d421bec35f508b8c4e175a6e3c6a10df21afa1b3d7872ef20d9c4aa815905b20bac17686451b8e12bc25a90d50e0a5e8c845830f0d564bb438886ef04ce098c66f836123be141415c4dc78c8a0bb417582d91b8e4354bd1967321155e8e382804109ba23ac47989510132132435085270d7e228c3d087a70b0a422431385d702fa4f726e3c64505d60b64b3993db02fa05645c4804109ba23cc4a88dc71fbe42b431881870d421be485490130d7e189c3d0976e9b8f2de43828bad0a522e8412c8807101a2ec43be8bae90af014442b4367af0e5de44aa815905d60bb41b390d50c8a1c146e34ea18c4e070c2eb4dc78082137447a885f11da37146e393db17122eb40be85290e223a8484593930a4e4bfc74b43678082191426e88f510be070425782eb05b205645bc8ea12f461bdc1b383630ada2ebc405830f0df242b2bd1c159171214a45d64ea196f209645d08131028e4f7c8c18ea1101a2ebab39c7112ce507d65f6851503e95e8649f884b05da3e1abcfc2ed05d6421abcec2ef06b95e6e37d957eaf33165427457978df61a84bc957958c4214cab83c64d2e0e4592bc9c7a9033e487abc8c04124515e3e37d970aaef712bcbbd56eb8df65baabc6c19f014d5e260209788af1707ec0d783ed02ed51960209464af1351948b65783af060962bc3c7132c455e16187977aaf07047c12a57818e264cdabbfc6a10df24c4abbec2eb1d354cde3158532a347051c8d14145828a4cdaabfc1a52afd5dee1778362aef324fc7c557778c9a1b129a9c0410342155499a935326355dd63129504aee7066c96057718302078cb6e53538a22219c8b3886511de4d4a960c7a725815ad602085d30bae152c0be96b48ecb1d943b386d4aedf166c0de85d6a56f012c094c06124d604a492951bf85ae46fc95b53ff8c324ffabb6c64927b54e360c397552719020615180812ba154f60e7953caed71a8437c916caca71914b29568780821914b43565380821be427e9652a9b315542c394d8ae1f0354b8757698386176abb3c1a10f4e487abb2c51d2d5d1a9e32284fd1095)) (q (ReplayFast.packedGroup 6 0x322433f8c9aab7b56f405d55a586a25c9aa59c04b2b49507e0cb941e878b0f149ef53a9aa9e01b427b852f12fe031409593a92965094606180c7003a0a548c28251270d617627d8062b0b7166c0db85d48dcf1b9c14b97feb0b3181c29645a590d651da1f8c5a507e1615e0d692f0a9b3068ca6c5855ad7e05dac29d12b22ad614602084c90132162c4518861307556ee0e895bab09f0714add584d839612dab74c6a10dfa5ba2aeac6fd2ba9025e0fd8096a9c30714a70534185ca574c434886712a2459c9a085112ee5612e30f9504aa835504297584992fe14b42fa954ea97313eca5c4639852618e4335584783c250e298bc0a510d2219c4a8916719fb4c5c3624cd78702069c44a88be999b1cd43918564999706340cf8f548fef33343fb8ccb0ff233f23fbc7f7101e335a666c80b10121fc466658458c123d02090c11f0242030a772cf271da6062c77258438fd22e029b7c203175105a6092816901f24dbac20c7a7245160fe062847d018560f63c583e2b077063c05045458a8a049c06f583983764bf2b1ac0512c692c8e3a891dc86672ccc5948333164560de7eb8e22b06b01b427b583391160582c18c37306ee07dc0d58172b05f1c8c39a837106ee1594087515d80964572c16c00d229560ae15482a51a55571e1ba837709a2571abacc2f92eb160a61518dceb04f1cd41d28e0d0afa553ac12c13715bd608e1ba8373275d6086c088210b03f60246cb581d854a372ac0dc487134d60662aa8b44b02f104461b581586e60dc45afcb5f16ca101c5c04d399a720a8c6ed545da8ba4ae2bf3c0432fcd4d0e02493429faf0dd41b98fd6a8ab0e841d2837306ee05cca2a96a4a8af515c4304c758e661c8c1b8837d05d2193432b8c74b0270be4927534386ea0ddc2689342a5ab168496a5811837a6022c07c7452c3d60361c983e2b017033c9af58098b365a92c03c109079e043a8b0d1611e1960160c08e80adeb2184a7443f181ae0fc4b7a540ba8162182c01c2ed2ce960069c285d8afff18dc33457fd832e3cbaacbc2ef2b2d5fee0e785d8ade30c64bb580012de22522becc03f1d3123f6bec88fc920f082406348138f5259d44098907129d5cae1e7972aafc75f8c432562f80ae58babfcc30d05de0fb4167492d83c650942c8892c91bb06541be82e90f522372bfbc3df02f55fd60f191eea8d713fca3557c781ae5bd2b55c58b030a4b021b6c25f06d958e602b851f2c715046a088952ace71ea4be35377a2de4ddcb55557b8f4e59caa46c2ef2af513ae32f86f90a020aa4323948d09d549be17a926e91bb0c4446e86c6afe70fb40ee40eba2ca23c443e864d05d203aaacbc59b037a565abf8c8ab0d81179e2f39424aa8f00fcaa357ef8bbe1b52499c1df23dd179e2f388931265289e513826f14615fb639687c4afab191cbea57eb91ba0c42bf4c2ed05d64212bf3c37d04f15f962d78ed500863c222d7c03f007a3f6226cc5af09b125664ab895911da23ec26e80012481351e27e8f369a8b351c6a283b2925b222c49685e8a707148c9c157e391de1382bf0cc9718561a0464d48a9a2ca192445457df830e406ab51c19b2d454ede08f93b6afbb5a540ea579d861a5e72a97c7350e5254babedc4bb0c5209627dccfb9031a06947e05713ae263f2a800c19b20015f664af86d4afaf047c10a57d585d61a8437c8964afa71efcbb755cd8d4225923dcc7b92b995f4617782d0a3631c948d857cf87aa054abe6c17b03b55f2e32491e6a69b1d6c9a68564af931e849ff53d980a24f62be3c48b083d5f16a2a8178af531114086557780b64dca987c4690c322184475930e856307841589576ab274e3c478916710fa155444480cf2e8e077cac980ecaf43019c28284f4af330eb41cd8152ae8b52bc14a83b2ab2f0fb4acb56af91da5a4607284daac57019c28291e4ab9f063c4c05301a6024dc2ae5cbcd0a0d11a630c9798878b0f14028912101720a0423455ab8f5649d2acac5190bb150561ab835105a1034ea0a81e701a511a608a84692265517e13182d6a7eb149442b52db8c324b6a9dcc267023e517a9d5c1e12aed4bb62d08beca457063c740406380c625528b8d3a70fc24982855c04b01224fd404a500d87ba054a803c4750de13ffe02093b89f6f11e410c406380c65e7a6ebc1bd02f210d4b2e406380c625526ccc61f0a65361e39191dc97130ec41cf815282bf0824061406382be503403180410c8a137447a886b05d60b640fc903f27ba48646c340639f6e19140ac815f0082137447a886b11d644ac17582d924564f74a748b89136605f40c085051b32018c0458ae7043e50e480696a12131018e0258fff1bae0094042806500c64e6cbd481069baf012c91090069b333664b508dd6a00f012c7ff808d0296050c04283b304c60c2497682d105361ab43334fff861612741ae4fb785d642aa7c6c5052b553a5e35591709cf706f4ae742c783f23a420afc15f00820b1c73d864509ba23d44358e9705d60c6405381990302066c0c9830d294603140138f8d1d825ebc7574f8daf8a1c447588e872d4239da74bc15f1d350d8e177962a858f39ec1b1815f00820b1c053886511de5d12163c15f03f2066449f8e9705de0b1a73dc15f27550d8e0af977c858f3a2c0c0819b0326361c73d96a11d39057e0af916f11ea217c322804102b2) (q (ReplayFast.packedGroup 6 0x1a4433a868f0d163192348c6910cfe1a0c62e469198b21a5c6814687879e0e2c38f9557289e0d6c15c8be7011619ee34389110cf634043488d028cf719fc33d8d089223338466e867919bd1a1e4888b8b0d0e1a2c68944a388ea0f3c1c5871f2aae513c251835b06aa0ae40458c7317ce3224488868b19412f9e9309114894756bc07e80f708e605cc23a83cf07161c7c08096112aae513c251866924c20d6495944a38946316c1ac80ab2fc22fcc5f38647315a3c1c0c0900897cf2fa43398be685370f3cad780f70202555ca278299053662e46358c5b06b20d4c94995af079e513caab82990536098cb274bf397e619cc3468bfc97e7329c5f4840d18f92f96607867717c510765f2840b083a2f643468bf297cb31142048be50d1a3042622ccc50cee3112679cd0f1a1a1fb467952358d022cba8cdd7c502e531ae14998ce853700bc28b829b069e0b5a14dc02f005231ac14d835318b531ae14b8c638a2e00bc16b498d8d1a1a1450f430994422b443448ac285330f3c23795af289e0e2caab80fd0e361c747ee94a504c64fb4c688309053200a428a851723360b444c6824306aa633414d8219246a567a14cc30904c603f407b81012c9e62e414c8c5b06b20b4428c919b0e26263262dcc5b18d634246318d02b1a356bc1e7838b0e364fb425e824f028e141c29653ed879e0dc426893ed2c9d2a562db85b51529633e14c964eb19b01ac062525d833a0ba43d8925c97ff16dc2da8b9097fb2f84616841d18cd2f5617687b1262d2f46b278515233640a25e7cbcf17a22ff42f28c0697a3178c2f08bfe979f2f445e785df17a9632e07b81012812593c95489ab132e63262d990ceb18f631458085b115f963165848b990b662e9ac61c4ef0afd593e080964eb1730a34c5c43c5807614949fe86310142219442d8861225600d41e254b3828e52ca494c5cd0a5916962d28928b183187c38a541d832e5072b5ec7a72d7949d63d39274a88719241549442aa8301b4aa094a2b17f21dcb2653f583d24fd2c5ed12d27d14eee02093bb27d14ef601d93bd248d4a86a3c819b254162ee0f492e0a5670c3c95958b9851200c2c5bc7950fb962d62a5817d12d5626e326989ab1670a2c194541180825044bb558b18a06018aac9c18b2b254b1e4bf92c7018557f6af390032bfa3dc213dd1b50902084c10c92d3024a05e213ac03900f1001e13d800704e962be0269146b15b191c81c58ab89a2141a398c58b013a58e2395c7310e56169a67ed263129633f2c54c71324d9629ebd5894ea6a7183c3069100a4bb45949a988f10a2249729a9c04726a5629608f98a38bee0852919c67d0ce23122631c67d18b9316e91998a318b619cc63158a38d1a1a0468052338d2619e43428c5889e31914919412da41e00c4278812d0b01510601d9440b14306fc837543585524ff27dbc525033650d2037d255280206dc0378fb6930306044c088612aa1627e0f1818123865542b6dc5872e3a5b6a9dac473097d449e9da91272a91627630c852a98731d5c61c52ff91da4bfaa5dc0990b0e1494a5d589b85d65f8aa7ac55529e9625e2a0853f02f15556c1d818f2aa92166a8a885911da23fabd1d1b5249d546ea8d9200a2ff0f34b0746eb8dd645fa8d4c371079a0eca24dc4652351125e24d8393092d46de1db91b7293d32be80c81e320a532b63d497a2883310642058cac87eb0fd48df43fd87fa10542078cae9e2f5474a648f16a7bf04dc9ef4fe78336064c7f3580f880e603ab78c4fd2de15d962659764ae0708fcb81583d8c3a625aa10c0d7284159c6233983c8b5f01042d754038d5659c29c2c12b2709049e0939402ab8b073cae25273808e49caa36c51f28d950a628c9428b1331e5428d560398f2580c06355e990c252f2ae8c4fd00c52176426885cab330a8c01a95d12246219400695e8a9234704a5e5435a86a56644309490b12f16548c3411180b61f6437886ed05f2196c08858958c4214c2c49c525013644ac451800f27d162461928327270d623e30f90d0b11b1a84291966aae3b132cb8e588b84160fccb4d5889a33a405a03ec039054601f2a1ec6a1287a44dac43c2df04ed54163159504a9ff1a84a7f56c78e020c04916470b8e165b1ac42c4ff2765610617586fb0d426102c41c7051775616647588f72d0550ce90d86ab0646009c014851b018e05c492752e18a4e50ca95dd2bb10e51f3627d985881b7140c970406f80de036c27a812b0f996206129825507aa05529c2c5f5270959c6177967089b3191435084c9129623b446384d91b8d61fe3d3987d8f624352ac9c0452b254d3e00f934eb0f70dc41e69214b0f30cec5905631a4a60184b185877969a2d4435c8b4ab0eb0b94c39c2eb20fd45ae0d0916b263542de3838705216d61c68dc8106aa8f0694aa3586f807e028ac36c4e910c148dead4923730d71be432f86a10a3e1b5ac34c43f085310a416a586789fa3e9a68dc6e508fe1f7a68bcf2d19ab0bac8474cd1ad0a335468b8d1b19a133563f887f90fd63352c32c7312225346e40587f51a3533463f887e919a1346e4008d1ab0c7441487385551ff1618685990bb0aaa3f82652c3a50e6a15f2651c34f07a6456a640cc8119461fbc65257e380825f8c053507d85d60b9483e537b80824dec270585f9e320b7c78457278c8a191c7844c89992e) (ReplayFast.packedGroup 6 0x2e543428b92865b2cdc1968b5a85270b944124223844623542948b4d169e1a4c5904223844614a42a44223a0d22d245788223161d021613280fd087210941e784b302a6055c08080f7011602141498393078e2eda412c2df1e1d0e4e21c843b096212cc212843d07f223541c943c784c6569c16a439381563d0483487e709f620941c98181078e0bac5a88b3f169e1cecb0f4825a102592c848429381fa0f3c25981530942209441c8c5b01fa0e1c07b8101084a10f41b8876f1fba0a4c4c295a70f3e49e463549858a2a00c2487cb991762135c5c6490b977e1af45d7426581fa10e44c2824f121e10f421d9595084a530c13246cf8b36165c06f4265930a03f421d843d04ca186488985433001152659d8b4d16a22d3c5a986cf0e761fac4854265961a26141e782650ed60eac3b7824f0c4a13142a4808b162714a462d45498ed61dbc297835b083909964c2824f121e03f421d843d04ca11d4412861925a61762132c0fd130a093c1e78265070e054a132c0fd087a10ec4c2824f121e2c34aca8439084a0f3c1b88549071e0404132847105a5099626a83711fba4bec1328030961b261412793e08a934a042a4498581fa10ec21e95290bb5243e1e7810302a50ebe1d79304853301ac14c48d59626631a3e3c5551f7d0f1e4c1897d12e223341e394a717822ce46078b9a878f2db45938c0f16cd0e4e5778b0304da2bc214cc3a7075e0a6214dced92bca3d0214cd4af01890a360d094c127a603ca124cc0d17f616c460040fd85360f3c07e83a7097a093c12182490532591cad794090bb60a2414680e1020203dcaab8393162612dc7a08bd1031a632a1c9d8b92a9627a44f089f713da27ac60985b10236243a14cc3cf2c1e555c14c83c707262dbc14c8b6d0f8e0a6446a8b2688db1e142f1846d2a4123561e7829b01fa0e9c25e824f05322da414d83cf01fa0e9c25f84bd043a16dc3f38b71181d0e4e1e383cf053603f41d384bd0f8e12fc3f3824311aa16dc3a1840d0f122ffc4c1897d12e223341f2839305360f3c07e83a7097a090c58d43e588ca0f921c9cc0f19160e4c900815d161923561e7829b01fa0e9c25e8243163a1f1c14c829b079e03f41d384bd0486092412794090bb656bcb128c68878f50245cc83cf053603f41d384bd0492093ca0485db17221f1c1e7829b01fa0e9c25f87e7097a09241218299281216d41e38c1d198211940ae840d0f12480480d88d52c4a26141c6873917fd0f1e3e385b5079e0a6c07e83a7097e1f9c25e82430532502439d8be5078e1a343408c0917fe260c4b88774981350241e78a5f197a32fc3ae8c6b07192ffe206961e97cb305c620846502ba10343c4951b2c3d2dc64ba89390c2d184694c86108f8f045c99e83cf053603f41d384bd04922ffa07ec117053603f41e782b48cd327bc01840fd96e203f43e38669267a2ffa5f0cbe117ca302a5f0cc0917be19cc5f04c098d021a346044c7395fa1cf45834c6580e6055a626cb0916161fa45834c15865a2bba609c73d0e8630423e3c2492c1503f662680fd0f8e093c8c7972a981f0f1c64540fd879e583c07e4bcfa2262f3a07ec669176e0a6c07e84c30492502457e84c30492093c58491b9160216c48828bdd8ffe1fb460940fd96e20dc460783ab244603f49788371181e0eac91193e08e3f2f7438f4bff96062c1c3468aee81fb03f40eb468b96862d3c3458b4a96e331345b84bf98b36174a5fbc9872bfd2dc614c8c0f08e62fe2334cc0f08e60a640be8bf90cd11f1e60792f1250519a6a04829905363054334824f098620c43e395af02fa12da3e3c17d1dc25654932466982fa303c239829928120f3c3e386692c4a2dc45fb8ee097172e2c2d985b519dd2e2e67485b719e92dc60be87c7079e4bc40ab46698cd21f1e3e395ae962705f45ff98c48f8f0a645db8c0f08e6129c63291b902fa5894a0487c70c06552c5b88b13171631a43c791ba98d305f45b798c5173f05748144b8b8b6a2e2c2068b6d173b1ffc8824b8b8b6a435480d87ff02ba2db25b8d1b916d22e945d486010b3e46ec5d3840d17151f1e0be96250f8e06fc63447c7962a444c390872d0f8e2dc45b48b91162e2e9c0ae85b7081a406a5b8cb130bc62dc4a8f8bc296272c4c58d8b1f0b661fcc8824b15973a2e7c58f85df162931a681890d098cb05f4a0483cf17ed2e7e2f085e3173d303e1e78c0e982b0f3c2388c0f981e3f72603c4730429230612188c0980b1fcc60a4c03980630143f48c06989b03f4ad74c458e2614c2607c71b07152ff628a85d48947128c5fe8fb903425f7a5fec4a31dc92fe6b1295ae97ef583c2ed4bf383423f8a495c5e512552fa60ab8be7855e42aa5cecba9173a179458b4be38f52432a460c47311812f765ee867f0d2e2f825eecbdd0d022fda2a4c5490f3e1cda5dbc76d08ea3f724c6c7f30ffe3442488c4710ede0a5c7ee48c1a336084238fcbf917c61a0c6074687849e055a184c63d131a0c22334c3cf02a5128e25186691d9e064476d466983122302251c19f1f7110763488c4c8813067c7f5429b879e0e2c38f871b2b5e03f4b089557289e0a641b8829b1fba129423a84a305b21a1c20492b30cd1102620e8911198630246818d051a0e10245c5c7e921a9244691a8bae883b107486a89110cee56c2488cbb70d1a319c3f48c688d23))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4ae38393072e0accb8187330e46194421d8b2908760dcc1b88b2f164e2c9431983fb1be2243e6f484eb1b891a2e05483a307260e5c15992210876266a1c9c7330e46018402492210cae54344d94329931a33ca190cde10dee0cb4487897d064256746bd8af307460e841948afb0a4e1a2c0248b0d303a0e4a586c65f16ad1a2e586976b1be6197c3454b0d9292254c482985310d661ac00080a31ab12bee1d183a106521ccc39186511bb60a943238c3495e70e8c1d0832906ea0dcc18082d71c261a7c7048ddb09fa5bea4c2d247224a44da190c90f065a1bdc21d898515e6191c6ed832112152bce39187330ca210ec59749859b02348435094491aed25f619687288d170cb437b837506e625f46b58ddb1c121a2c326886912a24f3c360497d8602149c35086d712ae218c4a5868b1a9a504c6aa4911865a1c52487c39707460ad2485c3010a4e56f2460d7b71bcd22161b8837722b920e66e282a31a5d1a461b983710d220ffcc0b469186e60dc45eb83fb17b11a1e6258c5f18ce20d43398c6c8a930dcc1b88c3d06e60dc42008413186d0cb67eb832d072e0e8c15d87330e4615243288dc33056191c5974549872e0e8c15d87330e4610ec328950d165d0cb619687111bc11286a868bab16962ebc1ab868109410e4e4d095bd009e4882196c73307460e4c9a1866b0e461c34ac8864f05e60cac1cb83a3056a1c8c8ee872f074212fc3e284a1054a15241968dc4878f1fd44dd43938e22378438883a3072e0ad438683970e46477439986510726353441286910db61b8c84e43938dee1c341c983970e220e841e384c50d0e0dd41b9981324591a1e39187330ca235bcb938d49054a123c62443c7878e152434382a51a991a1e345886912a21a1c94284fb054a20964aa8dc88d1755acc3780411b911a1e152950d26ae37522a4c2a51bb90f1e1e38d5f0a9221a4a30986f1b0915261ba8373116a604c1a043c78e5e1c8c1d0839706e20ddc0258147020e05f40e181c10f8612fc1e38d6f065a354a1e3c37506e6604c8bb4393b0461bdc1c98549078e3474bac922d1a510f1e1ba83730d0e0f1c6a0468780a20dd41b982ad302656f41a0850b28d222c233dd6d3068115262a486338c8e34a22a4c64706ea0dcc6a683c7b02648721c9c71130461bdc6ba8d51078e0144923886122560e4ca338dc287270dd41b9850b0725128659a8b310ce62cba24ecd5f1bc238346fc84fd00824bda236cc5d18aa31843f987d288b319fc561443b855a0a9469443c78e2234aa1c9d81301750d865b183fb16dd0cb62449814853321a413289510a965c7c363428d974a2e9c3f48ba884cb01048f984e084c716c45ce40ab82b202aa124c6330ca9053e3f48b3882030a3477d97fd1da903f644283611dda3b6c0bf8efe81ef3b9c797818b1da902aea948085865a040407e8439087602ac132814f087a092404280f7049e235207bcefb0c9a3bd2042c14f01fa0cb40428101087210ec055824904c6099421e83cf06e2087446a80f7094220dc41c8fdd02ae42ac147867a81ef0f3c07e843d084a10ec21c8085029e0cb4080826501560924131821d06e203dc14c8393093a2fa21c9c3931e123b9c79a8f19030a0b7c3d38bea87272bec0c2864d1dc5098e6a7864d1aad092607e843d08760994124824f065a040421c80ab010a03dc0a78425079e055c13188c12c4a3bf4775818517a607847664299ac4a5f1c46089190a2a0a62196c3cf065a054a1b0c361238a3b421b0c197030a3b3a196c0fd087610f412788d504cb03f40a78265087210ec0588f40851b0a347f5819320b90a360cd81a11f9105de01e828c829f0f3c0a7824f02ae03f421e843b087205dc196814f049e0d841c9819b03420bac7e14361810a03f421e843b087205dc196814f049e0994212810101ee098c460962506c20e4e58486bd16050d8617596a2865b2d4457885b716890a5617597ca84c75034030913d018905de08b808501fa10e434582eb04ca427a0a7c117010a03f421c868b01fa10ec21e88d504ca053c1759090829f045c04280fd0876109421e83f9170e2bec48786bd175e2e4c5b587ff0e761e245ff898312fa25c4466980d1915021607e8439084a0f3c042876b0ea6477425984a102a6053c0bb8fdc84471dbc62d417781ee088a0a7c3cf0202021c0a7408582ee021413280fd087210ec21e832d0a5261da0bbc177010a0a54131836104ca03f421c843b079e05540ab8101095e02ac1c94361810a05dc14a826304ca03f421c843b010e02ac1b083939e3e0bac840436181fa10ec21c8265010a0a54131808701563d041328085052a098c27d806321c10a5607e8439084a0f3c1278687011614a42828295098a11c4167863918b50a561b0891118b5098e07e843b087a2352124cb8b0491088e1e38263052a0b3a0bbc08504ca03f421c843b087a0f3c111824f02ee055408080ab072505de07e84390446561c0a3849f0486093c10e808504ca10ec212843d079e0e3c38e817687270e4c196cb51169e23545ce8b4882ef0e4c19687e102ee235459f8af1173e2c3a1c9c8d505250cb646a8b51169e2d4c5878b490fd211b2111c32b010a099407e8439087610f41fc83cf02a6055c262810101161164239847508e202ac111890b0526235419685290726305457943938b6e) (ReplayFast.packedGroup 6 0x4e3c47588f1225221f48b394da91331e3c92c45f98bf2559a0f8c465240207c444c88d2973b11748e54b8b8b2a55625c3c58711812dc600e834d869a03125b7c7a72e9e49d25b4d0c716d23c940fc806320a613ec5b790d12292434c350852316e23e6c0f490870c9a0bac9dd94c500a2016c4a88ead219a1b0437b967e96e3431c5b48f25281a2dc25b7d0c716d23c945b78b71b1623ab25b7d0c716d23c9403184fb2ada433ca068f9b16de434c38885330c3e43543e48cad31052dbe86381f920a653a4434895110d6066c04c84c90d420dd4843864d05d64504c4d4b69a18e62bc7f29087008a2da45b790d124e255b438884fb21a6459418c88f505b2217cac895451d5a414c0f293df1f352dbe5b490c7210e1934c578fe5008a132497e81bb038e406465790530b224d7444688ef09ba13ec8a490d316db1a849c14b69a5fa62bc7f290c7210e1934867931511e2459c2aa856702fa2da486898a921aa50ac82998950e2605643e48b6bb0fe33ba5b4c17d315e3f9486390870c9a4c5447891670aaa49d49be90d520a65e0425d81ad09f6564c80c4b6382ea128a48bc6a1122d2d6e17291371292254c895886b22ae0004ab54b578bd20be43e786f096770b7c858497b85be0a8c4bd4b398f120f9258fd83310dd2c760de94749637197c5d1459d8b3a146a586c2dd207d2bee281863095e71c34975498d8e020ab4adf497db07e085227bc051288101c6038866509ed21b6028951510da455a4bdc6fd2b7d24ae3d89706922f1be4a334911a2a24d2a487c7b126f1230604d97b4907361249d4482595de2c1419d8af88ea70da422f91350d151cd6121968c8e671cf449589170ee91ca623e93648d2311f4b79468b8e8a104c1bf46878ea2595209fc119027d194640d843d097d18ce3a995f48b931d4c1e8838e8a9310f441584be893b10dca23446d8a0a14aa21dc5cb0ac910768f491f128750dd6350852712110cb619687330e461954a8680a90df22eb2196d8371bc10b3e896963485771f6493d42b98fa224b2108c7a7218102a615c821101520aec1758dc285770ae417280a885730ae41678d4d01520b8c10882d90e661c8c1d183970e6a564415d843b1b8a1944058984d03a23724a86856b1b0a37542aa8c52859f08446e142b9842202a416c82e905be42c46a895131b3655ccc2680b11a56377c6c481d1038a140c6f28c3f1b5d084605482d90e661cbc39183a1072e0dd41d2837306e21c4438987290fbe477415c8651042235ac6b784a1065a0b3c16a8d4906a20d4c1868519083a113c29487c330421522108c0a905d61c4c397872308da1f0c05482d90e2611b424e832d072e1c8c8ee83a10e5e1c443ef8375074a0dcc1b89811059e0d4c186844d1ae608446ee8dab1b2e173c0f08203163d11b615c80a905b20dd41b983710942113c1a982ce85731c8c389871101520b6439a83a52b2262bc057801d2a1a0ae46ed8ddd1a5237248b7937711e6372c4a8957b1b8e54bc2b497c91ba90ae605482d92a1a1c8c399865107460e5cac882b90e2647741d0872f0e221f7c3948371083a14a423682a904d634f465c8cb50fe632da236c0a905d20b64a8687230e6619441d183972b220ae438991dd07421cbc38887df0e520cac1b9837118ba310c61d8c5918c231541de846d2ce2119c36887f3119e30d4471835309263122250c4a105d60bb46e244a19a9a0ba46a9432d895e0cb224ec72f0e461c4c3e2432d8e5e1c8c1b98371089e11340e487c2864325ec92340a981520e5c19687290e461c4c8ee87330ca21282054c0a906420cb448887290b921274c1a95c70c6613ec0198db5063236f224ec0a9065a388c350849c8caf010418c4633874a01b4ab0952e8b930cb43948de10b9235ac35086331ab2567468e94491aa918ceb788d548b930cb46f085c90cae14b427d86328caf14b435086f728ce13ec4124633ac9638222e4cde106420cb437b861f0c4a14a49d485c910c2385c0cd86331c264f9c70446338d4218cca338dd88c670264b1e8e0c8b93574ca76986f014a05f4c0f8dd48a930e8c1d08397074a0dcc1bb817b0c0235146b381e30fa2183460f439392922414c3540a9864237841c987330e460e8c1cb82b301520bccc2680b10cae07442a487230e6a15ac6c28dc9303237522a4c7230e6a15ac2a4963f1a65152632696b3191d02a61d183211bc20e4c1cb82b30e661c8c1ba8373015202bc16a804d0cae1a7c2a488391b8a379c3268c2a8a9337841d1839705661ccc39186570dee152469493131b9115262a482a31a4631d4699454986e230ac611864d06fa363a054c321015202b400e8023018a0b0c28d832d1bc20c841c983a3072e0acc25b85490dee0e841d286a10b9234bc6e28d8b1bce2304b7d8ded09f613fc2ca98268b931ccc391865707460e5c159843b07420e5c1b983710d222f6c25f882f0e5254343438bef083630ea2a4c7330e46195c1b88d391bb637c46ca8e0906fa193461d40a9864237841cb872f07421cd41d280a92b8e1a2c0148633018e0b0c28d8549097a12fcba4862b038e208c2d3857f0c0515262e483a3064237841c9839705661524c0a8839165115262e483a3064237841c983970566243c21d85488b931cbc39185c90f95243e1968321072637c44878d2e8c670cb41908de10746)) (q (ReplayFast.packedGroup 6 0x2f4c0cf8023015e02b4aeb89a69a9b067c8374bd39a9a439c0cf84d11aa643046a790d505c62f4a6a7c0232ae12f4e860848720ce3a4c8228d59007613fc3268bd29a9b3534ac892f1033e354c86095d730365644978819f1aa6430487384d5208a35641be8d4f0caa1d744d14d59b1423f4a6a7c0e1054a19246a796f91435354e01191469aa32b0450d86931585353e1be8649149d3536ab990d49a93008c057843f0159351626890fa9a831d7c2b44d39a1e6197c4da4263a6660b948969246833f067c1318d2fb15614b2695c02f004600a401692a8833f098c75f84d104c6189c3108d2b21ce44c40cf821d004600b46978241048a042469c4d2fa20a00a40618515005a38a471691091f5e3d1c1e2817d031e05d48174d2b8c4e067c0df8d3897e31a844b9c64525e9067e0cf89731e8d2e7e0e280ac90970624425419f8a96098c26984d121ce43ec75f8057033e159c8c5856517e205f40e081ab173d2fc626882632262010426d88f510be008c0169269278d067e7158e2f0a2e1454313819f03925714695419f89a2098c87391310a96010426d88f510d643545f8819f19d30bb40534bf189a2098c873913131692e7e28b802f09a2010489884db11ea21acb9d80a692e7008c0df92490acd098e4b9862704c6008c0148f4721ce441405681bf24ee092c1268ff9205e023c27d959292e7439c13189731e8e06fc979856692e714b427d82630a2a008c7a39187015a06fc93b81c5220a05f47fc902f21aa212e0228b9e887b008c01495d884c7439c4b9843d04c607042b38d3884c710f4011802904c6092c047852909aa13440118029011a477c04784fb00c633a442589b90ce226d2131c973087a05f4011802917e2576429684fb008200bc0118029005a018c67480a710ca23bca7e92a9137e098c4dd4bf18f9225ce21e817d0a2a00a43139285295206c40e481c309f625cc2e98bf11a5e030ca39940d03be33a47fc902f23de4422697c04121aa134403190c119d2029c43088f71f5e43ec28a802f004600a4016805b0a422fd4697930f255217848844bf18f42435437b8517005e134486f8fed204a00f417680a7243e218428886a1225644a495590f307be0b5ca1982f9225e3e924b9c43d0386134c2b4871d0ba2072494284fb0362189c28b802f21ce5cec28a96b4887b1454011802d12e643546a0908b0c4e2fc46958147020e10f48d14d41932e34cc7fc81a1220934e6c3189aa9a67008c269802d028e568a695c51509a6159c2b4875721152fc628a95ea92e7265c0cfc515005a13440cf818d034a2fc44b9902f02ea077c69590ed21fa016c2908d2f03f24302697c04105c24d840514d2b805a14540c6902f02f25a9484586270f2617543ab8e2f24f12fc60d2818d0a2a00a4a65902520664a1431384fb0baa152c0fc8bf1218125ce28a802d1f623d9c6c18f750c4e25ca4f2c9e514b6103453e4d0f802a0034894912b1a1d2166154850310b104f608c83c9027a1dd2694c39d23f1348e39097ec983b0c3c60e4d21805e0b5268ec02d02ea10cc0bd4d138ba604142eb4d1182165d4c0834d0f83c257c2686c5551a1301449c04d07855a4ff2682c05b2d0532f62c386090b712fee5fd91e11fd5314e65e8c53033206740ca8eda9a071554a7393149a03161c0d0937899eb595c2df4cf3a9ae4c52674d0d505c24302670d879169932261918c8899bf1bf4172890b060200048bc4cddb17a486266bc8270f91305e1ec8c16902b1e343a688150f893316239823f0979330e0738c8299830f4c1ad9202997f120c37b833b066532f67e38c531da2068c77f4a438f261f2a520ca431002290265cc8172349314e65c8fe718a63c9a65ccfc71df12326aaf88c88a7f14fc2b24cb788e611c40634cb5822a117c4614caf8e761ffc3ba488188e20d3c262441b8776038c3a2841b110132ae402833b0925314608c8c5099534eb42f44ca787b25a3248dcb69216112762e8914488f305ac23c849c8e2f0f4c1aa84be8ae316542eb413b87921fcc08c813b10fe221c8d389770ae21c5c3ba41a7ac0a069c44a88d28ae731ac64143958ed20e5448d8572994362649064c8f9f82061c77641a9834e061c0d4429b85362fbe0c38bee83e305740f84c89a5ca0322641c3bb2c2531f62db8fc098eb03a407289c698db57b47964c6bac2a22e2634c3cb087212fa633d1ff2d95316637682970de1314e0cb819d1da5312e17a9590988300fc17380a2987f18e433584d5006130f63239090986f4ccc18085272831307e24381992bb92f9607391b697b72f945ed4c1d8d56493cbe8911b2c4d305e1458690982b0104ab54c138b321e3c2ec46298c5258020c3c187034240a40c981872006304c172928509f6255480e4c138326061c8019015181f07e480e48fd8fa2148c32f88fd2c5d302e27f806289e71dc43b784f298131efc38a40dba60e036a600d56b225a455a5ffc2dd2b312fee0c381a120512fbe7f9818f1f7d2fae1ce839904312fa607485b319ad2f965f28c850fd2320a5f2c7f50fde329a5edccab190e20046544bd9af5204225ebc46f08e2493a5e9c37d054654ca5e8c517005e11bc23882d6976f0de4003442f885e0b525d5c7570ac92e9627e93be974723c48b388f312a2068c3d885bf0a221afa1c6c75907192e7e067858b0aaa) (q (ReplayFast.packedGroup 6 0xd2c69040858a2e0d2c01786f50852067c8c68a4d0a2a00b4042817902ea09ec5698ad10fd22b54157c5f7236909ee8c6842c810b067c8c689f30dea1354011802d1a7e02142128107021e466429798ab01160c22042c19f06961bd4b5386ff0a2e145422a838724f21e7c4dc84750dea05641c3819f0dfe008c01690b7095e14bc13d8109010a050cc55427b8a5e008c2698029005a1344a948565315649c4a06808d04f615ec09782ae8697463437a83f9033e145426a8023005a10e421f8427088205e452689f31a7e0384083810f07aa093c8cc834b216e0d54184434b833e29345298ad315a2299c56087e9077a4b8c56a88b908ea23342628b39069647345024d3f9a92145407b908b18d934be07b899696c741f4c2f46f59aa21bd41ac8517005e0d4c168471f89aa13446a246f59aa21c5437a86e522b60f5c6d48daf004600a41ea808d079613542688d3f0cd634bc2618515004600b48fb85290c4e091c0838b630e3d36a6261819f004602b492491f70f9236a237ac4d509a234fc3358d510e2a36bc28b86f5104236d618989b49b5f135426891df151a0d6c38a4d51833e1c144dc4a2394462a3c3478ac486130c246a840f797f603da6d5c517005e61a26d4cda91b562af43f48ab69b571fcc3ff8ada9b532b5c56c87ed1569369e3ab856a949f135426886e3222d289e0ae901684db289c135826d149d366e6cd8adb0ff62ada6cdc8070fde2af26cbc801137535ae6b58ad7101a2ada6cac4472f4910ee3ab843a9b172b643f78ad69b13067c6b588010fde31e456c4d859b0a42bc24790509b0b122424590469b0712fc6bbc42b08820b526b7c7ff14e535ae4008807156935664ed88011395353e28b802f22b612fc6a6c46f05ad351637086669a7f0e6c8c84a1189aa134453b91df142134f651187ef144917ce2f9857a95972b2c3428abe8dff145ca8b86fe9a7319c433b8a1e99471db43c69278952f29ec3398a748d170edc3454a8d99464754adb4459951a11645434a8d8cea2a32520ca810cea2a5a51cca41147132c668e8a2286270c4c4cd465589aa1952546c67315191bfe26884d50cce37d4705865f0dfe2b22566ccb1159934765088801144132c6565880114ed31ae5368a8d10022a3a33ec67d15a62b444008a78869700a41a580c4949b293455a8ab70ffa2aca4f9c9f713e61ff44fa4bd38a2a00b411e97cc949b2934569880915ad293640187ff15a1260e52687fb14b11a0634087f910162b62494c9290ff2201456d492995aa1fbc569468194fe1fc453d467d8cfa29f43fe8a7a8cfb202c4028ad68983202c55a442d833e26ec3fe89be86cb063c80b434d83d24f8a0cfc4d121f6353c0cf95d121cd067e0cf90c11a9e0b944cf42978af626b20cfcbd31e8e0a5c28a802d069a067c2a58dd7052e0d340cf854b30c61454011802d2f8e06d4216810e833f0d9414b84c1069a19f46a682d921ce550c433916710ca23bc0cf802329fa13ec34089292d6238f471f8128925338d471c81288d03439c16c954310ca23bca7e84fb06ca0d342608297033e008cc088e2f02510d9687384d122620a5c260834d0cfa1a047638d3d1a7e0d940ef8d4d05b2439caa18867113e21944778023005a54642a589291d86066c9c7860b1cf2260c11a492989aa134c3dc965c8d030a5c6a28d4d05b2439caa1886510b60104011802d09fe51ac65895190262152c5ec8ff8869b1a046a284c121ce067c0118929069a43049df9012930704c45ec49299b52369c27d84ff02523a22340cd4d05b2439caa1886511de00a426881810d02152ca7e84fb125244c44cb80ff2ced24a616c90e72a86219447786810a9653f427d8d4d0302347449489968d0335340c084c105b2439caa18867113e0a5c3408c6b1a3a0fe428a80290186265c4d581df0896111421f84330ba626fc4d189a7134a181c3a183b7301e08d44c188bd23c534765e9819f03aa265a635cbd3033e16a40ea986313d11a066a6818105b2439c14b83f901c21a0413289e90896111421f8433153e292c5378a5f0e820edc1c0845b18d51a06011802d052e2f6434082970a2a135426991051c5e38ac3dc97fa8d03439c16c95431a9a06042608867113e0a5c34085b1132e112c4df4681830204c4014823503be030a33ec20906c9130626890fb1f5e353416c90e72a8621848958041052e4f94a1c81df205e0d9628a8d1c869b439c1a68349b0ba14ba189c68113750a5e1898d4f1ad6356437b8d45033e0d24297829709f6018c69c4349b156356437b852e8627356437b8d6b0cfa0c4c28b86ef09aa13448ef819f0cd60e6c1d384c106c90c4e37b84d5004600a42688349062614bc3358d6f23060234c554d7580b64eea33ecd6b1ab21bdc28b865b0dde0d2433e4d73806a482233ecd5909aa19e433e86711442195450d429789aa008c01484d123be19ac04683a7052e55341b24d6f8dee145c3778acb06921a4c50e46558e9e19526b5c19f0986430486a981b1a99359eab78def25cd35666b390c11372351416c84d509a21c441ab8667136a356432f90f29ab31c445e98d5900c65bc47a94d59804600a426884fb1ab1359e0cf832b098643544d3848720dd356604891308d2b1a54afc428f851e19ba6a9c9b50d9627021a6c0290699353e5e98f46886f10dc16a4bd39aa6) (ReplayFast.packedGroup 6 0x31fc523810f14de187407487c923b210d453a86ff145110c640a92dc843f02140cf84d509a646b48da821f086235ac53d8d6f14f910c6217817d0a2a008c01689f30eae043c2ea87c9086a02cc07b96590201087e26984d5235a1e64217817d004600b4157911b043e10c463f87c1086a043c05980f6843f02140cf867d0e3e2b34294815908b106a652d817d0a2a134c0ae83e5202e407c46984510bb222540d4821f1262272a69fc4d509a6446c1c391ac855f14540168179055e05d268ecd8b10021fd456d4ad79a8217621a5c17d06952456042819f06e21d646518a7f0fe629cc016842f02fa14544f9817901ee189c636438b93e610bc042819f071625e43e4438b86e21d64651802d02fa145c0178023071629fc3f98a730b96042448a933a87170dc43ac8ca3005a05f401188150b9604241e7838a94c71db43c680a924f12916217817d004600b40878a278eae289626985648c3b067c042842f142e187453f87f314e6172c53780e91fd1285e0548a790e120cb230ec78d0eda05f428a84d509a600b43dc92790eae29bc2ea80e9223e3f8c0ba84052236296a215c19f09a61fd4405842b0c3a285a511c42f02fa14540168a2102f259648da4a178f9210bc0be8023142e1f24217817d0a2a00b4a5a4a2182fa008c50bd5b901ed1876217817d033e14542ea8a1714423f8c245841107fe3f2452c8a450c3a46d2510c17d0a2a00b44c1911f02ea446c5108a23148a03a452f4a2387fe289a510c9fd01d2280250bc51502fa175426a84d3005a1f0421489830eda447c8d687b902ea02a46ce8a0502ba299a4c1caa101d22962214c4d509a63644214455b833e10bc0428a7b0ab6172c54e84d509a60dc44f98a6907fe260c50b89db01ca36443dc8fe2942f1d641c7c3cf071d260e0be8023005a260c08449f38eb21e4c21887c493070f3c3ac838b871625e628b802f122b111c16a464382fa008c016810f0c85243654e87c9085e05f4011802d0f8647643ac8ac314aa043c0748643086a28d437fc2711fb1190e0be8515004600b40bc80ad01ed156e0be8515004600b440a8ab50eda1e3442980a924f21d5c3ac85d5021e2a7452a85b3098303a47f5442f885e265c260855b2aae073c2e4455b898228cc2178997033e26ec40089bf033e173c2248759238e2052260ca33085e265c042819f09aa134c37f863d0ab6130433e8d6b0b9a1d844868ad714aa362c35e87a9235a28d44f98915210a09bc3218cb0922b13440e481cf037a0744bf286431a3a09bc846903b20163c249f28f888c87145c0178642921b130469f464386ae2d8c16b44c18ab628cc2178997033e173c321885309822aca429c80f101a2b42321c19f1466156c4cb842f0b9e20543b685d10dfe135426980a90f72214c4068a55121a09bc1388643146a0d5c17b81c71b09243640a908509160fec81d8a692906446a429cab510a61a3450c485389aa13448ef86731561205640a8abd0fea2ad240ac80d0ff62b62321ca19101a28822adca33085e265c0cf855b0b9e1d343218853102a1dec50c87fb1449214e3b5842f09aa134c3dc839723b5190e2ad874d132e10bc2e786ff0c7a28cc0cf86430e5e37243e2844b04d9190e3a6876b09aa134c3dc9279102a1e4c4c1826f210a0fec53187fb14d5156e37f863d0ab6190c2b68a228c8710bc0cf85150e0a590c56985290ba5156e37f8a33085e265c0cf85150ab6190c42996430ba5214e29489a90d1e1bfa321c741100e20142d4892914a62acc2f9826f0b9a2a9c3458a9b0a6a25e445f455b8dfe1d04519819f100e10bc2d489970f4615b45078a191a7a0da42e685f3142a285c3b485350ab6243448a885510a6190c34546ff946610bc4cb819f1a8a13542e786ff22be2ab44068ac28dff1354269876b0caa2ab440787fb15821bfc5634d45936619544dd8d3f833e28cc690c801137d2d8e23f86e5316528ce04289a6885f265c2178517010a28cc5b18a7c946702140cf815914ea1e9c61e442f932e067c6908be3085e11142198a331a67365c0cf4a33833e34cc402865514662b04529826f0ada287a699c7a7212117ce26984d10be528ce32a819f0f4e42445198c3d1436008c01491830552023475a4a338a2e0d5c1ed89f7856a5694a2f442f833e201428b802f13ee10bc1ed8a331a5f56941684a338caa28cc35e8ac0885f19540cf87a7212234bc21786bd04da286a697d0910caa28348dc826c93ef067c40087a1010a145c017867d13ee362a690c517137e265c5b1c7c9149b112c017843693ef0b4428b802f1a361e6416a49f38052030c06286e518f127b63a88564885f145c017842f2aad1e7e22582d48dff02a43dc88148deb067c28a802309a600b44fb85d9100227d434391b90ea211c6083856888571d5c2b444299b1e1ee2212c517005e35da1aac51708e2401a1a5c023015909ee21382d6810b067c28a8023005a1bd46a4918d010a36ac13d8439084e11040bc908b0696093c0838d2e86971454845852d069603dc69998aa869727dc4fa87ff13d909ee37a8085095e35241a540858dea145c0179869010a1bd428b802f04f60d4cbe8427b810a463437a8d49033e09ec1a5cb63133d09ee6a48515005a10e4213844102f2008c01689bb137e265c3f48c6d1382041c1ea9202810b1bd4042842b0a2e)))) (q (q (ReplayFast.packedGroup 6 0x13542698929147e28142f9845d154e1da408d821f15825a243a78a1f2caa46b41df8281065e2764533822506d6100465a91ae843f067c402856d143e46e41df828114a609bc3a941f381d234cc042802f0046134c014802d0a5207cc37a89e70caa19a426b89ed13d107ce69985291352044c04289ab09ae069e32a89b28227134c2e689ec8207280c26b8a0081d3067c4008483004600b40be841701d203841a5867d1ad634741578103020e276c9e381091a7e08ac534845b034e281c24085f72936044a0d3c4d302ba069c2d48564820705f40cf834b1ad6347415784830cfa038420b880109a2087c5038221071e117c081968b14aa0bd45548369076e584c5348769023622e445d8799236a230c44b88e31a3617740f9849105f628e21c7c22101c2105c0be8023005a043c54e8d3f0b6e29a422d815d034d0d2e0be8023005a0d2c34391b9021d0d2e0be8023005a61c2089cacd02261d9c0be819f1ad6347415784830cfa038420b880109aa134c2d48563235a29a41b5845b05ea040c4ed83c10456069c0ae8a071b124e143728aa914720464143887911a2118a17ac0e1082e05f4011802d14aa041c1db96131172233459c8a07043f120412298a482271d9c0cf8d1d1ad6120c33e880109a615948c5875f293a346c52a8aa914720da41db961308ba0a1c45c88c30236281c240963a81d305f40cf88010906021428a84d101d20e3c33e8d6b0226176454e85b71fe213f410f4113833e20042b3811306962952089c17d033e35ac68e82af090619f420b880109aa134c2688369076e584c45c841b1ab25a2c55485690ed21c743ad8d1b158628e422e82f51962477c1ec8acd02260a1c461441b833e20046b58d1d09a608ac2b4949d1552046420d44299582135c54d438f871e03a48dc817d0856159c04284d1085e10a427e85031dae4bc4737438f81d246e40be842b0ace067c402808509a20e3c7f884fd085210be21e98aa8853105c0cf8807150a29245408a9123060edcb0985f3139a22fc541822b10a231421c7c17d010a134454a85b7031e2a6c5508529055e2a0427e8fbc81d303a48dc819f1002120c042867d1ad60d2c2148a9d01ca35641c7875d1586135c10f442989a61d7c2b5434b82fa14542698ad681d3105c0be819f1002120c042851509aa134c26880e90bae1764215867d1a3a29541578369076e038c6ac968b155215a43b4871d0eb6346c5618a3908ba0bd465891df07b22b341438113118622e4324868a8227044c08d8153048a281a17ac45d0ed20edc1b4826f05020cbc34588b91176230c471811302361244503821d0902628a074c19f01d2159c8c181a881d3200452a80e90ace2a720d4cc751496038c4e74085833e10bc0be81a905ea0d2c21484590856021456d87a71fd6159c4c140858352067c22c8a33085e05f4214842b069602143f78a570822156c4ee80e31fc611441f68a208ab706a40cf82f508b228cc32a8ac50696295c214842f0d0e2a7c2b680e91a7a09bc7ec44c19b3629fc53e87ed14e5116622c81a90e9a10a43b5842f02fa145426a802309a600b4bde80ad072e49e43dc879302f213040c38f2103123b9a260cfe31f76063476a445983521d34214834b085e05f404285170f921f0c1c18793089a0bcc07b4429869606a4217817d004600b421442f5869606a4217817d004600b417a8429821e1a1c08342f5810a10a417a8a4714fa06a4217817d033e1354269842b17c611448d6875114de16dc2604429835210bc0be85150e9a1e3465187c3072e5ef217ac1a9085e05f428a8023005a0d2c21486870bb2043c17a842f02fa008c1a5802d035210a4343810f0a2a176452b8a9f082203a47f18feb0b662adc1578a20885310a4217817d03520d2c011802d020e0bd4215c51509a617643a8856885eb067c3d3842f082e0d2c0be80852196288c22b810120ba0bd424791aa885310bc0be834b004600b4083808513ba295c11580e308223f8c7e48451236a59649028a2087170e2c569880f156d0e2e402880715650d2e8dc81a9937606a41a58429071610ac1b88759194510a60d48d21033d087e2948c6a83530d2c016842f02fa145410f8179010a067c26a8a7b085219f453e89e50e3e1e8c3d387ff159a29cc0d489ff090217dc3f0871d0c9e2a5a214c08514f60d2c0cf8a1719461d5453a868d0ce628421c5c34b085e05f4011802d0716043c3ab8df919450d2e016842f02fa145410f8179010a067c2148a7b14fe1fa453e834b08b2156c52280f68ab702142148459148e29ec0cf8a7f0fd229f4218842f02fa008c01685cb021e187222cc19f010a10a41a58a7b14fe1fa453e838b12290d2e1a5842e8853067c0428681085e087c68e84290fea29ac56a83ff0152116486384d509a61ee4a95876f158e19cc567445988b229142154459805a10bc0be8515043e05e41a5838b01ed10a60cf8d1d010a10c4340842f043e29a456883ff015210a422c897909a62eac3214459885e05f426a802309a600b42ad85cb0f7229540878a9d01d23642214c42f02fa008c01687c90ab6172c52a810f153a03a47f1421f885e05f4042819f004600b410f843108b234743c989f318fe043c2158a9d14aa03a4208890d08523f8a22cc19f010a087c218842f02fa008c0168a7b14fe1fa453e879313e6) (ReplayFast.packedGroup 6 0xf4c38687e709aa13448ef8463079213940ff92bf09460fd45528aab13a22aa451d878506a2261c24843f589a613442bd41ff88c60324386813f07a6129c25984e509aa02a401784d30e4a1c7432783f503fd128e28a81fb0c0107fe064813f106a12cc41183d309aa13448ef84630a2a00bc0118029005a14d42fe860103fe33148f580ad0bae042425189f113ea19cc3344535819204fc1e4883509aa13448ef84d30af62a9455486731545139628b802f005262cc16080c3299651cc27243c9819204fc41a84710966129c41183d30e1a118c28b8515005e00a42b785fd079262cc16080c3299613960fe84e526e111c626a87390e761d043278ac287931454064813f104615bc2fe84b3106a0f4c10e84d509a2477c23184d30792434429a8471294a1c748c58ea10ad114d628a85d30f624402238c463004649dc28b802f2e690f261e489df0bbe274a1e4c3c901921f9c1a8896d12ea47f449c847115622af451e8785092111c606487e70bbe178430b8a090b6a33144fc43c995b2177c55a435187921dd209fc21d01921c3426a80a908c6145c01784d30052096412b8535107e1db4240813f0bba51cc3eb98b30e6e1ce41a88c4f2e660b421a8c0c90fce0d442ad89bb0eea25d449c8615136104fe064870d0a6a20fc12b8471135a4e2409f8c628ab70f241e08a7a86a3272c4ed89c9138a10045ce413f81921c3412b93890eda0874054828b06a24854c3d83b5027e272c4ed89c72e0227221f1c7450e76295209fc21d07c614b4268813f0a9301cc283453588c60f6c29a851713ed14d61ed825704b2145c0178535189e5ccc697453587b61c743bf44e5805246c410d84c185160312248c6d1295911de0178023005200b44d392a90462264a1f1c0c90fce21fc44388cd12ee586453d8a690f12116c20083e288e3134c268929a88cb022cc55446389a2135423191df136a11944dc846f8cf219c40d389ba88cb145c017941488c7266c4df80c908c626ec34987131371118e064899b004600a42688713137214bc283808d0ca61d3c34489b288bf1464908441b910a4e4a1b4c2ed06d104a620d812888b3087480044518302343a21ec1c90c5110be269859c885b11d432843d187a21522215c61b171510a61dd91e284471dac111441bac6214b220cc41508310a1e01e8286882f010426e440d87aa1cd21f2c5430bf10dbe23a973081931e84064435186a22d8a069c36f01a50e3e01b964082231484088438b807a4e321b5c04711510da601e9792869700f4bb342f589922122157c0372cc90a1e17697968507148c2c74221ad3a4ada0d4c039250d0466265944c82270b7cb6c4103833a5b02072c2db2a7103260cf8103019200bc0118029005a26ec3ff92a88193032429480e5033e1ff44dc40e5820610b456840c98a5e03a407281130a2a134c014802d09a204641e9835b1982220469484c508e611bc50480c902f61814afe4119935204640424103810a06a4081822104fb1954136c52903e10886217852e843f09b450d8a0f04e228320f9cad5159e19c456341f1936626a426b89aa8353067c0178023005200b40f9924301d105760f7900281cb03a40f8851507ae0884081824d0bb2087c0978d8701c904be08989c081cb127c1fc824d005a040c127824707ae1dac01485f3025e0ecc13e815d134a46e4072415d8a2e00bc213847708f503960168023021214540ba81a913fa271c4f18a4b02ba039463e41a986d600b40118109015a14540ba828703520abc2db89cf14022a4c1dd81151906119414142af991e05744cc428786d627a44f089c313d611941dd811519860a0e3b49134843f09340168023049e04240568515048e05d430384a3043d0886298924303e107ce4dc8803255103a607489a683e303a44d3819f13761ffc089802f004600a401692a9033e1ffc10f817d0ffa087428a802d048e093c0ba89b9133227044c981f103e626920f8c11508ea067c3fe89b906d61e24206846507ca07c446885dd0ec65c64a4d86e5136a0a1c4d0421f9a5609344cb41f3a236145c0178799084e346c1684113822626fc0cf87e91375046e2fa82148233008c01484d101225e42089d18d0f9e03a4042819f14fa13043f5810314f229bc32a852914ea135c53640e9810a067c24180e90f9e1fbc2608d1d125214a40818655151e2a7c26b8ac481d303a44df41038046134c01686870ea22c8c08983d108e103a60cf88071a66046c0748d9b0716346c38e877b044103a608d80e91a6602140f98655043e14a452782f50be611fc3728d1b18f21f8c38e87830f321774b2a877b055e040c22f8283142a2a644e78a930232297a141c4d714362afc4ea8aa314ca04661df8283023213941b58394855f284c5408a87139a2a0c52e8a89077e0a0c3a181190ed214d41b5845b0c5d087e32a819f100a1354268892915824464564856d1a71046e0748d33033e021408d82af03e615b410f89290a52195417a421f833e20140428c79085e19541a58a8b14262a1c370821e869710a4370834b09ae286c3418abe8697290454c42f595222b1c26b8aa0855f067c403856d033e0e2c1108d9a823734cc0cf88070236366c1c5856d0443088432a8aac8443286438f8677156107ce269875102261bd42b2411b83e6046a10fc6771511046e699819f100a)) (q (ReplayFast.packedGroup 6 0x314c4e189e913de27d44f180e71f9219340ff431384da032408b847704b20cdc0458515194626c44cb89c1062603a49228dba8627135426987b706261cda136c9b1033e032408b825908ee022c011802d075220341dc810906121fec064826d066e022c1aa8ca3070627e4550898307310e0e28b84d509a60dc43198ca30e6e0e0c07e89f88773067c045875705150ea606489a6873316cc7e6436f819229cc0458431156a328c40580a915650d6e0548a7886ab0324045885314c610c2136c76b0eda10c208bc11704da0cde054853084db00bc016802300524aa4136828b033e022c28a84d509a61edc6519245138203a470f428b8192269c045880f0ff626e413dca63138109b606489a701161ef43a6819f027720344dd41178192022c28a802f004600a4016811702b65a949d389a7132e4aa4117813b13460edc20881f30e721d5c5f489aa83e700bc016802300524aa4045851509aa134c65187371382491407490d0827700bc016802300524aa4045851509aa134ca0487591356328c39b85b3138249140748e30822f045c064808b005e008c014802d04aa4f144d289a7132e4aa41ff8a27319226aa097ca710bbe29fa08bcee1132d03260978117011600bc0118029005a26ac064821d03e609b4a0491d1079610b44c980e113822f441e884bf137620c495480e9027609ec4d6426d83e6022c08b89ab0eae04bc011802f005200b451285cb255209b414583991a9d09b6017802d004600a4045811713561d5c0648a250b964aa42d489a3043a1f9c40d89c101d21844136428b83e6022c08b89ab0eae04bc0cf84bf072e0f5c65189bb0fe627020f9c42501150326045811713561d5c1458997025e008c0568517005e35dc26a84d309860c4c0f98737072e03220f9c39f075612f2097c023051602b408b808b0a2e145426a802f09a600a4016832b03e620bc40d8831097612c419689ab255227044cb89b90eae03a418987370ede545c922812e8627145401687930f6a05e477041f38656022c19683130eae328c4e081f3066e26c21a7c08b09a610ea19bc08b09a610ec189428f944e022a07fc0ff051d0c4e08b89aa851f1d5c0d3428b8116045c26989ab0eae17442b2426d8116067c39f882b1375069e26985d10ad504fe26a84d10772199a08bc11701161354017802309a600a4016813f033e069c3b6878d08ea0dbc14592a9051e26e413688090e6e0c263a689ba851f022c3c6876d053a135426980a90dc21cdc4da874d06250a2e04581a7027e0dbc08b829d0a960a2c4dc827d0dc236d2145c08b034e11d409f878d0eda045c14e84d509a61bdc13687370eaa1d34184426d81160e5c196832b066e12fc220899e834f04fc0cf808b138209b44dc87f1034d09b604584d522be152c09f81f3136209b4042427d84fa02120f9c19f01161fcc0d3d60d137504fe045882f034d04be6a98e3a81d303a414741178116266c08b836f138204bc4dc813f034f20c4298413f8116067c3f891d7137504be045835b105e1c5208bc99b0116145c26a802f09a2045c8ef882f1aee2a3208bc99b07720d5408b83d30116145c017881b1b05045e28b84d509a20d6c1a7846481930e8425e40abadfa42ca045c0ab09aa13444df80c90e1a199c4da808b133619dc0d3831281d317742ef8351135902ae05580e903e604bc08b883c825f02ac07485310116207c1e440ab83e602ac21c813f137d02ae0f983cb08c602acb1191cf025d02ae0f983cb08c612f41d480ab0515093e127913a8793266c4dc869313750efe020940683e726e41df81f313750efe045869313350a2e045802300520234c55852e83e707cc1fc83bf0116118c1458821025e20dc29843bf877e1d3c3b584d509a60cb4b4c8736877f12444df428f8bc626620f9c9bf0caa14c404584d509a2032440f883705160a3c1dc866703e60efc50d8d3914390efe1df923314ed0efe06487e7077e118465588e123fa528436586b9157d0ee628b8023005200b42688c59187e1bb2147c0c90fce287c5298ad514f20ee43a284610926239445e837f04de1954560428b933626e419d89a6827f26e435d899e811704fc29784d10a0e1344269813f0a6226fc064861f0af60a3c145852f07924bac3f3846300e6022c15a83db079a0f8c238934d094e26ec33c8aa514a22a641fa89d6894f2b4455389d914a60fd454d4471851e0a2c231813f056a0f6c1e4846f88de11c4568449193661ae44dc447188de2b243398ac088df2b2c338867915850f2626a84d10cd50a3e09f851707921bc414789b908de26d2147c4d509a20a3a1e4c9bf019204fc1e4881f0a610f264dc851709aa13444dd83c908cb477c37743c98d7226ccb368679136904fe4df84d509a2477c064813f0a5220cc4dd89b50cfe26a213dc51509a613442bd82178afe04ac300413f842e0f2423b813f08c609ec1e98517005e34ba1fac0e7027909ee1e995a507a6145c01783f504f612f21fac517005e35321e4c13f01921c3414e802309a241b4831905b2ca65bc4aae8efc842f119429641ff877a085c39f413f8a5a134409f808b0a0d04fe231813f01920f2438684a70052030cc5981ff18c50f26231813f07a6032425981ff0046331405680c90966145c017950686a3134c268812b0b0507fe064813f106a11c425984a71046) (q (ReplayFast.packedGroup 6 0x49f2232c05b225623dc05d846528710f2e1e5825881ff03a407f455b887248121e1c03b10b10aee1e182ba8a6b191c74c451b8aaa39c21c6c05b0719145e0d692888a2b0ba45a5450f826e3b62272c59b07fd135635583c889a73acca1890b289a311dc860848b216112f63f78bbc89770ba43d8819d19f912c617783ed2b1d0f2e1e5838882f7049c0bd44a7aa263e1a251c48f0f6512660f28ea2892f1ec492b44958f562e9a249c13727e912464c4830128b911e601d80471d3511de24392de88eb4fbc0814471813a518a237c1892005119e1f782d288cb077c17c932888c70f442d34449a5020ffa011c023182510ee0118ca08873008c44c44378046170a218c02326c510b60118728884b008cba24411804662e208ec023023904b6011812c881f008c37443ff8046496a1fac02327ad0f8e011922087a3008c3c743c98046525a1e3c023295d0f0e011941a877b008c8aa43b980461b721dbc0230a350eae011911c8063008c01843a9831e400a1ccc1dd16090e4e9d988ea871b54249cc43838e1e5baa00cc0190a1e5fc413b41118d5604421c0c5550b750d3e32382a5069d0dbe01195910b2a4b3c935435ba47a009cbd7943286ab0bcca194351834a4ba21a7c6c7000e104c1a3434d8356589219bc1ef0a4a063c9f14313a17662bc7a04309961a550a153c58b12d10a3e0e6947d0b360a3a14bc03b09c10a3e01180d7009a05d4a10821926124d8a145c7ef0fea2efa079c6a10dfa30da077c0f3000a03ba13ec05b0a424d7c00293e484f72fac9db821884db008c23f9744843f008c96998990fc107ce1e08cb512c507c65d6868d1771069e1528e9a833f0e4cb16413f8046186428d9297248a50a209dc2a710f104be1f682d6822f0aa4156907e820b32546498677185103fe171908481d30ba459d40c983360d32045c39d254902161cf83ab097d00be180802d80824f2a014d43b23265b32011c023005200b4064827d0192022c014802f010903261a78022811700b42948022805f07c41d48029033e0f1c016808b0eaa09ea016cd51005300a432d8023011620a441684d522be11ba014c02301162064416813f1369008e06489a7005e008c014802d255203a4045828b101a0c22074c0e90116045c2e889ab09aa134c0cf87bb0f6a03fc4d183b7020a0fec4d2837308f246b439b899913821dc43b589ad0e6626ea082c08b01d21ed43dd87bf0209045e074808b0a2a265c2ea875704da067c3df87b501fe268c2088105866e07ca07fc08b01d21ed43dd87bf0192135426983710e6e0e7c1c680ff08ee04142e882591b7104165fe81c31b7103fe28a8ce323a503a6045802301fe02bc056844b0a2a00bc2698029005a1344954853119ae07fc4dd87e7102e04144d180e90e7e1e4c23c896d093a266430091a71356587414b410581fe14c40458023015a02bc0ff8817138203244d3844b19ae26ec3f3802f005a00a4954875919c604143e5899313561e0c1a8961a81ff022c07f81170e9a09b40cf88270a61045e017802d004600a495480c9134e0cac04589bb101a067c08b89a306e21d6465187131085045e06489a713760f0c406808b0e7e25dc473849911d226644d28479132e08bc208849681ff14c409d819f025e045c0458827102e0ea40d3821f0192022c28a84d301d211e412b860101fe444c4dd89c1133226ac1c189ac81d300bc0118029005a4aa44dd89c1134a03a44d18bf70e7d087e045844922fd069e0d3808b025e045c0648517005e087c671825708f20b5210fc1a701161354147915f043d0a3e08b812f02760ea40d3828f06aa067c0458817104e0324269838103b60dbc251871d06b6313c12b9113073253241898f16873328d451b8a2b13f628b41c1c3c30e650e060178517086d0dbe08b812f02760d540cf808b102e076c2518a4306b7045c0ed812f043a05f428a8023005200b42688bd302f602340fb8e9b1ba23e2c786908f212e3734850909f09fe0f121aac1a7025e045c0458517005e07040d59300834f022c08b844b05ed041608281a686a311844b691fd01d21f52189c2e31e0904ee0648313134e04ec4d8431381161d3413641ff88961f22097c1ff025e09b614589b0825f067c097808b0a62209c4dd412f83fe045c0458313033e09b41a8835b025e0bdc51743518a2e2932097c11703ba07640ad81ff0626067c13683370116328c097851514861f2cb5f878306a2233c4d2845b07cd0d461e1898b12de322c1aa8a6b08c21f542ee85df06a229821aac8e31316116c24a83fb06aa03a4aff435594b20414550412f8116328c0cf80c90a2a29fc1aa81d902b6290c3e596bf14b61e0c23383e7119e262caff85dd06a204ba1adc35b20f63bda1adcb0d05c63be21aac0c901161354269844b0f6e28a46d98b0d1a950c4e3b980c9011610c41b78ca3101220341ad426d8116045c064847701fe338c4d889a70fce022c28b802f078608a44d589a31916266439e896f08f222ec4d283fb070203843cf81dc83ff022c3a681ff137626c40cf80c9101a269a0ffc11703fe022c3ac89a283ff022c3de81dd0e9a26ec070808b0f7a1f9c3aa873901921cfc0ff83bd12de22ec17b838104da28c42078a7484db09c44cf41178192022c011802d022e11dc12c826d0fce0c4c39c87570f7a1d543a68759278e) (ReplayFast.packedGroup 6 0x1ccc59748cf85f2158a379c2ad119d13be3ec927d0de61464277936a919f00dc43648c186560ab415b8b3284a307dc1a681ab07e6094245fd5131d0522f6990823291773b642aa8f4091570b7485148a9aa4a307244ec64d11b922661749706912f1914363488f826e2b9a41ac31529551f0e7ed9417201d19a615482e90cd109b63b6826c8f3b3b648ce8eea8f371644740465185da19423acc1371fb5160e0fb932484f30fac13c4219a47239ec18582188a270bac17690888433049410c44e78996162c04c86a10a26223c08c895711f2197ca3684e70daa002c2b787cf0b0506c625781b0889b245c74d41af835e12bc17783ed112e11343ac87c30d5e20d21ccc79b0f390b46629839884cf099c1684897835e5b4244ac7cf24c11e36176878c910f161cc49479d8f3a0eda442c0cf008a162c0c28381262a4d4411391a0910719140ac8b1891031bf4b74830110ff254c45b92b890ef1ec4326943b10b223cc28896d690b3535ca1d44918dfa1242429c5a130a9214615286472dc1212691385110f19039632380e4908719dc3da4837a5e63cb241ad4c3274d20ce172826481470b9433b80a2905f464cba0453fa44620fa084d3c70a7e0422415c82d2b651b5e171837d054a191c36b46778cee21a2411c2e1259a0292410c64726ad0a663228298903f55a498a481b83421e9c98d834b10ce1444bd54791854a001a24dc6450cf90eee6d387572f4d03c62c580cf26d24ab42df80ed01e2126c1dd88d111061e4224fc4ab093e0eca340c18f23da001434048158c46205240cc4c9297e162c43583748a8b13d4ad08544902b12cc40141b183f6049e0d78254812f188c0fd8097036259f409382551036180a407c645077d1d3e38386450e9d200e0a3880288cb14842324409807e58a21b2c365081243221b2c1a517e506361b290c9031a407a1b2c1a506c92036a2b80a49017544c8584809a65e1b12401c1c104b120068258ea3026e3f823fec6f92afd0a6614c95428fef04dc7f447e9806a5f623eed651232919de4af86768faf0c8cb9b92908fab416ca76901c8f6b0b94a3047aba18e44e443095108173057405c46838a4a16440c18683251d1e8e3508028869f1c1c1a746dd832e1b723cfd4d9124a4e3a3ccc17f27911d462648751317502f643780bc892f125c91297408f131c1c3c4468b8a4a1a2a35ac86110ce23048b386b52c6d1a2e01a868a869f0b8c1a74797854a191cc434793a81e4b1a375c6eb10791dc69078771021d1e3e16183b68f1b0694ac08350871f0b7c1c747898c8e54ea3c2c1e92d891b9e37384f88f071a84a05477b8b0e066c30594f28ee7064cae64771a302041a3b4c0352ac91d9e09b8bfe8ec715545d1938e81d303a4495475f8c8e424a3aec6452e851d6e17282a5291d1b5eba088ab000d19de37e86a10602149c5ad8cdf0cee1b5a3a9d5a102591d4643b83748e9f010417297052ad51d16bb891c12aa11d0ec5b87dd0e831e5c1db46558caa0664a4842cf859e491a38fc7ab0e3d1bbe62091690ad5106637791c908250cce3fb8419066620343fd8d18866710643fb8cd30fe6333a198c3330e8232fc198474196fa0cbc5ac464385c2190a2f1c2e30bc517d6b1085f481ff0cac07f413f8b2a04fa39ec09d0e7917862f096b88e73608c39c43af87460eba17ac09905e910a63a584288abb1da42ae473f85c2307a39ec4c926911cee3f38be28e7356b46444573880e15ca1bac09b06e91cd628194428653181c19443af875a0eba399c645245d0cc61988b548e5310c410d471f834a4de2387ccdb198e1fd45c746ff8ba6344cafd46f5ae26416a377c6ef0dea20144058bbe8deb2dfc3fe8b808de300ec02280411c8110565bc8baf0fea2eca101d2c304064dbc4068bc08817102c20a8b64897b2df425e8bba8827104c378880b0ff22f02378cbb90fea2ef2377cbbb177220045be45458a8a00c2145d6850516610c5bf46e984a64ed412c414f966e053c59a44818902087a349cc0317ba3014608454784065a12209cb7d16fe1fc45c141f18a8e07c43498689175d0d865af83610802104c5ae447d890211f437844198fee33ec67c87f51991100e1fe8c71083232cc2018cba87fb120c1fe8c708dbb19241c046d1832e0e02365c13700a2507a0f9c22503e51aee240949882071eac081848b03be5fdc20f465583d2066432a468b80a20322343c97d01851a168b2975b11d6003400a912b225257c2341c89d1136222c89594f88d03002c9f1467f8096186a1c0d315124a0e0233ec55519e519ae0c38ccb1eb9104620882b485b70a9416d866986fa0daa333c84b2161195630690048ca7130c588415d83d20572328c03d2f19193e0fb834c8c870694ac6462f891e183c11b4629807a064c9c593e88c3b13f431846178c2e21a230dc0d70061185e45a870a8a8f2ccc59786851669037e2a380de82e700940b946118aaa13f4a6b938e8c0b3d0479685551db117e63ec861f0c0117d673581a51ce517ce0d290c68bc71ea495a45e18336066486c45d99f5206947cd45d1834a06840c790d131123f8a155c2ab091a0d1a2e6c58b2e71163e2c78fa88b873af4a068fac8b6f2c7ca1c45b58b320eda2ced78b030d163ea068eb88b0753dc0ef86028af747bc7f442858b22059414291ee8ad70694ad545638d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249c491895110f65ecc35f827101dd1ba690386e891835e1ca7081590b5223024a1c05b30b124ae868979b21e123063e488c092175ba43d898a683f706fc31081fb0b4206b4ac4988091cb1a84b3548c18c8a2daa078c18b01e101fe01c807e90a301cc46041f385be214208ac11503e5238e01f98408173149405c487789fa4c0a128d83104a11b5e17488768d3b1c1c36b43af89fa1a721cdc39b075d23262d1956282070674081486d89922322380c14703861c02273c6f909cd217635086f905da4b42415c1ab04a904ee0fd85a1027512c6a46851909611c96264852701361a8439247c5b18214b23e1c2eb2c591e8e84090b527423a9200cc00900311d4e72684eb1e7504eea6e813b0c011c96af1943a8e0349c4902882b0e291a660ef925502b919a6079847b00bd145638086a105c64c4a23dc47b0a2a19a47ca8e611f423e2c28197088cd3012436492f12b22463c09681d105b23e547d08f8b1f4e1924c33865f054a1c0434c89451286229447b8007248260b4472451588f6145433446f38fee01e2334c55b0002179e85983c31d45156e74d908f09ee41fa28ac04908f61b24ac8812d05b2145400090b32de242e228ad08f2de2425a23dc47b28623e2ca718e611f423e6c01c85030bcd11eea1898af29c60564c1c847b16d20bc4323851488f73a6c84785030f85017e02f8f4082af1414bd087532b39047608e81568807334420190d488d71894be9417b83d211aa02fc05f02f511ae0f08eee82f705ec76642818e26598a0bdce4b1e1a0f0c796413b88f605ea02fc05f1d9a3c747868001854a1c0416f813b0002242a09dc2a506021c0416f892a80bf156c766405d8c92011c32f851f0d421be434e805f30d64dcc4a386d5115a11ac140805d0275156e2ad86c90cb225ba330c6190ae1196602597a12b3a019c2828f8d2cee55b4c3291148bcf0ba418c412daf42567428295a12ada04b22adc0f31db23c34293855b1e6e5e84b3f8505272214b42b786f72e4e55b47a386071e86483c46e85e716d239ec775455b80b63c349b98f2c8873186496d84390ae1151637e87a28a6b418c27f905a8267392c79684ff1e6d03ce079813320d10ca604795a1075504ce09980f3065104ce09980f31e821b240df85452f724382099c0f302660ca67a081bf0cd104ce099959105b21b240df854501e650c41948ff121ba011418c432985b203cc19491591f510ca607996f1216904ce7a080f381e63bf4099832908c33a44281905a8653463cac5900325e2074427d956d2862412c7bf83011f9641aca859052826704cc77e832928fa62bc16c85351efa118472b453585b214d44c68e8f0e021a84b7d8e8a8a6b0b64746904708c300ec18c432986523dfc8258e91055a1bcc436803b1f910ca619588e282673bf48c79217286204ccac882d92de2418a099d04720b245647be40f381e65eec1949545249204cc230870100660b645f84461838e4bccaa282d9249206fc230898d1f4111867368e5f1d320c04152853486530cac099c55b10b903ce07981330652118479685031c95118627d86272346051c8f2809500ca4a7a194c13308c23b341948f2d1c960ab401d886c88c304cc78e43298386189cb3791a3028e120c12981df06523b34380830122b24b8443a88b5068a0a947854329acde189c39283291e3504cebdd8ecd0266070c04d85271c963cb420dc64512f904ce19586272cde106c39283291ab503ce3e289791d9a261c27d86271c963b6478e8051006e4ccc15683010e0221d443888b510b60d1403c852b078204cc78e933310ea257c3808301131a35746b085270d921c5407992f905c61f9c330949f08c219624c3cecd1c963b643798f1c92f359bc3e289891d9a59bc78e91591e6d1f164c38ecd12f21f14796497992f23cda4c3c9871d9926266a38f2c930f59bc364896f92de3cb2495c90b0682003449588b093070eacb3b497d89921a844be916e8ac3070c09fd2db0ac204fa4bec8f311d625444518dc70b0a5de229ac2b7003e056429a8c3517be0b04add94751d56062473f45458092019c28298570a8919a68708ff3008a3ae484f8503063219a416c90cf12ef0714058495980925644b3f83571f19238e825905b1f96538c748891b207e140c334455bacde4924aa2928529520d6437b84fb05b200cc5f890b286b352a431381c72a8a538c9c8983906b2096412a9783232e481c2ad983c8f8b4e4494284fb2cde1bc4264852701361a8432284dd11e623ac4a888a31b8e16143d0908b0392238a392d18f1e32355c20dc1c312ed0ca60e18627231e468c1948ecb1a86106a194c65f0c4e56a447c88ed231e19140ac832922ca3c12194d1a3028e070c8c7841b2fb648fc3b7871b0e4a1dac3b68d7119e21f14194485da5e60c16283928480bf1a74c35851f0df2197c35086d508d64dcc02d805f06091a76322895880ff0aa4323807f10ba1a724bcce4b09d63c3241bc83720b525de20d91a292eb568433f4633961a412a1b0c63306c125be7868f372aee3d124b1c1e127c51e1e48b908e8b271e1c2c948e78b36239a49cc2e90aaa068c43b4931a4ea4352495c8a50f2d22162aa8884925315547ed4915aa3a543a486c2e305be40e2473c1bb0bad23967c495371f31238e5b487a91e8d238612d94d087d30bbc1f492b291a7) (ReplayFast.packedGroup 6 0x459c79b8f41032e059ca1581111e8d059e2aa816700b60e4ca0e870d1ea2191430782da82cf059c3058f3a8727191427e86ab07264c5216dc1970aaa4c5436888f10b0e459ca158f5084bf02fc12f94310e22159c77e88bb23ea3d1c322870502b233b212fd4311db202fc7a088bb032e351c9c7942d11e23d0c8b392c528563d1a0b3cf391e76065c2c38645070102fe29580bf02ce3b649798fca82cf02fc05a821d02ce4bc4ac8958b03a23efc7f087b92bce05ee109825e82cf3b6405fc17b017e4bc497981d12096418c82984fd05b640fa05fc0450992026c35584e507fe0f242c28f371dd63d0c02d80cf03de351c32284dd11d644ac8948847017e4a2c0b3417b808a02d410e817b25e25644ac581d10f72084cafe825f202a42f485c942509fa171644688ef2a69097e10e86530c0e482caeb825e82f71aac27283ff0792161479b817b287221bc445935d1dd514ae38891492be649c427d94311dfa3b640228f430c8a13744759129284a13947754415890e1ec420f425f89a22c42097c12f1d661e2412f812f04f339c474d82951d71097e0978eb30f12132409785af013639c474d82eb0c9a097c7518c1510d221843ad82a50e0e254445a800d06821b0427282f90a2226d4740425f8c9a0bac031871103f213ecc4e852b1d223aec3039219032607a49dd9493132621a400680e704f104be3c4812f02b2097c20a8019a0fa16bc04d8fe92166423c8708733054a1c1cab5912303421a748bb896500322184006825b218e0be4288869f136a0b5c1f6901c882b097cbd0856f0a0a1c442998fe9211e438439982eb0342105482d97812f2a439c4dd90e2882b0bac0d086071f6e2d2c98b82ef1289097e28285af2cde5dd48a4907d2166423c82d90e7054a185cab5412f8f12267c28280712b3a04bcb37825f1fc23fcc3a787070f4e1d743868ff884bf19140ac825f05d6479c85d82a50e0e2cbc3ae929f056a1c3437083db082a441212fd07f213e1554419412f8f12267c12f8fcb1fc23f6ca4a875b054a1c1c430825b08a245ec39f94671f7e0be47f2869f025d097e3228789133e05642e289cb11623054172883327a24f5443497130ab2154470c8951116a0fac3ad874f054a597c1a7825f0e161a943d945c588da171481f906b05d64f3427290028cc707a4b6e45c58c8a064cace85050a5a59fc58185c50cc522c684f93d51fb51e264588eb3116239c44e888b10f123a6c75c864d12723ab4c2795131d22221474047899d3619344888ea30f123a44942984f09f60b6c75647899d363a8c16f8159056e1e2415287070e1a30ac75f88dd05e63ab24e8ce4b1163273c79689cf11623b624e7c24b242d22c60ac899f1162191478e8f0d1e8222ec2b38707262a33b4479870d12a220847a348b18a0a59bcbba80b51e3a3c3477e8f4705be0a9438588b10d5613941ff888b079257f4775858526b911be0ca846e939b1c2440d46b78b0e1324322849b23ce4c5435b8b8711d5272e7f0904b30c2064c4e4c64526f5271e26a90688d0718343414925924a50aa4e2d2950ebd180e40b85fc877316544d483b92aa5092e02492f10c06092ca6a49c38f4e32f24e0c6f72e8126fe39097a686a31ec41768ce9243e219c288916706a1208616f882093771c145b74317a33e0c5a4dcc711312926d601e80cf02ca4d1c42349b3895e5e12394c1470d56189c0e184e52346094c1e48bd70e5126b60e094c6934f00d48ca82ad1bde54524ccc4891701048e02585052f42180c0918be692f349bc801492181160aea2f6c5ed0a0a15da489c7a70e0a1afa404c0350f62202491347b98c321654978921703a24b1493883b9134e17f4691853d27fd1dc638885308edf4bc40e692168ebf166c1db47558be20eda124c7550491118e23183b68db71ec448941b7836e04fa329c32b162e189423b86528c0714149b645438336264a045c4c30116319c38687d90c3e612c30186010a86630c99845eda9aa5674bd0967f0bda198e36d8bcc85771c3430f82ba8b4719143af4575865653241718e4888fb06d41f6847d2c4913ce0c296ab124218ba105c50500e213ccbd080d7036a51549cd89ad0aea0ecc105924a8aef14b44cc852e88fb06d406b86ab17da11f44bc457580965674bd0876f0cca15dc2be83b30b465082224c1cf00965674bd085050ede198c22486610aea627405487b88893073c3b88ca5070e11224d8c70703e526b602581432dee4f1cb5b49ab821e601cb0741118e1a04423cbc7971ccd26a696d8c390cc1269e30c8595253a570a236c61908da0f224d2d57303ad268eaeb8b752ae611da236d59d0db611b24d0c71124e118e618786ab2fa218e474b499f8e2259fa4cdd26f1d5d25163d887a712892666386862c932f181c9514993a3860292194d2f1009a1414033832892eb1414033897487e705f409f427bad424954a0080d7036e0fcc09f827a931b1be45da47c58f8a14ba1f8c301161a0c82185c1cf027d0b5617783ed17da06d428c945505aa008418542198432565a185c2ef01ae2fb41b183f1036a0fb428c85a30616466cb1282d507624ee2233c2ef08cd262e3898d9893134494b16498783320bb43d4921e92fb44b4a4a4979ad0204224b7d3f123d1251e326957a928b623c86a427188e221bca3740ef832e1a8437d87a72856)) (q (ReplayFast.packedGroup 6 0x6603f8fe9077201fc31c80bf13721aac1e48018891750d484740bf817e18e41dc807f00a2416c3fb939d243213ec430956d225644a487093eb3096407487393410c1e42cc950848b2806431a31cc0bf00fe18e47964115a32a0b94156870718de2184432921d2256216c17d9635022a01e21dcc07f1fd201fc05f80510772438c31c8f2d224e407427290e129820684430886510ce44ac42d9167274a49d417c90e700325e04a5c931c8c7301cc48890b30b6f0ab415b859d82b2234a1dcc0bf006e01fc028905b21c61fdcb26887110b601e4154908e825f0ab468493fd0a96520c0c3407f80fe04ba0fdc92509b501fe03f80bf03f616740fc83b88b3b02fc0fd805109ee140cc58939d20950ee6281895527ba1674a6441fb80fe02fc03985b70c420ee427b86450c7262540fd87710e1a4054860858b03161e9c33e463993723c721dcc62109ee185cc4a8771077242ea30bcf1d2be63d021dcc1c7077116de05f85b70a06508c2a789111df916de03f80bf22de140c47a885f27b2153c4d0906886d71c44299407f80fe04be05f812f316213dc9d08fd4825f04bc27b8fe0869722542f4407f86d60d2c2db807e8b730b944e645b78aaa524c850407f869601fc880436b869602fc1b584f721790dae05f807f06960dac2aa85b70ace23047a145b7a29213eca11906a89a7140c9cb436b9e9213dc48890c2869701fc05f834b297662c427b80730f450d2e292807f017e00ec04d834b06d615542c386cb09a6153c8fa84f7007643042abc5031385153e27b904a89a71c448a4853102b2191427d860710da16e4358856719d90dae48884f721750d2e03f80bf1e820d2c27b8f1c8697140c3cf834b16d2500c775434b83de222203fc0bf007601fc1a584d32ad621848958ff52a920daa269c4d32be63f82269cff51f9626041b5c4e51f7d0d2e05f807f09ca061c182c50327b901fe05f84f700fd08e609b81e92c9a4fbc11c40eb89fe148401d80cf2a9207bc1c6886f2d5e215a03fc0bf060a03ac85e805100e63c741a58627038e4a14a54920b2a8a191427d81590dee430416c82b700fe41fa1a5c03b0696412a03fc2a906d65c1c5ef8c5501c61ffc03f40ebabe6134c7a1914929c613ec07590d089a72444af9803b1dfa0d2e2818492860b3f84097c9111db103ae83580eb214102fe05f812f1d650bfe27d986d243104be05f812f1d6e02fc73882ff017e04bc1828eb906963a441f3c5072b690d2e02d852130160fd4740430589aa0bfe05f812f1d6e02fc738805b017e04bc02282ff1d723aec2aa941d1d2247d475f87a72f2232f217fc05b017e04bc75d82ff060a3a4217fd3e910de222ca12817b89ca3a020b3c0cf02fe07842db40bf82ce04bc05f809b02f6134c30b90db1bf637dc7f490b320b64384265805b007a0b940d0956b10d2218443386ab11b644ac8b3912f05f20bfc30e90e70e12206c1a592750a9e155c28886a30d4a438c48089b511a240741f3978b0bc6431a30ec70d266e13ec9d9461782f6436c7f490b320b6016c01e92852ad613ec43084e5225611a480e939921c5134e09780bf02ce05ec41b8fe921663cb482d90e100922e7c863869d211d05ee0bd90db1fd242cc02d803d243233749f2886121c6407489586ab09ca44bc87082f9268249fc87342d1a1a2499c24386da82f7436c7f490b31e5a148402d92f102f64384c05901d0372431c3c283f521c505eeac892f1043a02d4ac581d10f7257f40bd4167825e02fc388816705a2438482d91f521ce1c143d3863902b21ccc3e48d0a85a357cc82d41678e2208740b384d3013e436c7f490e100b609f466e901d21c64b14873870528060b42269c32b09a63cb20b3d39124e2439c86d8fe921c6016c0b38cdd1e59059e3828c4b0e66423c46e90c6817f04bc05f816701ca3fbc3088fe0872714940f4860b0b0e2d5ca2c42db83f23f2a0b3c0bf025e03940b382db2172418c172964b0c8a13ec8f3928521e90b6e07282db09aa184430e90ba85b703941c982db0c233054295c86511de5a1a16dc4c92176618485e81a105b50e4e12f93e685b74f54a6085870d69097e272818682cf04bc05f81670326097c87a85553136425a12fc25f09aa43da12fc98109ca409a0b3c0bf03264f9a072c06309f6452205fc12f017e097c0b380e51fe63f847f7870709fa55cc7ed80e91fc9039609781672b220b64978817d04be02fc16d80e50a5618448fa920b20c6181c1c94611ab220b64978817d0c2e1bdc308906321f6615c3d390270b16126a308c555008a564416c92f102fa191427e839325ee4c543b1851126aa23c4308887d22ce1e9c078906f30ae40ba30bc0450a5e14c427d8607299a144497b452b809242e482584fd30ae2e7c33390148727011432284fd25ee14441c040e5809203945cf91f521765ee486791050e0e1ea444c909e81cb011482690650c8a13f426e88f32ae60fac82080e520a90b6e022959105b24bc40be821d05b615542b3852b0dee1c344d183928a5701140be852f0a6213ec303942d2e2e5334ba589450a2206e44b9870720290e4e86087a72856249c4a8889685b742ecbdc864509ba55cc479909f219e254445a83eb069d059e76c825f017e01147a08f1d1176351c26d88f312a2059c77e91f51e8e20847864167917601146a384db11e2) (q (ReplayFast.packedGroup 6 0x77c430862104a6119408181c10dca5cda074c0b70172423c01f80bb203a00b4af990e1031e1c4474b865b21b60bac053886110ce23dc8b394f109f60dacbc086072d7a439a05cc0b7017600b400c80b901d20b9460a886910c2219c4a8912b22ce044470690271d6e552487b856121ea063c2c581f3127e425a0f9c4fb30961ac487d4111816e18440744103a5464eca074c0b7005a07e405c8ea3217213fc11440b9816e00b40fc80bb003202d405c8e0f204e42e413e8c1521ea2184ae7874f21ee1e9c96290fa817302dc3088019005a02dc0fc80bb016a40546f1827d2176063c27e9873101d02de00c802d037e3cb479b80b71e3a040c00c802d037e02dc78e82a11e823cdc79680b905763d0c31081111e8e1e9c38481f31e4a03a478641f390063c3424181f28577006401681bf1e5a02e479b805b01763bac9cc96ef10dd0a8600c802d037e3cb479b805b099202ec7758d5f1ac6357407080b50b5215847a1939928a221bc43886a30d4a23b447d827d0266392c5fa803b09b613743a3855c84fb0ffc0e1804b028e1ca401593c72a5902ee00c802d017609f486d81f921720a8427b8eb68543436c4c8854b2926425a13ec0bb003200b413e84e5054242cc17282bb05a34ac475942bba1c2035c0d5804b2966051c0ef8109101a2fb42f942a1805a09f405d84e521c200648ce90e30d56500c863908f0dde551c873861d10c109f605d8611017600b40fc84fd045324fc83f40bb803200b40df8f2d01723cdc05b8f1d017644aca1c81df2966040ea988e4a81773cb447596ec817306fc6a340b7803200b40df8f371e5a1c443558f0d1a8e4eccba6402d820602e405d802d21b6418c81381e12aa22184433912b2252459c26a90f52d564eac87d800b0e1a233c05b402d8452416c80182d120960b94184802d0d5621a443389c705f249fc4a89167031e162c83787a726ae5b9cb25422989aa57bc9f390e104fa4072081c01909ca02e42d080bb013e040c82d906320d20b4482582e5061200b43558bed10d20be482988db24ce49fc0d283df0bc641ba081c01909ca02e42d080d7017608a486d90f529d221a443388db113e4bb486682ed020643ec386861f0fb24dac300812b0afe1c8439687cb24f620ec1eb877e845302ec00c84e50172168411490e117da431c3d882ed218e02ec00c84e521c2066c05c85a101ae0d2cae981df10d2219cb4d88db113e0f7c081841f21ce120c15d4229803213942d08bed04520cac3534229803216840208bed00b6148448d819905da33a49f1886910c2219c0ef88db11ee459cb4d83df0dc20a843d8841f04522f5442485c10ce2135ca7842a1a176441403184fb309502e605d82a108ea416c835906300b60b448258309225a02e223ac0b5054257f405d847500fe436a23ad43910de218ca4a83ff0b0a403ca1c886f11164f940c095de854302ec150905b20c60b44825852b06110b46ae8905a8543006405a84e50176027c150832b05ca11d41a581e921c64404a74802d03364d04355886910c20be488488db0e1a621475d804b08fa0b4223ad0db21ee43d41c993410e1a43ea1a5c80d2872066c4378fff21c10a8605d84e50542246c0cc82ed014a2184433912b22ce0d2c0f49575287243d21a5d0e321ee574485e42a18176500c85e90b3217241fc1758d74817702d400c82a101760fd48c798af0696412cc26808b2e22414c15d906f0f9226621a5c0b500320a8405d83f5231e62bcc26808b05761344399815916f102ee79b8efd05420d2c78e850b1e8202ec77581e109e63d1c38681110c3e4a8a05dcf3700b6148400c85a10d562fb479282e3090e1ec40ce847503be5a6c1ef841f11ae236c46c912b124e253c05d82f924fe3d1c384860f263111d602d8521287211d44388f4711f61c3430f87d926d64c9c376450b89aa0a821a5cf371dfa0a8426a8f4106963bacc23858b030a21bc93192c107063d1a1a5c2a109aa500c1a5447588ea50e21a5cf411e4a1ec438892c51e8e1f24c4142a186960a8400c850b0ca615dc82d90e3216643843c2984d218d194e87b906321ea42e43c2984d219915de150834b0a16006405a805b309a1cfc385890d207e453c74892f12b8215dc0be95fd0ca6400a385c50b003202d4385910121a24284171819d2b8215dcafe902b0ca713ec329470b816a07a4385821311051cfe82590bd0626246c83f80ab27d2182c25d886e8e17570400c450ba31e0062211c4f71c950d2e7a18efd1e6e016c9f4886f11da3cb47868d4722c90a8600c98af1dfa3d0c0f48f3728720064c578efd03d214943888873125e0a841a58f40854321cc497886f11da0064c578f2d0a4a3bf438884e51dd6498478687cf22ca265cb8a42278a06341a0f3d47910ce459c432885b10c244ac43488db12a2066c01a805105da1ec4404850b0a22540c0f380590f1a16fc1148227084601e43a582a0872713241c9438d831e016c19b800507191b860cc96728db74b0428889128d6b53a4184439387265bd233ac67509d91ac63d396e726ad0e4e481912b170e1a7c1c946a7a9921a9a1d4c19b07511a162788c5e8ccf121c3d889b08ca70a943424639821e601c4d5944f1819119e00c98af0a9d0fa6930830f07d2119c3f043b989924c8a1a5c5870c160d2a05fd301183501fe87b8981204d) (ReplayFast.packedGroup 6 0x185409c827f11950b1600c82c521c9040e09795b502050d7e00c9015216642ec40c90be82070bec1148051007a0d7c08190ba86bf061c17d8229069e449c81486b720390d3e0fc90e286970d2c8598afb21750d2e99991031a1a439219bd1e92c6a149c8834317b0ea491a17dd285025f13ec114812f134e0bea097c12f0c0e189c3158621062d0c7635086f911f90c5e01e90e721c2438c3d38d0085f704bc17d90b2861343843fe8b6885f71dc40978787025e4392168d107224e40b2097c4fb0452026c038806305a2189c9d0812f2106149c9ee817d083504be097822885a313ec031863100e2440c29382d1060242ea168c03d224235cc437886311da5a44a5e42bb834233d2150d48b107d08a600c82a104524392150c2bb04523acc15082c5908642ca150c6c906560a8428290db00b6490432f923711f20be44318651123612bc177835d211e056439982bd05d6325a15dc22909f60a8614c803d250a43840d081a7211d0a6600c90e484fb006475e422983f209f4751822904fa5b1c74d427d845207e413e8645053242e4b3790bb30ea479a14cc9432d0d09f63228b5a845301c411481f9217d08a603882291d7a01c4881966f21f201c45d290a284534f5403897b0842300fc0d3420b834a243a0d3c2eb0c8e2624053417b99d245a42e6411588664b540ea41118dfa5ba424396d4820742f419b901481d3123c63740d1995a61f488240bba07e4fa485040b985ca0bac74a40939ce605fc741408b83724bc2016c1812a0500660388df71bf600b400c80e101160874b1581bf1d663cb402880350126467480e80b921c260ec0c7886110ca44ac894885b017642cc1728707055a31bc90e807908ba0bec06883c1226502ee03880190116024c8ce901d037e3cb405c90e1031e1884016962b1d661c4429984fb091502e604980710032022c6fc8560812701c400c808b037e3cb4016962b1d6600d40288df71bf6038487185250126438419b901d0172146405d8115216502ee87185870e2247d429890e70c0e1c7c1f490c6817306fc796962b1d664cb40ef91e912fa423a049c0710032022c0df8f2d005a58ac75995f309ca42cc3ee901c811701c4016905b0116024c79680b91d6600d405d901d03020784050950310c2219c284912b22ce549c17c80e921c25dcc873870d020503a626a808a817701c404580931e5a02e4759905b1bf6006407084e521c2079c97690c6817301c482d802d133e42cc05c901d0faa2184228875b211d02e60388019005a267c859870720b602d4272820b21c2431c0cd9341090e489c87388230d3e53ea049c08b00e2416c00c80b5315e463c85990e107ea40740f084f321ce6134490408b80e2416c871852503d2022c79680931d661a2ca8190e10302139480e409380e2416c0458f2d21c600b400c85052f4215bc7db90e109ca407422487aa811701c482d90e303d214940168019315e02ec8598eb323d221bc43a894b114a22d4c2690c7069e423a038c019005a022c03880932c5602e4088817b01d21c3431592a32c9505ee020956b10d2254417287090f4e225a05cc093003200b404580712c560b940e1862723ea03a43848298812700b400c80712c56022c0fc8ea3274241fa038c08b01260cac05c80710d560f2496280e902224d040f9411189ee3ae2074c4f71d7d02e60458041012655ac430912b065600b4038822901d23a44b2584fb130205ec05c40e9ac9a153a038c02d01260cac00c804b00ce1414038913e8127022c020802d00320cb435580e9079204446f1904b2176066ca3b886910ca219c4a888ef22ce19149ee916f0db613ec75190c100e2012c03397a10e1a158c3ec861f0af20c740a58093253e2102088c6ab01d20f24196808b005a006405a871100c60e0c4cf92611d2e545c27d97bf0e6605643ed866502220b54bd795ef004e4dec27a854b0af20ecc254838506be46245e541118f9232b45d840e981160104074904b217a260480a84e52176066c305858707264de4386821081d3039404540b99d223ae49b38eba811700b400c80b9011606fcb158422816750ec0989272811702e41958019016a03a4088984d0c8a056415b80b3023a069c04592c5189211dc0f941a7816a084cafe8c18823b0ab40d340b3803211e432283ff009a02d406b84e503660fd408480b325065a04b6482c50c36047402798070a961384475912b04524fa42338e90845313dc75d41f38a9e3a42088c0e9084602e2074c0b9005a02d428280bb1dfa191438380e91dd607840888f4109e63d1c3868d99042605646104111805a02ec77e81e10a0a006423684492eea3d0c79286831e8d03a601680bb1dfa1c1c00c80b509ca082c7a08f252a3a3c343d88487054a5b8205cc4c9005a006419680b9037e58ac78e86171c961c448b788eb01d2044418792611d2e3c3432d866512ce5a4c35982ef11c21cd2088cb8713723d0a074c02d0e2200640df8d632c5646740d580d71d2e0c5c3329171230a18aca3840b9817203a42f3907e81d30064c5780e91c95040e30f84ef309503a61e18f0c817300b405c8f1d01771dbc2f640b9933e00b205bc09b0a4a62fc1dc402d816e02e407490b321b60b4405b80b901d242cc17290db0a4202ec80e8dfd0d56006401681bf016a051c13e90e1031e0e3434080a521c6)))) (q (q (ReplayFast.packedGroup 6 0xbc016850327024ff42a5817d03364b6c88140a3805e3af203fc02f1d7a0a64017802d007a388c7fb906d03f201fc2b0910280ff00bc016803d1fee41b48ce902d031e089c85f402f805e01fc00c80a3220600f47fb90a305d6027c14c81f90c9a41b40cd81592ba22c0c5a590f905de25d40ec40a380fe00bc00c803d1fee012c09682992ba243e203fc7870082149c01780a302b608449f2955110c244ac89482b104b601fc17a90f484b7149c0518211030207ac02786c90a0a56743228159098e2c0c4c181ee8423028c0ad86c9007a08447e5903f2aee418c32c8070842307e401741eb8082258a051c0a32ba200ba051c0a3005e409c0f581f920c507ae017832b065a00f47f79097009602d410e82d504f62da487a8c41027321a44a881f48147028c2ee86c9007a055c02581ea814700bc195832d007a02d409c8ff520560d3c025827b014504e6282956d03de58ac051c6c912ea403c038d5ef0421019e586904e805f028c025827d008201c401790bf05ca55ac434886107d6428c3269493127e152c27d827f20da096c87c80670272452a13fc04b028e4d3c04a810d053a2eda12dc0412ad62184895943903be01c443488db1c4602d483693e51aea40b4883827b2d364bb42f0910307be1054869413984b6114433f902c805f09f409c83010a4e010403882e504fe00bc32d959d0695028e13e8041007a08640518fe084ff30544b088e484fb0a648598677292a423a10cc0191fed07d632682c481a3161ca72402d805a3acc01680d11d7607d475c85870082132405183751d4621ac0fc94e91d2107d601e8e711d6601040518ea303f23a444c08e812d423ab474d865529263afc2a5862530b5032674d82e71d5900b606886c9005a07bc0fa80c900a2438c923886122560cdc9cc81df24aa4072064c1f501a200b40f7803500a2149c87190e11802491c2c380c92aaa0c84859886b06ea416c80e82f906c606ac86381a5132907d60168cd483df00f40f5c9171fb500b601a805101a2300406898b103d600b426490bb0b0e0dd4435831683d707bc85e406f865602d483481a505aa246a016c0d10a4e00f405a81eb1fea07bc85e834f1816018c83590f709f601bc81595fd005907be293830106420b7485041eb81a2098c0f581df03de07a40fa869924aa07e480a41f5807a0b6c7f041eb81a2149c01e82cf2a0607ac7f081f505da3f920fac0b503f20864af641eb81a20b3c176891b059e132402886a105d65144b9240d1807a09f400c8ff7220e439406881eb21a607d416782e7214507d60ef81ef24aa40b20f5c27d0032439488381eb205a07bc4c082cf20da07e445590be83d709f400c90e501a200f4b508ff681a3441c292803500a2440c13f955520da40b40f590d31c4e00f47fb81f507da42fc851834d05ba03420f5ce251c42069428183c481a3077c167403d80320bfc0c9803d0a4a07a4a8180d0807b006417f8193007a07ac7598ebb052a3a8c03184fb057655b475c42bb8aaa272214ac01905fe00f40f592190cee3af20f5c01905fe07ac432885b05f6006415d41eb8032486417f41af822e0adc56f40d1803200f405dc44d1d7900f600c8295007a1414ab682ff05764864430912b10d2257c4a884c9007a567414a85a90326196cbd080d10136483c322937b0ab215440d78527122e37446e690a10176504414186a10df2371c00682ed0daa07ac3e887b2835f0bfc90c886907d6428c883898119ba40b40068e7b035e434a15dc78721c90a5614a830905760dae48b909e86131e1c14ad0a322060a5487242b98c1a0ae217fc0d1207e245c068906c85c3149c1f8904a807b00f4068801920da245c81f42d1803241b2162c6a105da454a13fd1030192441a01ec2c500324394168827f058a0b8401e93e500b614840c9901d21c251dc9f1886103be44ac89782f909620c22170c03d27ca016c80e859b19ba438c30c82ff2ad90b4616290da84ff00640c9827f217e5f5483f427f80320b4401e834b00b6300413f803d00b6300466e9107077a168434f82e08697028c87c42e1832600f4290805b18020b943da93e3220621a443081df2682254447b910b0c3e17fc274856f0cea597a168c0190696210c1a5819305c243e4168886107050b861b5834b007a43e4883910b00b64f94314902d05c211ac869436b869643e40c9805b06d60e0c430910705a30b442344383807a22ac053436b8cc64fbc9f4434b858a42ca17dc50327b10bd603182d189f655b2162c071058a425c48b90f8858b486443288ef10c223dc038805b2d064dd485142bb8c8a4f5213fd3e5205908a637d86d883db52f49f1886103be44ac9a284b083d7197426741af85ce1924bf3412f92624342081d4290ebd03461148051007a0bec00c80d10206440c60090ba820708a4a6088612256034400c82fb0695034600c810305f604bcbc081eb03425304433916701a2442c93a95b5220d034617d8103025e5e040f594c110c21a840f681af2b6a1f240689109137a2e1a0f6c32b050e06bc48d41eb8032440c8828287035e433a09cc91720fd040e0c382fb0452014410e803d01360064081832b058a1324a5e82f510d221844328867116a44ac894887b22ce4ccc1688e25220640b417285dd0aaa4f54067850d0b165d1c15d85b901da211c0f681eb0d72) (ReplayFast.packedGroup 6 0x336201ec4fd007a5a0a08cc019003606c40df811921f23fbc86d86a10df2191440f93350f620b644bb90cc8233006c0df824b023206dc0f78299216625ec84741ef803606fc00c86450a0600ec27b90bf1fc21be418c876305b225dc48d41b780323af47518eb31ce215542a2855a8233006c12581bf0b5253845b497870f9206dc08c8eb3127239c20dbc5a90ace056439987b119de06dc14c908f0df20ba41548d0b193a0d5c62f41b7814a155410c41b1803616a4168906320b6149c35086f90c8a06c47e59217103e3a4423097110a9e1cf44bc41b18032006cc57832903e5048e19489ce82333a6c125909681a7197c2c386a10df21ec4b8e8119123e23e44ab85bd2fde13b205ed84f003502de3048494814b06dc8c9916e80b3228c463898f12ae07ba00dc02d00363d0c2c380191e8a1a842d480591c963c347968725042222ec79b804b02ad0166016801b1e8606c477e80191e8a1a8405b8f2c803700b4796802d03623bf41148ed904ce096c2a6802d04523b6426481b11dfa00647a285270d4235842d48f0d008e098c18180bd1c9601440078eeb0b422fb479287b105d202944a4894d129e44ac42d88d923d201640ef885307be108420f837b044a034c00d8274817b00b41148ed900323d1405e8d5d1ac2048c27d850500ba3cda091c02d04523b6400c8f45017a3c7426485270d42026c09188a31292251c4c58f46824700b41148ed904b602f478e81b11dfa358c6af85850b1616ac7758bed31163c940918d4724b9098e01682291db200647a2825b017a3c7432681b11dfa149c6b18d5f04c616142c585ab1dd62fb4c458f250976497443791211c96048c6a34263805a08a476c80191e8a02f478e84c90a4e1a8404d88a3129223ac4a391651e8e13ec4c540bd805a06c477e80191e8a149c3508301110202f4131425b805a08a476c81b11dfa096c133c19d030a098e79292ed1dd5096e01682291db200647a28f0d0e4a1b5c2c2858b1e4a2fb477542298b5203842b38555099200b40d88efd00323d1429386a101361be4322881f262a1e9c47988eb11ea3d1c4af88f71146217c30f8d050b5a0bec79b8ceb1c961c4c282959b1e3a196ca7741b1805a00647a285270d42026c79684c90452188437c864504b6098c451858b0f3a3bac2aa9315174606c47924263805a3cb432280191e8a1be411486a1129223acabd86bf262a45bc7a387b11db2392c40a8f2484b700b41148f2d00323d143508f1d09ee392c12d8ed90f3a58ac2c582111e6d096e0168f1d1e5a00647a285550a8a3c32114c02d1e8600b400c8f450d42149c04d8f2d0992161c46388f9170e23ac8b786451a0a392c98a8f372c563b62113d6391e6d08462658527013650dc68241f58d4208a20f7c6d50ce620420f6c3af30d506de3228dc6801f07b40078527036e07b62c586a10a4e09c41ba800b11264eaa0f5c0d70c71079eaba8887123d02f605e800f036f005c9af4139a52a099c39b40bd83c211c405e401b8d42026c137826b04d2211c00d894922820dd2052c2e92eed01fea70891b0aaa212c0d186d7202101be27e8d05007b136447c402f835a537c28b402d807a0294037802f005a01fc19681b70272158482d41b7865a15848254139805e029403f98b11d460b1c759407f805e00b401e80a500de01fc293813903c20604a818ea3065a3acc0319551027e13ec43481cf050225445b498031d7d04e601e80a500de00bc01681e7065a04e40db8e8083cf37e40db901c827300bc016806f007a029419683f3060904b643288ef22dd00f601e8fe9014a00f47f0802f316239c2052c07f0a4e0c041728321065600bc759812d1829028e052912529fd01be03f836b00de04e40f3803500fe07bc03f802f005a18848ce81eb312a1c4c05141eb83f201fc350821d0a4e00bc01685dd007a026c0c7858b307621a4430886712a2228c8b384cd135e26540e08b690f62600c16285bf0c2a1d1c49b88df0abd079e017819983f23aca09cc06f005e00b401e8139033239c4751812d233a0b9491580a4833300d4028802f00de00b403f803d18023f848ce835e827301fc01781e680df01fc017806f033204e40f3ceb904c642ea0ccc07f005e0b84748413980fe00bc09c8eb3216619dca3c4139a9d22194477916f025b01fc01786771d4501be096802f00fe149c016806f1d223ae475986a129d261444348e8112a24bb45b481f51d3501be195812d005e00b403790e120d204e40cc95ef25da246a09cc07f0d42132470c8e1500a2149c017802d0bba026ca5e81eb10d22184435902912a244ac45192ed22422da4289909f0c9a524c36686c50a6e0db43d7859280df04b4017807f0a4e00b40f3905b0d42614480192ed00de40fc5b481392979079e096802f00fe149c0169479033621a4a81895103c2079c6fd8da325da2da40fa8dd083cf01fc350852728f22184017819b2a06078443288ef10d22544195812d005a026c05a81e712360b54177901d0992228c0f6863d201e0a5c175914083db1a8480780a305d61934a49861f192616c436241e7807a079a096c02f00fe149c01e8e711fd23f2c7f98051006a1324a74819b0d4219dc13888691fc23efc4a881ed16d207d47ed40a3a05240bc471900e80ff0064051807f217e62c414c407f8532028c156805100fe)) (q (ReplayFast.packedGroup 6 0x154c42a40b3804e4eba02dc03700b5028e0008faa81370b94051407d80023eba028c01b00a2017a037d4c92821017e0008f9480a3378c29786f7250a0cb40948221009202ac78e904b1fc261d43b9401b803642ec000858e80373ae400d800100a20be49358fa880a31bf4350805100be4244bc48f0e80bf191c152867b0d81014687080490dfa1a848b696f112a622dc1a0829d054a3e3484c403d80023ea2016c2bf0061006e75c82d92b220a4a00cc01b076d000601e8019000200b402f8051220601bc880852700fa0c4c85d8ff33152026c88290e10df6193446e8b6924de312c8148eb902fe0784a0b81370f9a25ba03ec00100a20064881807d02ae3ae203ec00100a201f411290ce80fb014403780190002440c18086fd0a4e00f4880805f05c6124495c81ef21ea22bc0ef81e1225640a4890947b139e3ae2028c001005a02d4334805f007a0064883861900a242fcc57853129c662a410c86f71236026c21c910b038e191c46e906c80a3006404d82df003200f4883805f0b2a0edc34f861900a2073410c80430a5a14c427d86f72dfe4392028c2df003200f48838595076e1a7c33092db0f42152c14c864d2e4650ea01ec0190a4a00f405f8051019e017c0df815d039a51f434c82d923d221bc43888a511da216c0b3809b054601f401c8079016643920b3c1b102bb02fc06780190002440c0abc97b213d033e02f803d005a00041898019315e07aa05fc03d000200b405f831300be0734c5792f11d4502fe01e805f009a177400c8001037e02fc9788157039a072c87a910320d2124486740bf80be00f42ee8019000202d475c8eb31d7a033c147879b0ea100f601e81b1017d03ae10e80f2817f0a6402f803d017e189407588e729021d5c2a5859b2b1606ec2928019000200b405a856901ba05d4334809b03be107475e40eb807a000401680b50cd2057402f8019217e40b407590f9139e3af427b829881d7164401e805f042200640b382d125e60a640758ebc82bb02fc9c8803c817f017c01e81e9307202fca7182110032000401680b516d219a404d8195205a442c1be82e912764abc18840bf80be00f40f494e3036e177400c80b5042605740f9869f0d42410c82b907905d21ea48a882f1017d07ce0db815d00be00f40f494e30422096c2648525042e414a0f4c24b003242fc13181e904b606dc01e805f0422177400c80b504ce130c268822903e608e438492f11d3e2274756426784c600f402f81d12a26017c978825b0422006413382391d79099e00c90ad1d9240d432682a3071d098e0db82d0845307a40db803d00be08442ee8019016a43540ca81f304524bc4764425b807a000401680b50cd20a62125c1b1007906de00c81b721ca006404d803d00be092c9798019016a0d6438a424b849600f402f92490066071c31385250a6613ec97f9164836f08740db424b807a017c979821d019f0064000802d016a03cc75e403d807a01be00c8001005a02d40799102807b017c00c8001007a440c75c9591139e0b6487a96f121c100f6067803d0e26017c1088037049601ba01ec05f019e0844000803d00a200dc09b964d10e2216c03c824b27e6183415490a8849705f497e403d8422017c067824b00320004853910d1d82312c86c87050079092ea18805f019e084429280011d863a7415c86fb0c8e3a0c46e899a845307a409b92bb2c99033e00c80012206006400090bb0dfa62ec1808875116a4ae486780cf12f6026a067c22500be08440008ea50602033c45f4225aae6017a0f7c48703dd085e801846f26fd033e067879880bf0064000802d016a017c7a2421180023fcc00c81b11fed07ce0dd8213162107be18095d483d7000401680b50cd242fa0f3c6e904a506de000802d016a03ca0d8c001005a02d433440ed88f603ca04dc001005a02d484f8669214501be0288493026e13ecbae93f280b704dc076403d8c8e237200dc45f017a17f2007c9a525e10006000801b001e62bc00c90bf214600f4333984d21a5003e00c8001007a003c75e8ff7026e08740a885a90ace0a642aa8ae4801f006c00092f1001e016c00c90d31fee428c49c829880b706e400c902c801f006c4e78001007a162c10c8167003243e2000c001001e00f2000c0010362149c00d809b00b641fc9378b690f6206dc4ac909700de423a0dbc01b315e3f6c01e821d0b523a6c0a886cb0eb2428457598a90f91016e00d805b2a26246a02dc05b007a006c0ce87b107f202ac85989390dae3f842a5804d036607aa02dc6a1007a006c937891b00b6079c00d98af1fea24e4871405b85d21ec401e801b315e016c2d498a90f9206dc7f4864d05e2056464e41b785d21ec449c837d21ce5facbc741b18002006c8079015315e3efc80e87c72cd21c94479858712a240ac4a398a9205d000601e801b0002403c440897b203255cc74040018036544c01e88810002421a08cc72d0b3e02f410b85fc817b167c3ca83b680b706740cb8fe4807b026c08c852100b602f4168803d20b502f602d85210036026c0d88299017a13ec28095b51d66438c978817d038a034c86340bd80b6490491b88f90602252c0db87b1017a246a0dbc7331b8d06c600d81bf00b614842718019013613f401e821903624bc4c2b81c5205a212c86941b1803606fc10c85550b52159c322850702b2) (q (ReplayFast.packedGroup 6 0x4149817a80330f14a70827704e9000600c862307ce0f1400082750b2a071c2eb9623076e02a440b86ad036217f2000c00100320f141e1805e80030f9c00c842b06560f14143966f23ea1c0404b82c5045200049f34287850e0f140f04287850e0f141144287a32a2194477886912a20f9c1e282870a964ffc3d094ff04c647d400c42878a0653f2133c0410fd106c62ca924525b614f4a1440eb85ca426c914401987ce06c407580190152625200cc1b10c4216541ff8019078a15844d481c9050e099c1124287839205f41e2804103f25324053886912a201f4b3a825a84cf09c4143824a81d70f1407541b18b2a0edc34f862107fe00641e28267036215841738275038e26a2173c3c504de08840fc82690e120da417381c913510f9e01e83c5aac24f0c1f343c38c46311203dc035248e21a443288b510b60d0c953807a8783140cbb643af8312613c86a4309800e0c221c7c70d02221894296411b80da25fcaa7983f0256046a0cad30d0a0d060e16383fe81270e0c0498e65032e065474195bb1cf9024e1c1818502fe060c04995bb1cd50e0ec028e4302fe39021acc4fb05710d1e25581c1230a0d1c3158258868f12ac0e09185070a096408580bf2316031463f972c86530c8c483834c86030b9404c860b2ba626bc3c142198432030c00e957085e31894108853085c3197c4c640598fa21bdc35085230b52161c30487a715722aec67f8059237a33da107c20f2d750b562f485eb0b0a15bc37395ca85a3082496a83bd059a031a167c5a1041217e2163c3232436031c01380692a4a53ac10a41238fbe083c09142b997522e3c150c52917790a4e303877105250a5e382831702b2342c4d987c8852709dc139827484ef07e41144273800e098a12ec375309e0b9a11dc0992c7108460e486270e2a302421e945b0966166410882a104a908460e4924304b2460caed953e83d335c46b48d5b063a347a0e6ce491e523c8c9bb8f20836711fc10f41ada9161f94091c47f018d044600d8ec081df400c2c582fb071e400a01cc303110a0c42003c6a101da06b414a80ef0dfa0b7c0918039054604440f49137039a25244a6894f12a6241442d88a722ce22dc139800704ee0d1c006825d091a121403c8137046204d40d98429117206ec46141e98c9a08a2091c12303c10736151803905be1bf4a299136836717042dd96130a1222e43b288c28087010c1518137287e016a077c05f045262bc14a81ad01da048c32680ef03de24e444282b924de0b42077c295035a03b40d9926f039a065c09b8555127259a407788f121aa459cc54937d21a107360d9926f315e03b417787b1014906ce14a864d315e06b407681b3110a09aa0d9d8af035a03b417f8197315e0a540d680ed02460bfc09b855501de06cc16398a90621072e307848f047506ce9be891f124644a4008887b27ee0b4402d82fe835b09f40d981ad01620bc40d981ad01620b6401781bf01da048c0e582f503de0a4c13883010546044c32684c90a46161c1c141cb845200bc07681cb101603b42aa85450651072e2aa81a312720aec1ac81cc83670a540e581bf04d603b40d981cb03d224e411441cb81da06cc0e5858b0d420a0413d98af09920bec0f5818b0aaa59a442c88eb0f4e5d5414798a9042107a6c27891a83970b5480181cb29c20b3c170893905b506ce0d9900305b6048c1688515309e0b820d9c1b304fa03b40c5812303d20ebc15c869d052d0ebe1958299054a0a5a0f4c1e904510a660e28317056e05645ef41e981da1454bbf8503014a0b7cac987a7053212cc0f441b3875e06cc13843af837e09f20e5d003037e0bfa0d9c0ed036609f40df826a836715542a2829481b7036c8b740ed807a027c0764123ab220b6403986a10726006c0918317045209ac37c9334824701cc1c9801b25e21b2409181cb036662bc11482c504b60c4c02f84c90a3e52121c9c09f0b5203b2149c1eb037e0a4a1c7c18b0cf90e36b03964327fd005e17187a909121c64b3a4011802e0044b904383802650f21bdc5870c161b721bac64522de1c1c417436d807a09d411493d504d50dae2d296b086c70b94bfa435fb01227121acc58712150d36186839b261a450c063802711510006000866a869700042e1433780021762194c001094d0c860009866862f000463b431380023dc2188c0011ee90c260008e62860f000418343058002396a181c0011ecd0c060008f6285ff00047aa42fb80023d5a17ac0011eb50bbe0008f5c85cf00047ce42e180023db216dc0011edd0b560008f6a85a3000472a42cf80023da2163c0011ee50b160008fa6857700047c242b980023972158c0011f110a660008f86852f000472c429580023e2a149c0011eb10a3e0008f82850300047bc427d80023dfa13dc0011ef909d60008ecc84e300047af426f80023d92135c0011ec109a60008f9684cf00047d9426380023eb212dc0011f35092e0008f98847300047bd422980023e82112c0011f4908860008fa28433000472f421780023e4a108c0011f0107ce0008f9e83df000472941eb80023dda0f4c0011f2107860008e60839b00047c741bb800235f20dbc0011afd06c60008d8082eb00046bd4167800235e20aec2e52c2e1b1a0abc2cb006104a63e885230c1a24b2067d5ad3046246439c40bf804a007408340b58a9a) (ReplayFast.packedGroup 6 0x132405c8171002e39347238e4f1c8615d4291809d0b221914a1e4023801200140b880171d22008c303862509a2130c03780931c8e393c7288e490aea1bf43e88812812718940378eb302e2099c0498eb11d523b243a28709130e3a0434f875e812705c404990b121821a8437d8986812705c426880bb05ca550c43489510dfa44dc92684d716e901be05c8171002e393475390d11d8a442413386a10dfa261a011c009004602ec2e987a10baa05f404b81711d7a026c75140239d22002400280170b0a166c740802300de392c74880091d66099c0c082e5014e218475e84c90d425d52037c09d1d6613240b880171c8e42c4754826703021a8429193b119d1008e75980b902e2005c7268ec5030201ba004d433000b02e40028627030600143138e9100463acc05d80b9001259740498e810272073c75d4139817207bc76240099d7a1e8400286271d22008c05c8171002e00247268ea71cea064c04d40098f8200142e7862700463acc0048e811cf6037469a835e80133a440ad8093039d00160118eb3017605c400b8139000a176ca3f85d50f421efc3e0875f0b0a54b40b281f3030e00247488e810706073a0c3c0bb28fe1d7c0b880171d5239dc74381871c9d07ce95e8435275d061e05d947f0ebe061c2ea85970bb602e417297f523de0a1474881df23922f3c1294165802e1bc405c81711c9a3a9c73a8e851d8e061c172870902ca487c1ef86a1275e3b12002c0b91d7606f40e48e911d0205f4759801700461bc40b881e3039e07bc0028e471c823914a12864d111a44a4477889b09ba5b7427d97751ca100162c881e302e252f44b4886910c239a41f59129000907be0b880171c9e3aa41b18e76839f3a442648017039e2db472041cf8d421324baa95e88273008c75984c9017602e40b880171a3e56b469d8d371a5a349404c86a10dfa148c1729487071606f469340238176073c01181ef0c4e52a4baf947f0baa02a469a85970f8254b46ca8c8d0292050409c41ef83e6025a09cd2cb03de10d409c41f39d6602ec0f98e912d423a0405c81711d463aec3a28ebe83e71894a9e41ef8b2e54b496591be80130bc438a94a88007000c00497208363193c12883ed1a610666088819b1d2248ac0be81990bea532c0fb8025296d066600b8275034207ba00ac5870a461a8404c84c900820ee4b9097ad10d623ac05386bd09c10016bb09425002a00143cb40bb812e5df42a58eb30c8a099205cc0171c9605c405c8eb30176000474881711d460784383864528ca30544aa88330f4221a42a593ff12a23ae48b993410d3e5efc191927e831305c47514185a286009c18680c7076e5f44b72417183c20c340b881e129463ada0b8c0972ba23aca08ec7d10a4601b44bf94a303be0be416a930b03e903c67da914281a70f448b140979c96005e04b81e5002d025e04b830512220c22017c02f1d710306191921b0d560d5499f40978656005e04f8016805f00bc75640179d66392c75181e1012e3ae48c78e7101823ab4b248e81031250cc74d8ebd06fa5c2400b84fb1d7e0e3c29740c1812e56ec75c409783c200bc756984d1d3639c416f864d262a1554479854512a23af49ab984f07fe0c8c3558ebf24fe0b1a017c1e1005e3a8c04b8e4b034a02641fc9143261a0c340278eb7018e077ca198ebd0d42217428f89492592034c74082091d7501febc88062805f025c72583f900fe00ba04bc3f903c2025c493895101823a8cb7494331d7903060f281e0812f078424c80970c0e14c437b852d09f60fe4060802f805e0eda04bc1e10b9a025c740819d2e923a42060c69f1d665bec74d409783c21ec42e685bd1d02161c1688eba80ff01fc01f8e9a80ff06943d882e30d3e487c37e86ab1d7900be0f0851900fe00bc0b8968f05ad00be017807f9d5a078417c83231d7a5ba44a48905012e01fc75d988d12fe197c75b40979d5a07841918ebd2dd2253c8b38949120a1a8417c80c107ca025c75d988d2aea196c74884f903ee3adcbb28e80812f078475683231d7a5ba44a988b70dfa0be417180011d22121c08e833e80ff07841868ea306463af437e82f90a320f2475c80011d2201fc756887f2dd101fe28c83bd1d020f2475c809700fe392a04bc1e1061a3a8c1918ebd0432613474d851b0a8901fe0f0830d1d460c8c75e86fd05f23ae40008e91030a0b9408e9176805f031c0f040198a0a6122000c019078a017c1e2807f233a00bc13a822905ca0004be0809680ff0f1418980f1078a08a41e2807f037e05ee13a813b825a4652078c3c500fe06fc13a82e50002063c1148041014e219447781e1078a08a40df82752c565a1c162407f80fe025c000818b00e6162c00c83c5055a03c413a9895000e0a6409d849b04ba1c34c3f413b84961a7415840f1878a465443288ef22de08a204bc3c504d501fe1e2826b0002062c2c583c500fe08a42aa80450c8a13841c088eb11e244a443e916701e101fe0c5858b0f62126c1144019937200641e2807f03320c2413a407f8c4214b427d89b9078600041e294d50276025c13a8007037e0cac137807f0441025e4dc83c30c42535409d852d09f600041e28063044207cc16d851f09cd006631083c5003209d43b8827280330f14c588035000200642d485dd049617443fe87b104421c4404b82db24620a5c1124097878a))))) (q (q (q (ReplayFast.packedGroup 6 0x5474022cc7b1926184c49b893512e247f4aff8c9f103a32e464d8caf193900f600383c900020dbcab695bb02b20adc28384f129460b0c8258005055a24346154039807213540038183000e486c0038fb5250900e6880800120d100de3eb8006802b0b944c24007800e00540ba81b7007a08a401c8275008a012c01b80cf00a2000431381c3028e01948fa84e52346079c129847309560ad40a2405180be1c1c32282e504fa1394b25826528ca0c4c27d854b0f425dd49ff807d0e8a028a01bc01500c613ec01b8320808b001c114803904ea001402298b100bd01161148005000e05ec01cc03d231e005201bd1490cb1008e2828004800f008c13a800704c600540df827d315e017c3838037000a0ab401c870d052a0adc16f8667185e0bcc12d4039802a008c13a81bf04fa62bc02f807d091e1e9c4d88294806f0054c57805f0e0e001c13181bf04fa55cc12d95c10626162c14a8647092e181c307920b00f9008e2d48037004600e402282c52ba208a2022c263002a58ac4ba8071052900e60728228804700dc0028023045100de01b8045007216a400a827d00be08a414a864d00a20c4c0c784092fc60efc434854b09f60fac13f4051802a051c114804b01ae06ac4c881090a96626c5f68336808b08a402f813b000900e6172805e806f08a40cd801501c2017ca5e886912a222d41f582e502ce06ec3838645055645cc419974128ca1a9435180b511720a54b09879080470054c5780ec802b008c01e811104d600e4002805109f6005401b80f30bba08a42aa804503f603242984051806e14ba01cc26b09a608a201bc037002a00e406787110e1a001400082fb06060bd4138837522de4d0417788f104ea544c8b396ab05fd00de01c8005006e033c388870d00a2065c04582172182155428181fa8117014401c8005032e04dc067870d07fe1614269822502fe072a028c0150072033c388870d000a00042ee828f03620a0413d83750aaa191404b85b900a203ba01cc015000200e4389870d01160bec17a826f01e6001c13a82e5282209c2045c18700721c34389822904c6017c00381cf04e900e61358015033205fc01c87a7035100e60c3931511ea21ac00a800103621e9cc3f8039011652f413a41b18f4e0a3a0ccc1870dee00040cc827b09361914288881e83330c5c0cc41a98c8a08920ccc1870dee06643078225103e144424d4199830e340c11440f382fa066c0794111822200520c3c17d034203ce9788274802b061c0798015045209ac051819904ea0c84a16879f04fa613c12d41998332017c2aa81a105ca1914bf14199833215540d0989b052906664888274830f03cc0518015030e09ac0118229033200144e7864506d906662aa804523ea155c03e418781e6028c2c3826b045209f430586450da105fe3d38224802b008c01e80a304d608a41318555000e09d40d0801482e30b9489b412d861e5e8c93040f3804600f2028d51304e9008e114812d00a203cc488802304e903ce114812d00a2008c2d480f304c504b6114805f00a204b40b8817f04fa061cbbf8262830f0104002966f04c621dc162417f80a205c4096826b04fa189c29684fb04be203a0b8c27500a204b4003827d0c4e492497981c70066001413191f5295214b418b8159056e0ab437b84fb18aa2f7c97a84dd0d3e23cc3af8951112e1e842ed964318ba1ffc18183af062104b616c812d02e209d4aa282df03d505c6172812d85b20a04aa2827505d60aea028c05104d503b6c58827480a308a4028817104c6001402285a901da09d40c9812d014105c60288005026e08740a881870146139410995fd062616440bf9425178a223443d896904ea074412d81a905290146114818700a2028c0cc827501ca05c20ccc045043a562c3b7831306421714a12417180be0b94bfa84e5062501460b882290b52066413a81930362141402881cf84c60b94a0841b183264f9c16241998726098a0b8c07302e209d41c9834a831321e4456830680a301cc0288268830f16541ff80ce82e34864434895104c60c5c3e1829482cb00d41054139843e3342032c627000201941d383ad0386051c8fd8253051219fc10d41358d9e1752093c74d0efd03ae35080ea819f033c14a4111800209f2067c27304ea245c13140c98146187c03e40758016066c2c48775072a14ec2d8823500ea1a6a05dc589099a00d404c8079108e08c429c955a81730bf414f834081270cbc0494097a1a2000411c4093891a213c017c1352b91008e0fc827c800b00140f04021b07e0f1c062401783ee049a002c0171c9600840028eb88043008c010819b245600bcb9e8e9080433a6c04982672efa029c43489511d660014a09802104f1024e133977d014e219447788611d66132404c80b902e23a9c74a97212cd239a4010c0b91d7606242c382671d66008c00280bb05ca029c43091291d7a608c35583232b5a01bc748860b01263a041f681b501ae4ebc946945f0042601c10380ce81270c8c35581e32d52627c92883df02624ebc169802117b101bec488327064a0d1a017c0050222008c1fc819b005e48aa001c7b10d4255fc3618003129100be0cc81b11d21008e002802e80130c8c933910f064a031c0fb911b0d520fda002ceb3000a0024011969f00de032475e8eb3000a0024011969f00de4a1427d865680df) (ReplayFast.packedGroup 6 0x138ca0680051dfa3bac7a28f410df202742c886a1025904fe0d48f3703523bf40f981a90a3a132c0f78591013a03c40f18f41272214c47a38607000e177402c834d027e3d1434f87d1195107ce00381a903de02742ee80591dfa0c341a69143018e3d1401380692db60854b2d8f2483df06a402c8eea827f001c02c830d2286031c01380692d9e0b5a078c0070352503400287130e2203c40f9813f03ea061c0c2c00709925034002916f11d606140f741f58e2606a47a3413f800e07cc07887110e2602a437b81a907360164036897f294660fc34381cb05f25a5c888865b2ffe0edc2c281f51de63d4c79a809d0d4204fa0fac00707361c44078805900da25fc05481cb307e5a5c0f981a903ea183477e41f5800e553ca06811d033107ce0d480f11e8507be0038059281a00140f78ee9063a3bc20f7d7652eaa3cf2078c00703de03c4ab641ef800e4c3400387110352503400281ef1e963ce42758f0e83df001c0d4871100b2503400281ef1dd23bc42758ee283df3d140f5c58b013a089c00241e7800e1c443898059281a00147798f531e9a1cc479f41e19e223c4c78a831d1e150746a5886370e560eda0e7c2a9165d072e1ce93f883771f943ca85b4836f001c1a994a28357001ca068005035606c4c588f4b26ee3ce20c3cf31030e3cd20d8d0dd21d20c74875418383063cd20d7c007281a001486498b11e4d06ae003940d000a43b4c588f4c83530794003419d800e503400298b10c8a02946818edc830f061c79541858d3e06120c3c31d1e650596003940d000a44242c381653162060e79f93771ea5059679a90df047643ca09fc5230992231204bc23115f10166003832b2286009cbfc891b061a031c0fb930d03ca01643899391012e05fc1cd940d000a14c4303813f030e060c79b816521ed061e8358efd02cb161c0b24183800e50340028501073605fc02c93910e260794186930d018e07dc1959143004e5fe448d813f0a62181c027809703063d0caba892310b645820c1c19d0a0200d417683511ace1a245ea413f800e0cac196940d000a386c83490f51e82129428082ed26b6359a096c007018a0be406181df136e148c462944b1146196c2b7886109f251e479b41118ea63d3a02cc007012e0164388923d004e04b202cc111000e4c340038097030618b41cd940d000a19b402c9109221641bc88290fb0c16161c02b85010cbe2abca364059800e0e6c3368097030618b402c906b220e43dc9a98b1a80b3025c0bd81830c5a04fc3f1818721f2016487a4187800e05fc1cd817b015204fca068005012e061c1d981830c5a1f8c18e91030c121e9c5d387c92c0e12a410141879c1e387c18e8e268307001c1cd875f2ffe60e4b4f8097281a00140c18199030e3d0cc5890e28333001ca0680051e8a62c48724187800e5034002831d033262c477e81871e6d0666003940d20b6436c0c3c60d023a60d20c1c007281a00147a398b121cd05fe0038069040a030a0bdc00701e214ba0bac62d0a61059e9868006828b442478a8f4d1e6a0dec76f413f800e0c5410380c68223160c0034109800e042476c82d1001e04440f280050b6e3f82088c36f000d042600381091fc2503400298b11fd104260038109000a49ac17c8707245a3f6a084c00705ca4ac4383921d2dc63fba076c001001e03f40ea80e582b21ccc58140c98c8a30f200cc6450c8e4252007c0070182001c0f28001001e001400c861f24da14b40648109055a167200cc0070032039405680b1003a0bcc2b380c3018a1f24161875511a903960038001001e001400c817d03ae0bcc057801d018603140ef82f901de03b4072848f0c5e228445a82ad0e120d12084c07302a220040d74019800e00040848019000a05448348ff302b21ccc4474109a1ea001c08480c12205042600d84eb213d03ce00380ad16e202c2077d1051ff24294817975721cd03b6834903f20de41b482d86f501da251a051c00101460752076c949129a44a4477943b1fd243849b4901c81cb001c85d8fe1216602ac44282d12029033e5748ae306762b7a064c007056e3ed4b5640b585a2001a033c06712ba3f42051c00700024b54bf992d6812f001c10493248107001c04f82090002020c99280a28107001ca8080050a06546203ec0072a02001401d82090002152c05a807d012e5c4cac280832d36414cb88817d07be33a443488db0192412c031897f09fe418a064c0070002026c321906d059e41ba05ac54b000202d430c94811df902d600380012e26591477e40978a960004834807d800e5404002803b27fe4b6c3af87a102fa1a7c90f86f724e100f62ee85a9007300e4ab680f1000d00e601c803d00e3001c1e485950c324914000900300fa01c493880a90e2a3024185857127fe05f42a5809724a649acab6820d02d24b2c16682cb058613ec01884ad09e2113c01984df06f223c443e95f71fa23f142a28fc2812f000400280a30a06025a051c6331df9025e30c859500025ad4bbf8f0080e3000403881d30872017c938407185ee01c203ec0070c323ed4296407187921ab4032869f000213c4038813f02fa49c437b807d0117532448a407d89e21b044a9886b297a3bf2038c0a91b7a0cb425086fd193101968af919927fd017e30c85950002074c33089a90c0501163f3804480a31f9c000815909e2)) (q (ReplayFast.packedGroup 6 0x4247fa405980b2019a038c05900e100de02c8036800f09440034017802e001a14ad603000d046e08d8006835b06b40034293858e001a091c123000d084602c821080df01bc00340b38166001a004c00700b20022147c793000d0a2602c87c4822b0454003428780b261d2142c05908210a0e02c929e810b01640424281b122001a13fc64f000d09f6343800684f7016426840ab80b202aa127c059049d09e602c8d2884ef0164604427580b231a2139ccb7000d09c6a65800684df5504003426ba58e001a134c0592181099eb4f800684cb50cc003426380b26182090c121000d097ec1f8006841b0834003415f82be001a12ed405000d096eaa7800684a7435c003424bae5e001a11dd21b000d08e69c38006846b246400342299f6a001a113c459000d089667380068443497c003421ba4d6001a10cd749000d085ea518006842b0164aeb421392fe001a107d291000d082e96b80068413016438a420780b236b2102c0591b6101ae03580068403016485941fd80b2378a0fdc059218907e602c8fc483ef01647f041f580b2413a0f9c059202907be18d800683d70c8c00341e980b2130a0f3c0590989079602c84be83c7016417b41e1863e001a0edc0592091073602c82b483930164159406180c2001a0dbc059056d06ce02c907e8363016481b40c7818e001a061c0c3000d03160628006835f082400341ab83ee001a0d4c1fd000d067610080068333016477b406d80da001a0cacae316e601dc594411780b2045a0c3c2d92d2a022a0c2d02f20de44141538f4683074b2c003418180b23c720bdc007017e041cb8780c282cf001cbb198cd0cd9059600391eb041a58ca09fc5db2d861752045c059011504ce1ee8690825f016408b8c23184a2f94619412d80b2045cbf08c310ce630b2010c021000d04761cc8c4e8223001c03584c081e7001c24081b3018d0306060800681e3143c77e40e580b2412a068c00723660312050d2bd000d01fe02c84532cf6115203dc00705ca47bc0ef92530186031c002804f05f201ea034c00705ca52f4433889f10d222d44a888610992026429191370dfa026c14188a30c82192c45e858d090e128a031c839000d0166031807f00b2303c034407f800e018c03f832b065a0e6c09f806903f237f49c381491fd2001c031807f01420cac196839b027e01a40fc8dfd270e0f6425a800700d207e4186979d018e5fa4499407f80c601fc050c001069e01a203fc00700c6503403f8195250901fe003807f00c60cac196839b027e01a40fc8dfd270e12d405080e504ae077c068871302390346003806900c607e402c8bfb261a001c034806303f204b40008059281a0014078891f01e61a8406881b121d90346291890301a24b2481240f380d2027c0cc40f180d2018c0968001013e06ac93a816481cb001c03180e504824c92072c06300d207e403f805917f60392050c06900c607e403f805917f6027c0ed80e480ff001c1958063065a0e6c09f8001025a01a40fc8dfd270e50340028035013e01640b38133068e5fa40c68507014e5e04433807f22ce02840d5856b02c90286034809f025e06ba03fc007281a0014034803501e624ac874406380d2018c389834900c64e44870905b000e01fc98690da80ff001ca06800500d251e4430809900b240742c5971d0305018e03f806321c2439c0038069281a0014050947920b5028602c886722ce416cb55901c80c7001c986800700d2503400280632ba2016483190fb204e03c41b3407f800e01a402c940d0142018c27d852d023601fa050c059203a001c034940d000a00d482d90e703020284430890302f6438c0888183825a43920bdc007281a165410792712ada18641c6843b0a0e06dc10141338c4e070ca67411d800e0c34bbd41118a461f443069714812f2c0404b8adc81e701a487795d121fd03c62c587a70c1e1da2034c007061a001c078813f02f61c4c096832b065a00041cd940d000a0314a518025003a01a40f180f303060d5c0578187035204749c391a902b20784b93811105d207344d6813302fa07240f381e90f4e18240ce413384b2115c2948627077604cc3028cd881e7001c06394a30e2603c409f812d06560cb4000839b281a12d411f938701e606a20c1c00706ba0b640f2811d800e078ca5180f102f61c4c096940d000a07ac12c817d023a48fc0e68183000e503400280f102f61c4c0968001030e1ea40c2411d800e503400280f102f61c4ca51812d0002061c37b81e703d21e9c08e864516dd07ae003940d000a03c40bd8713025a00040c3862703ce07a43d38185830a04720f4c0f102f61c4c09680010355078e00380c7294603140788001027e04b40bd87130fc60cac196839b281a0014122823d048603cc0d4938707ba3ed40999285171e079c38798450fda04720d4c1e91ad904fe41a8006825b0d6c003411d9e6202947a740f1800e4c34003812d073603c408e81e30cda0b8409f412d800e04740f1813f025a06a402c940d1dd207ac79c41e38652001a09fc1a91e89047608e81a91e8504b60d4811d01e249c47a1411d800e03c40d4839b00b250342ee813f00da55e44bf86870256553c888865b2ffe04b49c885312b96181c2c28f45000e528c17c8059281a148c08e8ef31e6a1be404e84c92ea104b60038059027e01b4abc81a901e2) (q (ReplayFast.packedGroup 6 0x8640df806102a2012406180af03520afc161803101be0eda054c8890f9a534a037c01b220501b605484c9033a01b4077812900de06fc10c80c105be613c08786a10dfa151489b93350f8e2524baa8066821f3fdc49c90d281df1934037c19d000242847868587037e086406089291fb6403cc2790a30316242c843406d81520674020806f04e201b4030919510ca23bc077864d212e374c99c8007125103be138806105ca03ba037c0a9033a0b9403781df0186018432280ef8a064ef2037c0a9033a0b94020806f17de029c430912901de193480793691fb503be02080a9033a0b940378bef014e21a44a891e7077e05c49ab84fb1fee5414077406f81520674087818f00de1934807406f815206940c784c905ca026400080a32056369480c858700de0a5c816410f815206741728041014e2194477916f021e13ec407419d835a0184061827103e602ac0ef935103ee06fc087812909f60a1c0c783be815302a40ce8129018208640d68001213e440488190290a465b7a0cec0a9027704ec0d6410f8096051c00240a982a2006c0f5910281070d0491d82f9009e031203ec1e1033a031a01ec129000206b4586803d00fa020a01ec001007a57bc1e0903e814702a429880a9014652a4397872307420e5c1d2837306e2186431287e123ba079c0878061041e09f4c0498110b9e078c0ee410f872e0e8405480a3295218940f3872323ba186419683a506e20ddc6328db71c56123c09c85cf0b96043c5e38d92841f018402483e28147090c0be8ccd01520914051820f09f637e470b803b12d6136c09488f10a62459c30382410b7637ac2c581b91b4109061b98b6706e22d841fd840716ea2e64126883105e9083e054852e81470914121806107c600cc024804b0146083c0948e171b6e0dac70e420f80c2030c1f18245048633340548241047e14cc044820e848b0c0c122806100960f8a122c303048605f46668397074a0dc41bb824518ca043402681291bf20f046e742458606090c0df81c1072e0e8c0db832d0252373c16e82a303c62c82121cccd065a02a41d1839706e20bfc14d81bf305e042c00e804b0262030c0db8245048614cc41284fb05fa083c18285b330522cb2182cd65127e3752107c32d01522e541078b2a853733341cb83a506e20c0c57e829b00e6038c6c94303ad6637e214dc06107c60bfc138804905350bfe1cb83a506ee0dc4666810f02a60bfc6c980e30dea5acc0cb8e0081c72d840718ae485ff0e5c1d2837706e23334087815315fa2bd4b598d8e821f042c0878c65009507be03581ef01890bf61968d550102372217dc273097208e217bc111036d06ee37281ba85eb0e5c1d081e685e306b45948ae305461d62177c2ad15be2cbc32287f685db140486d42e98c56152429642c7a50a0b1c2a442e780c2052c01042c7a9520a5410842c587ba319215ccb0d0331047e1ce8125023e0a16142808c8543054417c8949129a241447782a10252105c86d986b03d64392150c953116e1c1c0a882f9009202349ac82d905ca02bc0944299876e1b7c1044295842e084c37186df024509be6408c850fd6321a12dcb2b172214a43168b95095a083e19d8b7483db008c12d41c98f764a52038c00100e23bea0c0c1e301162bc2094cf0d1e5a06040948f4503d60544281942682a30184062412983021c1c16f8f2d008e03c46af8d632efe2fc42a284fb05c222ea016c061009600b406240f19e5a04a407885310dee14b40c08d5f058a45bc32282290a92196c47980c3018a097c09182b312a207ac0f7869f0a320b0c166969722e61afc10482e30f423c9437f970c825303c429680231e6e018406282f91e5a07ac0f68f4481e303c410d86190c4a03cc07881290a52083a094cf2d04de0b1c79b40f18c323d0c3128f470c4e3bf47a2829503923b640948eeb0ebe1a7c7a28f470fa2181c150829901e2054457642999e8a148c3e881810e06018406180c503be0be436c895b125e17ac2b7825b02ce3cdc7968d4705310a867a38f450fa2060438182a0839318947a386191e863d143e881810e060a5431386071e5a357c6b1802503923cdc15c806100960b840188529098e345215cc4ff05710b86030804b0186031416dc091182e00120e4c35900c50556011806280e701cc0aa415180e605420dbc0730391023e03981b6800b023c002409181220012046c08d0009025604a8004829b05340024143828600120a5c14b000902260448004810f021c0024147828e0012024c0490009012e025800480c3018400240eb8dfa03aa0eec44f080504e63f3813880bb5c2402e4115822a0772001c2ed00050b5e42881ac85ab48740d640db81b606b201cc5a90071009606b8024817b02f43a141338ed604ca169c37503590b4628a81ac81ff03fc10042cf8e0e246a163d53103590b1608b89408577045c8a642b7a56206b2047c061011d02460308090811b0184046425384a6384215ac001051d0ace03684f88563094c6fa42ab84a6383a0ccc19905be3bd20e7c3d303cd00e610085dd007106b60ac81b30402192403981b7039e06ca091c06d09f20f945e640d5835a1abc3a04025804a035413e40bd817a048a154c5ef0bee103c06342998cbe3392007c0b5001d0a5e291943c843700140f5821a84a32de45bd867316fd042631a915e80cf) (ReplayFast.packedGroup 6 0x2f60f482790372301a059c01f031a3cbc77381911e4101de00f87c880b302cc5a9805916821fe43f787fb0fea2d345a88b49169e4c44b30852900ed01660598b5300b21f9c0c580ef07aa0f5c03b8b4f0fe21fcc5a68529169102ce3f380a180ba03ca03bcae116422d0c03b809480bb02f415487db0a6210ec37285fb018d01663f3800100b203cc5a940598f9e017400f806d000201645a787f51682091c1358b0f168e1794871405980b22d342948b430fce15b48be8b210d1e2d2a02cc7eb0fe21fe402c40278142009c11d4087835605cc138407b816608ea038c01f00020452032c0352bc1017e22181e880bb2d245a987f30ff61fb402ccb4f168258345a840518c8e421201bc70d006d01163a593fa803f007c014c1ad055a023c2ce401f8052000407880450096007c125803b1a2e018406181df008f04a480e857b21c501160148045011a044401d8201250a13eca5486f70c4e099c078800102524074871807b01d63fa2022c02900c2030c0d4803b04024a1427d94a90dee097c0a8862704ce0f8c0788001029a051c11e8045008e04d40108e071b22355c03d8d9e808f1c9c3ab972908490116014814700c2030c206823d029a01140a894a90002097c0dd862707c620fc2ed82090e4e0a02022c02900c2030c31394a9034a0114aed823d0bb5011601494a902a202341ed95a48073191468b4033969200cc57040298e6600a2019c231168100a6023853100c208ec10480c303de054405180d300720f242ca9245016a097416182cd0052052c20683cf00be09dc2274029808e14b401c83c90d5a019401484fb01a601140198d16807300a4023853100c208ec10480d30072166c235875f252e014402c91990212174a028c1510ebe0b34a0082cb0b364a5c023852d00460a3c29880610476082406181ef01462e2404380dd00a1016604580448073011c014806104be030c06997d702b200e4022cae717422d2c116823103c62c0c21f8b7880730184061804704be5f5c0ac802901a6345c01c854b15ce2e84116937b025100ce0198ae7045a2e8201cc0470a62018411d852d04fa034c68b802301a2056431d83b1041213ec051813f02fa00ce9ed81288053011c2988061047614b401180d102a20be406180d31b7200a4019828f00720564278804503320ae417581b0808b028c1048db900a218ec022813e80a32fe43af88c9039101160ef900303a609dc2e9858500b2067c831403980c2011c06981511b7200a4019825f01860094c2d97d703960772019c5310476082412f80c303de028c2d485dd07924ffc05a803904ba0b0c16687bf076a0142014c0d3008e018411d8db90a62082412f80c303de054405185a9005217741e480b50072097403886ad05860b341da8b0d00ca13c4022402980c208ec06a80470a5a008c0b2853101a213ec061815101a60564081803300960224014820103b606c410381f5040a0172014c4f10412077c37b82b9005213c4413952303965dbc83581e3021e0412014c2b92fc2078c161846b076e400c2a585850b8e01645f086a118da00a443b903c8207011c29880610a5a008c06880a302a207bc0ac863b04be030c06e82cb0ebe5f5c0e595a501190376018842d0a8205a408181ca81a70124a1780af00c2054406182c3057e0f2403fc43104f9011e312861900c201fc13e82790186072c11d8155008e079c03080c30c32097c11d862502a214a40b38781027210dc08482cb0862022462d407f808e06f43128061047602f40a8859b0ebe0b0c166948900fe14a4069801f163a05e404581e904f6173c13740d380c208ec02381510ebe0b0c166807f0a5250040f781550b364a5c33782cb02fe186412f80c30c4a028c01880dd01a602342b680ef0831034eb46900d2f9e0f645c4813901a6316a03fd401291205fc2cd806104be030c31280bd03c201fc2e78179003e00146538090808f06f4030823b0c4a1864092875f0d3e439c0f380472149079e104852e808f011c13482df09f64bda092d10900c2097c061823b04fa5f5c0e5812503ba439c0f386a12215079e264902f1ff24e0c88541dd80960a120dec62503ba41ba03fc07f011607a45ed407f837a01fa0f0c56d201a025202cc0591e010776030823b02aa418c312820902aa059c05e861920d6345483641c380960232075c1470096070c075808c839f140c17641c7807604a49df903e834b209cb03419d85260ffa0c5c27303cd05c6051825f2d2e030a077c273039d00ee01d821b01dd043e64885df193d03c6024924881df01b4942803b29520824108806104be13ec31380a303de037c07880ef04720bec0a68259011619140be83be81df389cbcf865681d70a0c12c407d8096051c046403b80da00ec060818a807700ec036928509f652a437b80eb2a8a0b645f8806d01d65514924801d018a0b04313918f038e613c0878159000201f40b881ad033a1f9c32282ad01de30ec6218bdf18c210143e9419d80da0824a5440eb835a01b494284fb0252509c85181ad232a21a44a8806d250a13ec17295190a96218404c800100fa05c40f7803b29521bdc31384c901461a84075970b0b0a1e84b8e88a32ebe5da429190d12746094cc01823922120e7425c83610a7d062e163800882e30354579821e821f0e241e783ca81df0bdc1ec92d881bf)))) (q (q (ReplayFast.packedGroup 6 0x4c094804d003e001c06f806d05d2439a026c01f000e004c036804d0c56439a026c01f000e004c10981a900ca06fc2b38217043201b41008001090614c42968295004607440ac82ad011e013409187210e5a522c16180b1184e30ac0e2823d023a1d1c1c88bc9025a04bc0d283fc8027007c0728013010a021c094984d05e6003c0ce80af2a2607bc00e900304fa030c1ce81df036e028404e907101523f3a04ec01f013a164405280a92082511483940a59f8651147e840a1803e027482e8fc92076417c830858b0d424da415182df0a46224c5058908810f416c0728085013e140c0e34085a0b602140a8808709f601040728b0d063207ac8364087a07e021402084c901ca2c3404c815100c2028c32681eb010e479c05091371292254cb90886b014e0ea40af8dbb05c23f3a050c0a31b7e0b847e84087803e006c8394085802601f60948077809255c2009c0e500ee414c03e826520b6004c043801f000e0214be19074810f001c83c861f20ed021630396e9129e459c2e69003016a41aa009d06d003e13242919069207e161cb8d82a30026044a03ec07d000e41ba03ec0770a62007c829870d00fa021482e82d120e5021682987b1022e023c0ac868480fb1c343d0807d003e4174052907280fb0b4c82d4077a0a60b8c03b809f03c605642788b4a80ef007c0308077003608ec839407780c2030c0ef81510252012405780ad00c601ac01682c302fa400c0658025076e162c0b085f1112214c44a884f1138101ae00f8049015a075c031c0610186054402480af015a0b0c02cc16d076d01362be82b2800f007c003805900d60b643f38063015e02c400e8049009a030c0d6800f017a01dc0dc816b121a0b7c13d8b810f4e102c8444077803e1f9c003805900d60b6403180b1015e0074061804d001e02f406281d7039601dc2e4844f059a0fbc1db96790b4d01de00f8063000e0b64057804d001e0074061805900d61f9c05880bd01420a2a038c01f041205d2035c01f00da345c032c01f00da613c07f405f89f607f41704059803e016400382d90fce07bc03180af01620074024804d00be1f24061825f035a003ca8981df2fae072c0db806520060b7c81d904101523f0a032c1ad091e0bc2031c129050e001a02ec01f003607ea02cc01f000e1f9c03680590252080400382dd211d016616c80b1038a01da01ec18b01de0f5404a4007803e01643f3803d000201b402e8007087e093403b90e321c202dc863400780ba00f402c8007003e09cc036820100021f9c1798221015a079438b80f3048e01241eb8077211e0a8c39d8c56800f007c003856700ba00f40368dfd00c6181457e801f00da3b5479780a301ee068c138817f1e4201ac24f4063803e00f403690e1003e00f4000806d000e438c7f485870c121e9c8b54007803e017402c87e704e609d401e806d040206fc03187092afa0194003842704fe01c43b5876d1c0a355c6cf818f0d2501c62558273014607bc11c4007837e021400380b30301019600f81bf04e6120c036820102fa10fc11f8717018e01f417c80650251018e139824d048e093c05f80c280bb017401e80010fce03cc145801f007a00043f380f300ba01b4100807100c615b404384bd166e0cec5c040878fce018c00080f3097a20143f58b8280c71c7439087e7000203cc2b680870f020f7404a8063039e2e345c787ef16e5021e00f80010452031413885a7053101c63f3877880bb1f9cb03801f0fce00f4000805903fe1f2421a808700ba054400f89bf0586118a02ec01f007a1f9c02c805d03fe1f2421a808705e601b44df86f700021e8410084630d3e1b0c4a9886b232a04a202ec7e7000203c4209403d803e01643f380d3007a0bcc3e480d10fce017403880b5041a038c0d6828b058a037425e856d01d60cec4028b3681bb0a2c0d687e70a5215b406e848f0329038e030810501850376294811b0a6a1f9c2b681ad171a2e3c3f782ad188d01c617987e700e1034600f82f30fce18b4079807180ee038a01ec05903c6034c02c807101ba0344081803d025203a40d6403d807a416a081c709035903ae3f38b810fd601745c140d18fce01740a881eb0fce034403080c301d604142a340d180960342075c0610186012c3f3844b088e03ac08181058be21e3c0a841038fce082419940eb803e1d343be8d1081bb01c406e801f0fce18b410180e30e9a1df48dc91db089610d41ce810b017e09f4c4b856481bb1f9c079407181ba1f9c0758071086601ec3a140eb81ba1f9c079801f041603f407540f1ab061aec06340eb803e159c57c8afd04c6123c37a40dd803e159c3f380dd0896111c075862d0bba082c03380fd15ea2be458596610fea2c1a075c01f0fce03ac13186f5091e080c57c8b770efa08b457140eb803e159c5cd8b750ff62e4206ec01f0fce037431680e381c62e0c5c087ed16ed038e0718bc3100e2ea2071c7ef0ff62e9a06ec01f00e2082c07e8b0b15f21fbc58440d380b21f9c10a827303d2062c077827508820f5c1ea80a101a6037400f87e70c5a070c0d6814f051a0a8c9a9903e81bb007c2b387e70c5a1a4c14688d526a61bd40718fcc81a7007c3f380590142062c1eb81e9088208541058c4d01a6003c07e40d38fce016407781e90882062c1eb83d50142070c08b814e81a31e041ee83db0119) (ReplayFast.packedGroup 6 0x57bc9ee401d835a2cd419d8bb8802b066c02f880e801b001c00f800900020874134827b309a00347a390e7220a429435a886511de001c873826911fe028c17084fb277d00360038e2e8017007c8704009803a04a40048001004e00d4005800d28ee219442d82bb21b5003600f82b721b9002e00f8009006a045c000802704021214243848d043a007408080151fd637fc70181372426219442d887b00f2003400580530eb60abc022805a802b007c0008009004e087400e8101006a51dc432887b005e37ec00a402facce363200ac01f004e080417280090e0e0b5417c822503be045c01a800128ee219442d802f09c6087400e8101002a1bcc0008485091a01540c44015800e0b9438382d5022e00d4000947710ca216c0178867113e21a442688b510d6218404c8485091a026c3508015034e02e43d687a50c7e024c461891d04c225b4266858901765c8445186d300e9009e00e80010012009c28780da804f04ec004401d803e0004004821d001e06b424381ef00220bcca8980af003a097c06181cb2fae06dc0ac82ee802306b40478159055a2cbc32280508013000410e800900ee01aa004c01f0012004430282e504c5004600f80090ace345c0ac86451725002600f80330ace0044030815105f2097c00480010906009c0f588450dee056401b8b9301925c9c3bd85a2806f007c0ac8605006e078c02187331741010e00f85af04c60564000822f014e21a445a834100862c1c5d7844b019216c45df4043803e098c03785b10d1a057201bc1590e662d2a013c01f006e0484000821d02a60f3c008806104be030cbeb815b014605445c48c170262181c019856703be07ac0218b9716c22d1400382c103c60fe45b3804708b6009c1f04047803e2cac000821d04b61a5c5c24043803e18142a1806e806f001c00f80330ace004403080c303be0544000821d006e075407e827d15ba2bc457e8b0718e604ac16081e30c0a098cb0d8aff03d62bdc1fc848512da04f403788cd054e0f8201bc01f000e056c01985670022054400081eb006e0b0c16680d5168a2b845a78b3f16a6098cb0d845b0f16121cb04896c806f000401b804315c208ac5784043803e00dc0f7815103d605fc01985670022018406180090146120c15f81e30086008c29485810cda05641db80d5119218ec0b7883d00621edc04482228087054404a852f105a56941e6972c806f018402c80c28067007c03080c302a200240518001043a120c2e48037008600cc16181e3008e20a4b96805903a9011e00f8151001201840618001043a028c01b85c9008600cc1618483008e075407e8096808f07bc0a881eb0ed6018406180a3046a0f6c3bb8159012a008c336863b273e0eda021c01f001201840618001043a028c0a881ef03d617243b585670022022c0218829104e14cc011828f0cda0564093863b039623243db4043803e022c000821d09065cb40c381d48067007c2b38001043a120c59e8b4504c6121c57080330456039c4148af12fba3f9201bd7990265009e99588e8802f1ef43b04011803e01840af80ec8013000413d8009002201f2009c01f000e0512008c01f000e002400184c9000209a413d80111dbe3fec00782f322123f7c060858705be19347fe899d052d004600f80090022003c0944011800e00041348009026e09ec10e812905e602bca8981ef003a09f41ce8121036e2b8419a98248013001c00080092212027c00880610186057c0ef8067003e001c10e81848023001c001800104d2002400894e910ca21ec42d819b00821214243848d00ce155409b801300b60cd4a1f4013800e09a4a74886510f6216c0cd80412cce15548f381370086016c0bb800b019a1d2403c837f053e22e471688c28023007c00391048013007c0038003000209a40088ffb1c6638dc0c98009221a006c350813728d601a487e4009803e001c7fd819303d600240a84011800e53d47fc4009800e007c13494bd10ca21ec42d8ffb215204dc021876709ae0202001c00721cd00060098001003e001c03690e68003007c026809f002601b4004801119aa005c00f806d013e080400081c121c2431c87187070006078c01390e4802f007c03082710186077c03680468023007c009800900c201b4315848304b2053406181a902a2028c6fe81828013004c0268483002e002408b801f0c5609640a48131014601b403981a9006a08048ca886510b601e40278057018a0ac40c14009803e004c000806d090618ac00b80650146013403981df02fa0704100921310d22544430912900f6002480f90c90b22058c20094ff006e43aa004c01f002601b4241862b002e0194026817d03820804909886912a2027c00890172dd200248114011803e004c000806d090618ac00b80650146013403981df02fa070410082e5242621a44a88861225201ec8f6801121ca00de009804d002e0704241862b00ca027c01b407b803e0804874902121a24c7cb7483df00f643ba039c0010426095c12a80c70292050407a82b501f609b458a90e280cb06ac4154017803e004c315804d00da120c03981ab002e095c1b2806480e7007c009806d009a027c241862b01ee019412b81df003e01b410082e5013e011e000804680cb004c026921310ca216c01a813100ca08f4061804f022e01e2032c121022e2bbc1ec8072809b)) (q (ReplayFast.packedGroup 5 0x340248064801b13ec00180070032003416e841711ea21ac033d5430005019602c805b03d6000c01d80af041201c416187550a6101860ef805a80bf0be402c405d80ae097a02dc05701850166014815080af00a40304055a2ea007200fc01f00dd014e05182da80a3028c170400180020942007c01f001d013e00f86f48037007c00d4007800e09a200cc0070031013600f95ee808f007c0ea4045800208da021c0071e0500e600f81fa806f001c00f910c806b007c0038e388063001c7e9402f800e3b7a015c001046500960008342803b000419e4017800e429200ac0071b8100460008af8801b001c7a34009800e35c2000c001043a028c004800d0022018402580c3003a121c100805f002a5704060811f00ba09f493686f72e7e06ca00ac001043a002400680170022007424380a30402012c03081fd005600c40128129258a01740458014805700ac00480110096005c01381c3006a00bc0834035803e0024008802b004e070c0a882910002087400b801d00c2030c12f804b03b205ac0bf91a9021a078c8c5849d07f900ce015817b005f4f1c9e040278096050c173401d803e0024008804b00c2000410e80170186246c006801d0e1a009c0f1802f004a00c40a882cb006601640ec40338002005c008821d0012003400e870d004e078c00f808b02b22d2c57892ef03360322017c01f043a177409481af044e0b9449e40279236012c25b80af02aa0b64016802501ea0a2427d8733218e434c150976a803b0024008804b001a000410e801d24da02bc012802c803b005c16781e301162d32008c001002e06b42438010802f007c0048001309a005c0d6808f055a007437b8159165e5c9c064947910d2219445a885b00720d0404182f9042e073a00ec017011e120c0d6833105ae0ab40068027003a19e40f88b3104921baa013c017011e00bc0138483000206b419882ad043a0b045938033019e04841624033802e00bc0138001035a121400480e1090608ac412844508962c942b98b36805f06b419a83391665009e67081ac802f018406180090096054400680a3090607bc0ac80270e361ef41c3972d005e00ac07c842d0eee005a017c04b00c200c401682c9089d009e00f800d02b205440f580610012012c0518001043a009c1ce839f02960e1417081c31a22008c15e81b50c7609f430f804b02a2018405181190e6e03640ab842e804f05640a881eb03de01840618009009661340518171039a1dfc0f6808d01225d8c34880271626007c00081291c3607f471383011c3d009e00f81ef0146018406181510012012c0e6808d0d22024427d984d0002087497681291bfa) (q (ReplayFast.packedGroup 4 0x13c0fc8fc30a8a07ac7e840038006004402b8029001a0174007804b0c36035c01380210386531c019400980160034000819b20b5001e0308001001a003c00482010026438c847905b0c16001c20440138016002602f80010012004ca5e8869116a007434a80248027002401480570026006c11d8038802700040148041014e219447780ab036607f4b3483bf03ee13ec028401182fe000a007c0b500050036001805704e1000e02f800102b2002439980030402002c847901d0e0e00fc152818f272900261438000800700040148003007601341df84fb09fa0aac02880471605000e04f800180b2000c02b80290012187c0948049015a02bc060800f0a5a0afc0f7815900460eac0b381c3050607341ed8000801304a402c802900b6015c02480af057e037c031807e800f470402240058052007c02b823a8007005c02c802900ae07ac00a80030076003401e8019000a012c0038043005e004c0cb815f008e0042003c029000a012c00a800705ba00240988095053a017c003805500cd0056014801b006d002600382dd000600ec00497cb00610026030806703364704015400580b2016c014805f00c2000c01d800700a602440028015001200d414e813105ba066c00e88b3005500660148077009201ac05680af000a03d4016400d8052) (ReplayFast.packedGroup 1 0x1001a001c0be8005033600246dc8002801300040068059000e00140d0819b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33966 : (runProg 6 (evenMask 217) (s33966,get4 s33966 0) p33966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h52 h54 h72 h82 h85 h98 h102 h103 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3277,Z7296,(R u1 Z3 1)⟩,⟨Z758,Z4220,Z758,Z758⟩,⟨Z1504,Z5172,Z1504,Z1504⟩,⟨(R Z2432 u103 103),(R Z6546 u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩⟩,⟨⟨(R Z166 u8 8),Z3433,(R Z7506 u82 82),(R Z166 u8 8)⟩,⟨(R u27 Z941 27),Z4556,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),Z5460,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2656 52),(R (R Z6772 u44 44) u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z499,Z3663,(R (R Z7818 u44 44) u108 108),Z499⟩,⟨Z1158,(R (R Z4761 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u52 Z1828 52),Z5853,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2866 52),Z6944,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z673,Z3875,Z673,Z673⟩,⟨Z1330,(R (R Z4857 u8 8) u72 72),Z1330,Z1330⟩,⟨(R Z2221 u108 108),Z6162,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7077,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3297,(R Z7357 u98 98),(R u65 Z22 65)⟩,⟨Z780,Z4304,Z780,Z780⟩,⟨Z1525,Z5299,Z1525,Z1525⟩,⟨(R u104 Z2470 104),(R (R Z6645 u44 44) u108 108),(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3473,(R (R (R Z7547 u44 44) u82 82) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨(R u52 Z999 52),Z4620,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1636,Z5500,Z1636,Z1636⟩,⟨(R u54 (R u37 Z2703 37) 54),(R Z6805 u82 82),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R u91 Z546 91),Z3743,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1189 85),(R (R Z4784 u8 8) u72 72),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1971 37),Z5958,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2933 121),(R Z6982 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z689,(R (R Z3996 u8 8) u72 72),Z689,Z689⟩,⟨(R u91 Z1383 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),(R (R Z6266 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3158,(R (R (R Z7130 u44 44) u98 98) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3314,(R Z7405 u82 82),(R u1 Z42 1)⟩,⟨Z807,Z4412,Z807,Z807⟩,⟨Z1541,Z5354,Z1541,Z1541⟩,⟨(R u54 Z2547 54),Z6714,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨Z343,Z3570,(R (R Z7672 u44 44) u108 108),Z343⟩,⟨(R u85 Z1070 85),Z4680,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1655,Z5677,Z1655,Z1655⟩,⟨(R u54 (R Z2776 u38 38) 54),Z6872,(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩⟩,⟨⟨Z592,Z3774,Z592,Z592⟩,⟨(R Z1224 u8 8),(R (R Z4802 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2100 121),Z6030,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),(R (R Z7016 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z709,(R (R Z4048 u8 8) u72 72),Z709,Z709⟩,⟨(R u27 Z1400 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),Z6348,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3203,Z7182,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,(R Z7451 u98 98),(R u65 Z115 65)⟩,⟨(R Z852 u21 21),Z4484,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1560 27),Z5407,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2601 52),(R (R Z6741 u44 44) u108 108),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨Z459,Z3614,(R (R (R Z7748 u44 44) u98 98) u108 108),Z459⟩,⟨Z1109,(R (R Z4736 u8 8) u72 72),Z1109,Z1109⟩,⟨(R Z1737 u38 38),Z5776,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2837,Z6917,Z2837,Z2837⟩⟩,⟨⟨Z640,Z3825,Z640,Z640⟩,⟨(R Z1250 u72 72),(R (R Z4829 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2150,(R (R Z6075 u44 44) u108 108),Z2150,Z2150⟩,⟨Z2998,(R (R Z7046 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z726,Z4124,Z726,Z726⟩,⟨(R Z1468 u21 21),Z5083,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2389,(R (R Z6466 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3260,(R (R Z7231 u44 44) u108 108),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3281,(R Z7309 u82 82),(R u1 Z7 1)⟩,⟨Z765,Z4252,Z765,Z765⟩,⟨Z1508,Z5178,Z1508,Z1508⟩,⟨Z2438,(R Z6562 u98 98),Z2438,Z2438⟩⟩,⟨⟨Z183,Z3441,(R Z7516 u82 82),Z183⟩,⟨(R u91 Z964 91),Z4572,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,Z5467,Z1621,Z1621⟩,⟨(R u52 Z2660 52),Z6778,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z507,Z3670,(R (R Z7826 u44 44) u108 108),Z507⟩,⟨(R u85 Z1175 85),(R (R Z4766 u8 8) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1879 37),Z5857,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u54 Z2874 54),(R (R Z6949 u82 82) u98 98),(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨Z677,Z3881,Z677,Z677⟩,⟨(R Z1354 u82 82),(R (R Z4862 u8 8) u72 72),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u37 Z2281 37),Z6186,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),(R (R Z7085 u82 82) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3302,(R (R Z7377 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z787,Z4328,Z787,Z787⟩,⟨Z1529,Z5320,Z1529,Z1529⟩,⟨Z2477,(R (R Z6649 u44 44) u108 108),Z2477,Z2477⟩⟩,⟨⟨Z290,Z3495,(R Z7556 u82 82),Z290⟩,⟨(R u52 Z1005 52),Z4640,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1643,Z5507,Z1643,Z1643⟩,⟨(R u101 Z2740 101),Z6827,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3749,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1199,(R (R Z4788 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u104 Z2054 104),(R Z5974 u82 82),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2938 121),Z6990,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z695,(R (R Z4012 u8 8) u72 72),Z695,Z695⟩,⟨(R u91 Z1388 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z6292,Z2329,Z2329⟩,⟨(R u54 Z3173 54),(R (R Z7152 u44 44) u108 108),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,Z7425,(R u65 Z62 65)⟩,⟨Z815,Z4432,Z815,Z815⟩,⟨Z1545,Z5367,Z1545,Z1545⟩,⟨(R u52 Z2557 52),Z6720,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3578,(R Z7691 u98 98),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1079 85),Z4696,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5734,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2806,Z6883,Z2806,Z2806⟩⟩,⟨⟨Z603,Z3810,Z603,Z603⟩,⟨Z1228,(R (R Z4806 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2112,Z6042,Z2112,Z2112⟩,⟨(R u57 Z2955 57),Z7022,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z713,Z4076,Z713,Z713⟩,⟨(R u27 Z1404 27),Z4937,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,(R (R Z6362 u82 82) u98 98),Z2365,Z2365⟩,⟨(R Z3208 u118 118),(R Z7192 u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3378,(R (R Z7468 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z885,Z4504,Z885,Z885⟩,⟨(R u27 Z1570 27),Z5411,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2642 u116 116),Z6752,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z478,Z3620,(R Z7754 u98 98),Z478⟩,⟨(R u54 Z1113 54),(R (R Z4747 u8 8) u72 72),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1787,Z5796,Z1787,Z1787⟩,⟨Z2847,Z6923,Z2847,Z2847⟩⟩,⟨⟨Z645,Z3840,Z645,Z645⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4842 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6084,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7054 u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z733,Z4156,Z733,Z733⟩,⟨(R u85 Z1475 85),Z5099,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2406,Z6498,Z2406,Z2406⟩,⟨Z3265,(R (R (R Z7250 u44 44) u98 98) u108 108),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3285,(R Z7318 u82 82),(R u1 Z12 1)⟩,⟨Z771,Z4272,Z771,Z771⟩,⟨Z1512,Z5190,Z1512,Z1512⟩,⟨(R Z2458 u44 44),Z6584,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R Z190 u72 72),Z3447,(R (R Z7525 u82 82) u98 98),(R Z190 u72 72)⟩,⟨(R u91 Z973 91),Z4588,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1627,Z5482,Z1627,Z1627⟩,⟨(R u52 Z2664 52),(R (R Z6786 u44 44) u108 108),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z511,Z3710,Z511,Z511⟩,⟨Z1180,(R (R Z4773 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1885 37),Z5862,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u104 Z2895 104),(R Z6954 u82 82),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z681,Z3890,Z681,Z681⟩,⟨(R Z1358 u82 82),(R (R Z4869 u8 8) u72 72),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u37 Z2291 37),(R Z6196 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),(R Z7094 u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3306,Z7383,(R (R u65 Z34 65) u69 69)⟩,⟨Z796,Z4348,Z796,Z796⟩,⟨Z1533,Z5324,Z1533,Z1533⟩,⟨Z2511,Z6656,Z2511,Z2511⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3546,(R (R Z7636 u44 44) u108 108),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1032,Z4656,Z1032,Z1032⟩,⟨Z1647,Z5599,Z1647,Z1647⟩,⟨(R u54 Z2755 54),Z6837,(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,⟨Z1208,(R (R Z4794 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5988,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2942 121),(R Z6996 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z701,(R (R Z4024 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1392 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,Z6303,Z2341,Z2341⟩,⟨(R u54 Z3178 54),Z7162,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,(R Z7434 u98 98),(R u1 Z89 1)⟩,⟨(R Z824 u72 72),Z4452,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1549,Z5379,Z1549,Z1549⟩,⟨(R (R (R Z2589 u82 82) u116 116) u118 118),Z6730,(R (R (R Z2589 u82 82) u116 116) u118 118),(R (R (R Z2589 u82 82) u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z417 1),Z3593,(R (R Z7713 u44 44) u108 108),(R u1 Z417 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4712,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5748,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2824,Z6902,Z2824,Z2824⟩⟩,⟨⟨(R Z613 u108 108),Z3816,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1234,(R (R Z4811 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2126,Z6054,Z2126,Z2126⟩,⟨(R u121 Z2975 121),Z7030,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z717,Z4092,Z717,Z717⟩,⟨(R u91 Z1424 91),Z5066,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2374,(R (R (R Z6375 u44 44) u82 82) u108 108),Z2374,Z2374⟩,⟨Z3219,Z7200,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3385,Z7474,(R u65 Z130 65)⟩,⟨Z901,Z4524,Z901,Z901⟩,⟨(R u91 Z1584 91),Z5431,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2648 52),(R (R Z6757 u44 44) u108 108),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z484,Z3637,(R Z7762 u98 98),Z484⟩,⟨(R u85 Z1124 85),(R (R Z4753 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1811,Z5838,Z1811,Z1811⟩,⟨(R Z2856 u103 103),Z6930,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z660,Z3860,Z660,Z660⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4848 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2193 u44 44),Z6100,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7061 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z747,Z4172,Z747,Z747⟩,⟨Z1483,Z5132,Z1483,Z1483⟩,⟨Z2412,Z6526,Z2412,Z2412⟩,⟨Z3269,Z7259,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3293,(R (R Z7346 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z775,Z4288,Z775,Z775⟩,⟨Z1518,Z5202,Z1518,Z1518⟩,⟨(R u104 Z2463 104),(R (R Z6631 u44 44) u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3465,(R Z7533 u82 82),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z982 91),Z4604,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1631,Z5495,Z1631,Z1631⟩,⟨(R u52 Z2670 52),(R (R Z6796 u82 82) u98 98),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3718,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1184,(R (R Z4778 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1901 101),Z5870,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2929 57),(R Z6972 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z685,(R (R Z3984 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1379 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),(R Z6240 u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3144 121),(R Z7118 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3310,(R Z7400 u82 82),(R u1 Z38 1)⟩,⟨(R Z802 u8 8),Z4380,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1537,Z5341,Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z6672,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z322 u8 8),Z3563,(R (R Z7653 u44 44) u108 108),(R Z322 u8 8)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4669,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1651,Z5642,Z1651,Z1651⟩,⟨(R u54 Z2764 54),(R (R Z6863 u44 44) u108 108),(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨Z579,Z3762,Z579,Z579⟩,⟨Z1216,(R (R Z4798 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u57 Z2074 57),Z6022,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2946,Z7003,Z2946,Z2946⟩⟩,⟨⟨Z705,(R (R Z4036 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1396 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2350 u38 38),(R (R Z6324 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3194,Z7177,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,(R Z7444 u98 98),(R u1 Z99 1)⟩,⟨(R Z829 u72 72),Z4468,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118),(R Z6734 u82 82),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3602,Z7721,(R u65 Z441 65)⟩,⟨Z1095,Z4728,Z1095,Z1095⟩,⟨(R Z1733 u38 38),Z5755,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2830,(R (R Z6910 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R Z617 u108 108),Z3821,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1242,(R (R Z4822 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2137,Z6066,Z2137,Z2137⟩,⟨(R u121 Z2979 121),(R Z7039 u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z721,Z4108,Z721,Z721⟩,⟨(R u91 Z1428 91),Z5076,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2380 u102 102),(R Z6382 u82 82),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3245,(R (R Z7205 u82 82) u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3403,Z7488,(R Z162 u8 8)⟩,⟨Z908,Z4540,Z908,Z908⟩,⟨(R u91 Z1591 91),Z5443,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2652 52),Z6763,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z492,Z3644,(R (R Z7780 u44 44) u108 108),Z492⟩,⟨Z1148,(R (R Z4757 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z1817 u103 103),Z5847,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u54 (R u52 Z2860 52) 54),Z6935,(R u54 (R u52 Z2860 52) 54),(R u54 (R u52 Z2860 52) 54)⟩⟩,⟨⟨(R Z669 u69 69),Z3866,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1307,(R (R Z4853 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2214,(R (R Z6141 u44 44) u108 108),Z2214,Z2214⟩,⟨(R (R Z3099 u108 108) u116 116),Z7070,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z753,Z4188,Z753,Z753⟩,⟨Z1500,Z5154,Z1500,Z1500⟩,⟨Z2421,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2421,Z2421⟩,⟨Z3273,(R (R Z7277 u44 44) u108 108),Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3278,(R (R Z7300 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z759,Z4232,Z759,Z759⟩,⟨Z1505,Z5175,Z1505,Z1505⟩,⟨(R Z2433 u103 103),(R Z6547 u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R Z167 u8 8),Z3434,(R Z7510 u82 82),(R Z167 u8 8)⟩,⟨(R u27 Z945 27),Z4560,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,Z5461,Z1606,Z1606⟩,⟨(R u52 Z2657 52),Z6773,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z501,Z3665,(R (R Z7821 u44 44) u108 108),Z501⟩,⟨Z1167,(R (R Z4762 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u52 Z1834 52),Z5854,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2868,Z6945,Z2868,Z2868⟩⟩,⟨⟨Z674,Z3876,Z674,Z674⟩,⟨Z1331,(R (R Z4858 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2222,Z6168,Z2222,Z2222⟩,⟨Z3105,Z7081,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3299,(R Z7360 u98 98),(R u65 Z23 65)⟩,⟨Z781,Z4308,Z781,Z781⟩,⟨Z1526,Z5314,Z1526,Z1526⟩,⟨Z2471,(R (R Z6646 u44 44) u108 108),Z2471,Z2471⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3479,(R (R (R Z7550 u44 44) u82 82) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨Z1001,Z4628,Z1001,Z1001⟩,⟨Z1640,Z5504,Z1640,Z1640⟩,⟨(R u54 (R u37 Z2706 37) 54),(R (R Z6822 u44 44) u108 108),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u91 Z548 91),Z3745,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1190 85),(R (R Z4785 u8 8) u72 72),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1972 37),Z5962,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2934 121),Z6983,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z690,(R (R Z4000 u8 8) u72 72),Z690,Z690⟩,⟨(R u91 Z1384 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R (R Z6267 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u54 Z3160 54),(R Z7135 u98 98),(R u54 Z3160 54),(R u54 Z3160 54)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3315,(R Z7409 u82 82),(R u1 Z43 1)⟩,⟨Z809,Z4416,Z809,Z809⟩,⟨Z1542,Z5357,Z1542,Z1542⟩,⟨(R u54 Z2548 54),Z6715,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3572,Z7673,(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1072 85),Z4684,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1656,Z5693,Z1656,Z1656⟩,⟨(R u54 (R Z2777 u38 38) 54),Z6873,(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩⟩,⟨⟨Z593,Z3793,Z593,Z593⟩,⟨(R Z1225 u8 8),(R (R Z4803 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2102 121),Z6032,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2952 57),(R (R Z7017 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z710,Z4052,Z710,Z710⟩,⟨(R u27 Z1401 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,(R Z6354 u82 82),Z2358,Z2358⟩,⟨(R Z3205 u118 118),(R Z7188 u82 82),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,(R (R Z7454 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4488,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1564 27),Z5408,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,Z6746,Z2632,Z2632⟩⟩,⟨⟨Z471,Z3615,(R (R (R Z7749 u44 44) u98 98) u108 108),Z471⟩,⟨(R u54 Z1110 54),(R (R Z4740 u8 8) u72 72),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨Z2839,(R Z6918 u82 82),Z2839,Z2839⟩⟩,⟨⟨Z642,Z3833,Z642,Z642⟩,⟨(R Z1251 u72 72),(R (R Z4836 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2162,(R (R Z6076 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7048,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,⟨(R Z1469 u21 21),Z5085,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2392,(R (R Z6468 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3262,(R Z7238 u98 98),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3282,(R (R Z7310 u82 82) u98 98),(R u1 Z9 1)⟩,⟨Z766,Z4255,Z766,Z766⟩,⟨Z1509,Z5180,Z1509,Z1509⟩,⟨Z2439,(R Z6564 u98 98),Z2439,Z2439⟩⟩,⟨⟨Z187,Z3443,(R Z7520 u82 82),Z187⟩,⟨(R u91 Z967 91),Z4576,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,Z5469,Z1622,Z1622⟩,⟨(R u52 Z2661 52),(R Z6779 u82 82),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z508,Z3706,(R (R Z7832 u44 44) u108 108),Z508⟩,⟨(R u85 Z1176 85),(R (R Z4767 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1880 37),Z5858,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2877 52),(R Z6950 u82 82),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z678,Z3882,Z678,Z678⟩,⟨(R Z1355 u82 82),(R (R Z4863 u8 8) u72 72),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2285 37),Z6190,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3303,(R (R Z7378 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z789,Z4336,Z789,Z789⟩,⟨Z1530,Z5321,Z1530,Z1530⟩,⟨(R u104 Z2481 104),(R (R Z6650 u44 44) u108 108),(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3496,(R Z7559 u82 82),(R (R Z294 u69 69) u72 72)⟩,⟨(R u52 Z1007 52),Z4648,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1644,Z5508,Z1644,Z1644⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6829 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3750,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1201,(R (R Z4790 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5982,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u121 Z2939 121),(R Z6992 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z698,(R (R Z4016 u8 8) u72 72),Z698,Z698⟩,⟨(R u91 Z1389 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2330,(R Z6294 u82 82),Z2330,Z2330⟩,⟨Z3174,(R (R Z7153 u44 44) u108 108),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,(R (R Z7427 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z816,Z4436,Z816,Z816⟩,⟨Z1546,Z5371,Z1546,Z1546⟩,⟨(R u54 Z2558 54),(R (R Z6724 u44 44) u108 108),(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨Z406,Z3579,(R Z7696 u98 98),Z406⟩,⟨(R u85 Z1081 85),Z4700,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5735,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2811,Z6889,Z2811,Z2811⟩⟩,⟨⟨Z605,Z3811,Z605,Z605⟩,⟨Z1229,(R (R Z4807 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2117,Z6044,Z2117,Z2117⟩,⟨(R u57 Z2956 57),Z7025,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z714,Z4080,Z714,Z714⟩,⟨(R u91 Z1421 91),Z4980,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,(R Z6366 u82 82),Z2367,Z2367⟩,⟨(R Z3209 u118 118),(R (R Z7195 u44 44) u108 108),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,(R (R Z7469 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z894,Z4512,Z894,Z894⟩,⟨(R u27 Z1571 27),Z5412,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2644 u116 116),Z6753,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z480,Z3632,(R Z7757 u98 98),Z480⟩,⟨(R u54 Z1114 54),(R (R Z4749 u8 8) u72 72),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1788,Z5798,Z1788,Z1788⟩,⟨Z2850,(R (R Z6925 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z647,Z3854,Z647,Z647⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4843 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u98 98),Z6094,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7056,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z735,Z4160,Z735,Z735⟩,⟨Z1476,Z5100,Z1476,Z1476⟩,⟨Z2407,(R (R Z6506 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3266,(R Z7251 u98 98),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3288,(R Z7319 u82 82),(R u1 Z13 1)⟩,⟨Z772,Z4276,Z772,Z772⟩,⟨Z1513,Z5191,Z1513,Z1513⟩,⟨(R Z2459 u40 40),Z6594,(R Z2459 u40 40),(R Z2459 u40 40)⟩⟩,⟨⟨Z191,Z3449,(R (R Z7526 u82 82) u98 98),Z191⟩,⟨(R u91 Z977 91),Z4592,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1628,Z5488,Z1628,Z1628⟩,⟨(R u52 Z2665 52),Z6792,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z512,Z3713,Z512,Z512⟩,⟨Z1181,(R (R Z4775 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R u37 Z1888 37) u38 38),Z5863,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u104 Z2905 104),(R Z6957 u82 82),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z682,(R (R Z3976 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1363 27),(R (R Z4870 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2299,(R (R Z6206 u44 44) u108 108),Z2299,Z2299⟩,⟨(R u121 Z3138 121),(R Z7108 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z35,Z3307,Z7387,Z35⟩,⟨(R Z798 u8 8),Z4356,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,Z5326,Z1534,Z1534⟩,⟨(R u121 Z2516 121),Z6669,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3548,(R (R (R Z7645 u44 44) u98 98) u108 108),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1036 u82 82),Z4660,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1648,Z5606,Z1648,Z1648⟩,⟨(R u54 Z2757 54),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨Z567,Z3757,Z567,Z567⟩,⟨Z1210,(R (R Z4795 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R Z5990 u98 98),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2943 121),(R Z6999 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z702,(R (R Z4028 u8 8) u72 72),Z702,Z702⟩,⟨(R u91 Z1393 91),(R (R Z4893 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z6304,Z2342,Z2342⟩,⟨Z3181,Z7172,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3339,(R (R Z7437 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R Z825 u72 72),Z4456,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1550,Z5384,Z1550,Z1550⟩,⟨(R (R (R (R Z2590 u82 82) u98 98) u116 116) u118 118),Z6731,(R (R (R (R Z2590 u82 82) u98 98) u116 116) u118 118),(R (R (R (R Z2590 u82 82) u98 98) u116 116) u118 118)⟩⟩,⟨⟨Z429,Z3595,(R (R Z7716 u44 44) u108 108),Z429⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4716,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5749,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2825,Z6906,Z2825,Z2825⟩⟩,⟨⟨(R Z614 u108 108),Z3817,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1236,(R (R Z4812 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2134,Z6058,Z2134,Z2134⟩,⟨(R u121 Z2976 121),Z7036,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z718,Z4096,Z718,Z718⟩,⟨(R u91 Z1425 91),Z5067,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2376 u102 102),(R (R (R Z6376 u44 44) u82 82) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3233,Z7201,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z141,Z3386,Z7477,Z141⟩,⟨Z904,Z4528,Z904,Z904⟩,⟨(R u91 Z1585 91),Z5432,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2649 52),Z6758,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z485,Z3639,(R Z7768 u98 98),Z485⟩,⟨(R u85 Z1129 85),(R (R Z4754 u8 8) u72 72),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1812 u103 103),Z5840,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2857 u103 103),Z6931,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z665 u69 69),Z3861,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4849 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2195 u44 44),(R Z6114 u82 82),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3052,Z7063,Z3052,Z3052⟩⟩,⟨⟨Z749,Z4176,Z749,Z749⟩,⟨(R u85 Z1487 85),Z5135,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2414,(R Z6534 u98 98),Z2414,Z2414⟩,⟨Z3270,(R (R Z7272 u44 44) u108 108),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3294,Z7347,(R u1 Z18 1)⟩,⟨Z776,Z4292,Z776,Z776⟩,⟨Z1519,Z5220,Z1519,Z1519⟩,⟨Z2464,(R (R Z6632 u44 44) u108 108),Z2464,Z2464⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3469,(R Z7534 u82 82),(R u37 (R u1 Z207 1) 37)⟩,⟨Z985,Z4608,Z985,Z985⟩,⟨Z1632,Z5496,Z1632,Z1632⟩,⟨(R u52 Z2672 52),(R (R (R Z6799 u44 44) u82 82) u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3722,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1186 85),(R (R Z4781 u8 8) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5871,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2930 121),Z6973,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z686,(R (R Z3988 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1380 91),(R (R Z4875 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z6246,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3149 121),(R (R Z7121 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3311,(R (R Z7401 u82 82) u98 98),(R u1 Z39 1)⟩,⟨(R Z803 u8 8),Z4392,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1538,Z5346,Z1538,Z1538⟩,⟨Z2537,Z6684,Z2537,Z2537⟩⟩,⟨⟨(R Z323 u8 8),Z3564,(R (R Z7667 u44 44) u108 108),(R Z323 u8 8)⟩,⟨(R Z1040 u116 116),Z4671,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1652,Z5661,Z1652,Z1652⟩,⟨(R u54 Z2768 54),(R (R Z6864 u44 44) u108 108),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R Z588 u44 44),Z3763,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1219,(R (R Z4799 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2086,Z6024,Z2086,Z2086⟩,⟨(R u57 Z2947 57),Z7004,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,(R (R Z4040 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1397 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),Z6332,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3196,(R Z7178 u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3353,(R (R (R Z7446 u44 44) u98 98) u108 108),(R u1 Z101 1)⟩,⟨Z830,Z4472,Z830,Z830⟩,⟨(R u27 Z1554 27),Z5404,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,Z6736,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z443 65),Z3603,(R (R (R Z7734 u44 44) u98 98) u108 108),(R u65 Z443 65)⟩,⟨Z1106,Z4732,Z1106,Z1106⟩,⟨(R Z1734 u38 38),Z5771,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2833,Z6911,Z2833,Z2833⟩⟩,⟨⟨Z618,Z3822,Z618,Z618⟩,⟨Z1245,(R (R Z4824 u8 8) u72 72),Z1245,Z1245⟩,⟨(R Z2138 u44 44),Z6068,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2980 121),Z7041,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z722,Z4112,Z722,Z722⟩,⟨(R u91 Z1429 91),Z5077,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2381 u102 102),(R Z6394 u82 82),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3257,(R (R (R Z7208 u44 44) u82 82) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3415,(R Z7501 u82 82),(R Z163 u8 8)⟩,⟨Z909,Z4544,Z909,Z909⟩,⟨(R u91 Z1592 91),Z5448,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2653 52),(R Z6765 u82 82),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z496,Z3645,(R (R Z7781 u44 44) u108 108),Z496⟩,⟨Z1154,(R (R Z4758 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1818,Z5849,Z1818,Z1818⟩,⟨(R u54 Z2861 54),(R Z6936 u98 98),(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨(R Z670 u69 69),Z3868,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1318,(R (R Z4854 u8 8) u72 72),Z1318,Z1318⟩,⟨(R Z2217 u108 108),(R (R Z6142 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3100 u116 116),Z7071,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z754,Z4196,Z754,Z754⟩,⟨Z1501,Z5159,Z1501,Z1501⟩,⟨Z2424,(R (R (R Z6543 u44 44) u98 98) u108 108),Z2424,Z2424⟩,⟨Z3274,Z7282,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3279,Z7301,(R u1 Z5 1)⟩,⟨Z761,Z4240,Z761,Z761⟩,⟨Z1506,Z5176,Z1506,Z1506⟩,⟨(R Z2434 u103 103),(R Z6548 u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩⟩,⟨⟨Z176,Z3437,(R (R Z7512 u82 82) u98 98),Z176⟩,⟨(R u27 Z947 27),Z4564,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1614,Z5462,Z1614,Z1614⟩,⟨(R u52 Z2658 52),Z6774,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z504,Z3666,(R (R Z7822 u44 44) u108 108),Z504⟩,⟨(R Z1169 u21 21),(R (R Z4764 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u104 Z1851 104),Z5855,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u54 (R u52 Z2870 52) 54),(R Z6947 u82 82),(R u54 (R u52 Z2870 52) 54),(R u54 (R u52 Z2870 52) 54)⟩⟩,⟨⟨Z675,Z3879,Z675,Z675⟩,⟨Z1345,(R (R Z4859 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2276,(R Z6178 u82 82),Z2276,Z2276⟩,⟨(R u57 Z3106 57),(R Z7083 u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3300,(R Z7361 u98 98),(R u65 Z25 65)⟩,⟨Z783,Z4312,Z783,Z783⟩,⟨Z1527,Z5316,Z1527,Z1527⟩,⟨(R u104 Z2475 104),(R (R Z6647 u44 44) u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3489,(R (R (R Z7551 u44 44) u82 82) u108 108),(R (R Z271 u8 8) u38 38)⟩,⟨(R u52 Z1002 52),Z4632,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1641,Z5505,Z1641,Z1641⟩,⟨(R u54 (R u37 Z2708 37) 54),Z6823,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R u91 Z550 91),Z3746,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1193,(R (R Z4786 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u37 Z1973 37),Z5964,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2935 121),(R (R Z6985 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z691,(R (R Z4004 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1385 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R (R Z6268 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u54 Z3166 54),(R Z7136 u98 98),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3316,(R Z7410 u82 82),(R u1 Z44 1)⟩,⟨Z810,Z4424,Z810,Z810⟩,⟨Z1543,Z5361,Z1543,Z1543⟩,⟨(R u54 (R u52 Z2553 52) 54),(R Z6717 u82 82),(R u54 (R u52 Z2553 52) 54),(R u54 (R u52 Z2553 52) 54)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3574,Z7676,(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1073 85),Z4688,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1657,Z5700,Z1657,Z1657⟩,⟨(R u54 (R Z2778 u38 38) 54),Z6876,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z596,Z3794,Z596,Z596⟩,⟨(R Z1226 u8 8),(R (R Z4804 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u121 Z2106 121),Z6038,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R (R Z7020 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z711,Z4068,Z711,Z711⟩,⟨(R u27 Z1402 27),Z4904,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2359,(R Z6358 u82 82),Z2359,Z2359⟩,⟨(R Z3206 u118 118),Z7190,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,Z7455,(R u65 Z117 65)⟩,⟨(R u65 Z872 65),Z4492,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1565 27),Z5409,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,Z6748,Z2639,Z2639⟩⟩,⟨⟨Z472,Z3616,(R (R (R Z7752 u44 44) u98 98) u108 108),Z472⟩,⟨(R u54 Z1111 54),(R (R Z4742 u8 8) u72 72),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1773,Z5782,Z1773,Z1773⟩,⟨Z2841,Z6921,Z2841,Z2841⟩⟩,⟨⟨Z643,Z3835,Z643,Z643⟩,⟨(R Z1252 u72 72),(R (R Z4838 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6078,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7051,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z729,Z4148,Z729,Z729⟩,⟨Z1470,Z5086,Z1470,Z1470⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,⟨Z3263,(R (R Z7241 u44 44) u108 108),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3283,(R Z7311 u82 82),(R u1 Z10 1)⟩,⟨Z768,Z4256,Z768,Z768⟩,⟨Z1510,Z5181,Z1510,Z1510⟩,⟨Z2445,(R (R Z6574 u44 44) u108 108),Z2445,Z2445⟩⟩,⟨⟨(R Z188 u72 72),Z3445,(R (R Z7522 u82 82) u98 98),(R Z188 u72 72)⟩,⟨(R u91 Z970 91),Z4580,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1623,Z5470,Z1623,Z1623⟩,⟨(R u52 Z2662 52),Z6781,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z509,Z3707,Z7842,Z509⟩,⟨(R u85 Z1177 85),(R (R Z4768 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1881 37),Z5860,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u104 Z2893 104),(R (R (R Z6952 u44 44) u82 82) u108 108),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z679,Z3886,Z679,Z679⟩,⟨Z1356,(R (R Z4866 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u37 Z2287 37),(R Z6193 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3132 121),(R Z7089 u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3304,(R (R Z7381 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z790,Z4340,Z790,Z790⟩,⟨Z1531,Z5322,Z1531,Z1531⟩,⟨(R Z2484 u108 108),(R (R Z6651 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3539,(R Z7566 u82 82),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u52 Z1008 52),Z4652,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1645,Z5587,Z1645,Z1645⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6832 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3752,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1202,(R (R Z4792 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5984,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2940 121),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z699,(R (R Z4020 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1390 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2332,Z6301,Z2332,Z2332⟩,⟨(R u54 Z3175 54),(R (R Z7156 u44 44) u108 108),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3326,Z7428,(R u65 Z66 65)⟩,⟨Z819,Z4444,Z819,Z819⟩,⟨Z1547,Z5376,Z1547,Z1547⟩,⟨(R u54 Z2560 54),Z6726,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R u1 Z408 1),Z3589,(R (R Z7698 u44 44) u108 108),(R u1 Z408 1)⟩,⟨(R u85 Z1083 85),Z4704,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5737,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2813,(R (R Z6894 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨Z608,Z3813,Z608,Z608⟩,⟨Z1231,(R (R Z4809 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2122,(R Z6046 u82 82),Z2122,Z2122⟩,⟨(R u121 Z2973 121),Z7026,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z715,Z4084,Z715,Z715⟩,⟨(R u91 Z1422 91),Z5003,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2368,(R (R (R Z6373 u44 44) u82 82) u108 108),Z2368,Z2368⟩,⟨(R Z3210 u118 118),Z7196,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,(R (R Z7472 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z896,Z4516,Z896,Z896⟩,⟨(R u27 Z1572 27),Z5415,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2645 u116 116),(R Z6754 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z481,Z3633,(R Z7758 u98 98),Z481⟩,⟨(R u54 Z1115 54),(R (R Z4750 u8 8) u72 72),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1791,Z5803,Z1791,Z1791⟩,⟨(R Z2853 u103 103),Z6926,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z648,Z3858,Z648,Z648⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4846 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6096,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7057,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z738,Z4164,Z738,Z738⟩,⟨(R u85 Z1481 85),Z5116,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2409,Z6510,Z2409,Z2409⟩,⟨Z3267,(R Z7256 u98 98),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3291,(R (R Z7336 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z773,Z4280,Z773,Z773⟩,⟨Z1515,Z5192,Z1515,Z1515⟩,⟨(R (R Z2460 u40 40) u44 44),(R (R Z6629 u44 44) u108 108),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩⟩,⟨⟨(R Z192 u72 72),Z3456,(R (R Z7530 u82 82) u98 98),(R Z192 u72 72)⟩,⟨(R u91 Z979 91),Z4596,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1629,Z5489,Z1629,Z1629⟩,⟨(R u52 Z2666 52),(R Z6794 u82 82),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3715,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1182,(R (R Z4776 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1898 101),Z5865,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2907 u116 116) u118 118),(R Z6958 u82 82),(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨Z683,(R (R Z3979 u8 8) u72 72),Z683,Z683⟩,⟨(R u27 Z1377 27),(R (R Z4872 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),Z6226,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3142 121),(R (R Z7111 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3308,Z7397,(R u1 Z36 1)⟩,⟨(R Z799 u8 8),Z4360,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z5334,Z1535,Z1535⟩,⟨(R u121 Z2519 121),Z6670,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z300,Z3550,(R Z7646 u98 98),Z300⟩,⟨(R (R Z1037 u82 82) u116 116),Z4664,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1649,Z5632,Z1649,Z1649⟩,⟨(R u54 Z2758 54),(R Z6842 u98 98),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z570,Z3758,Z570,Z570⟩,⟨Z1212,(R (R Z4796 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u57 Z2067 57),(R (R Z6004 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R Z7000 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z703,(R (R Z4032 u8 8) u72 72),Z703,Z703⟩,⟨Z1394,(R (R Z4894 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2345,(R Z6310 u98 98),Z2345,Z2345⟩,⟨Z3187,Z7173,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3341,Z7438,(R u1 Z91 1)⟩,⟨(R Z827 u72 72),Z4460,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1551,Z5397,Z1551,Z1551⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),Z6732,(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3596,(R (R Z7717 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4720,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5750,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2827,(R Z6907 u98 98),Z2827,Z2827⟩⟩,⟨⟨(R Z615 u108 108),Z3818,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1238,(R (R Z4815 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2135,(R Z6062 u98 98),Z2135,Z2135⟩,⟨(R u121 Z2977 121),Z7037,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z719,Z4100,Z719,Z719⟩,⟨(R u91 Z1426 91),Z5072,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2377 u102 102),(R Z6378 u82 82),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3234,(R Z7203 u82 82),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z150,Z3388,Z7478,Z150⟩,⟨Z905,Z4532,Z905,Z905⟩,⟨(R u91 Z1586 91),Z5437,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2650 52),Z6759,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z486,Z3641,(R (R Z7776 u44 44) u108 108),Z486⟩,⟨Z1135,(R (R Z4755 u8 8) u72 72),Z1135,Z1135⟩,⟨(R Z1813 u103 103),Z5841,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2858 u103 103),(R Z6932 u82 82),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z666 u69 69),Z3863,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4850 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,Z6122,Z2207,Z2207⟩,⟨(R Z3075 u44 44),Z7067,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z751,Z4180,Z751,Z751⟩,⟨(R u85 Z1493 85),Z5139,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2415,(R Z6536 u98 98),Z2415,Z2415⟩,⟨Z3271,(R (R Z7273 u44 44) u108 108),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3295,(R (R (R Z7355 u44 44) u98 98) u108 108),(R u65 Z19 65)⟩,⟨Z777,Z4296,Z777,Z777⟩,⟨Z1520,Z5282,Z1520,Z1520⟩,⟨Z2465,(R (R Z6634 u44 44) u108 108),Z2465,Z2465⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3470,(R Z7537 u82 82),(R u37 (R u1 Z212 1) 37)⟩,⟨Z989,Z4612,Z989,Z989⟩,⟨Z1634,Z5497,Z1634,Z1634⟩,⟨(R u52 Z2673 52),(R Z6800 u82 82),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3739,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1187 85),(R (R Z4782 u8 8) u72 72),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1969 37),Z5954,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2931 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z687,(R (R Z3989 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1381 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),(R Z6254 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3150 121),Z7126,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3312,(R Z7402 u82 82),(R u1 Z40 1)⟩,⟨Z804,Z4396,Z804,Z804⟩,⟨Z1539,Z5350,Z1539,Z1539⟩,⟨Z2541,Z6686,Z2541,Z2541⟩⟩,⟨⟨(R Z324 u8 8),Z3566,(R (R Z7668 u44 44) u108 108),(R Z324 u8 8)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4672,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1653,Z5674,Z1653,Z1653⟩,⟨(R u54 Z2771 54),(R (R Z6867 u44 44) u108 108),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R Z589 u44 44),Z3764,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1222 u8 8),(R (R Z4800 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2093 121),Z6026,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),Z7007,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z707,(R (R Z4043 u8 8) u72 72),Z707,Z707⟩,⟨(R u27 Z1398 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),Z6342,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3197,Z7179,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,(R Z7447 u98 98),(R u1 Z103 1)⟩,⟨(R u1 Z833 1),Z4476,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1558 27),Z5405,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2595 52),Z6737,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3604,(R Z7735 u98 98),(R u65 Z450 65)⟩,⟨Z1107,(R (R Z4733 u8 8) u72 72),Z1107,Z1107⟩,⟨(R Z1735 u38 38),Z5774,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2834,Z6915,Z2834,Z2834⟩⟩,⟨⟨Z621,Z3823,Z621,Z621⟩,⟨(R Z1248 u72 72),(R (R Z4826 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2140 u44 44),(R (R Z6073 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2981 121),Z7042,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z723,Z4116,Z723,Z723⟩,⟨(R u91 Z1430 91),Z5078,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,(R Z6398 u82 82),Z2382,Z2382⟩,⟨Z3258,(R Z7209 u82 82),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3417,(R (R Z7502 u82 82) u98 98),(R Z164 u8 8)⟩,⟨Z936,Z4548,Z936,Z936⟩,⟨(R u91 Z1596 91),Z5451,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2654 52),Z6768,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z497,Z3649,Z7786,Z497⟩,⟨Z1155,(R (R Z4759 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u52 Z1821 52),Z5851,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u54 Z2863 54),(R (R Z6939 u44 44) u108 108),(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z671,Z3873,Z671,Z671⟩,⟨Z1324,(R (R Z4855 u8 8) u72 72),Z1324,Z1324⟩,⟨(R Z2219 u108 108),(R (R Z6143 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3101 u108 108),(R Z7072 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z755,Z4204,Z755,Z755⟩,⟨Z1502,Z5165,Z1502,Z1502⟩,⟨(R Z2429 u103 103),(R (R (R Z6544 u44 44) u98 98) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3275,Z7292,Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3280,Z7305,(R u1 Z6 1)⟩,⟨Z764,Z4244,Z764,Z764⟩,⟨Z1507,Z5177,Z1507,Z1507⟩,⟨Z2435,(R Z6552 u98 98),Z2435,Z2435⟩⟩,⟨⟨Z182,Z3439,(R (R (R Z7515 u44 44) u82 82) u108 108),Z182⟩,⟨(R u27 Z954 27),Z4568,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,Z5463,Z1620,Z1620⟩,⟨(R u52 Z2659 52),Z6777,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z506,Z3668,(R (R Z7825 u44 44) u108 108),Z506⟩,⟨(R Z1174 u21 21),(R (R Z4765 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5856,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u54 (R u52 Z2872 52) 54),(R Z6948 u82 82),(R u54 (R u52 Z2872 52) 54),(R u54 (R u52 Z2872 52) 54)⟩⟩,⟨⟨Z676,Z3880,Z676,Z676⟩,⟨Z1352,(R (R Z4861 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u37 Z2278 37),(R Z6180 u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3111 57),(R Z7084 u82 82),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3301,(R (R Z7363 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z784,Z4320,Z784,Z784⟩,⟨Z1528,Z5318,Z1528,Z1528⟩,⟨(R u104 Z2476 104),(R (R Z6648 u44 44) u108 108),(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R Z272 u38 38),Z3491,(R Z7555 u82 82),(R Z272 u38 38)⟩,⟨(R u52 Z1004 52),Z4636,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1642,Z5506,Z1642,Z1642⟩,⟨(R u37 Z2714 37),Z6824,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3747,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1194,(R (R Z4787 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u37 Z1974 37),Z5968,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2937 121),Z6986,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z694,(R (R Z4008 u8 8) u72 72),Z694,Z694⟩,⟨(R u91 Z1387 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,Z6290,Z2325,Z2325⟩,⟨(R u54 Z3172 54),(R (R Z7138 u44 44) u108 108),(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R Z7424 u98 98),(R u1 Z45 1)⟩,⟨Z813,Z4428,Z813,Z813⟩,⟨Z1544,Z5363,Z1544,Z1544⟩,⟨(R u54 (R u52 Z2554 52) 54),Z6719,(R u54 (R u52 Z2554 52) 54),(R u54 (R u52 Z2554 52) 54)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3575,(R (R (R Z7690 u44 44) u98 98) u108 108),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1077 85),Z4692,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1658,Z5710,Z1658,Z1658⟩,⟨(R u54 (R Z2779 u38 38) 54),Z6877,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨Z602,Z3799,Z602,Z602⟩,⟨(R Z1227 u8 8),(R (R Z4805 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2109 121),Z6040,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2954 57),(R (R Z7021 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z712,Z4072,Z712,Z712⟩,⟨(R u27 Z1403 27),Z4910,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2362,(R Z6360 u82 82),Z2362,Z2362⟩,⟨Z3207,Z7191,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3376,Z7460,(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4500,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1566 27),Z5410,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2641 u116 116),(R Z6750 u82 82),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z475,Z3619,(R (R (R Z7753 u44 44) u98 98) u108 108),Z475⟩,⟨Z1112,(R (R Z4745 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1786,Z5783,Z1786,Z1786⟩,⟨Z2845,(R Z6922 u98 98),Z2845,Z2845⟩⟩,⟨⟨Z644,Z3837,Z644,Z644⟩,⟨(R Z1253 u72 72),(R (R Z4840 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6082,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7052,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z732,Z4152,Z732,Z732⟩,⟨(R Z1473 u21 21),Z5097,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2404,(R Z6494 u98 98),Z2404,Z2404⟩,⟨Z3264,Z7242,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3284,(R (R (R Z7313 u44 44) u82 82) u108 108),(R u1 Z11 1)⟩,⟨Z770,Z4264,Z770,Z770⟩,⟨Z1511,Z5184,Z1511,Z1511⟩,⟨Z2451,(R (R Z6576 u44 44) u108 108),Z2451,Z2451⟩⟩,⟨⟨(R Z189 u72 72),Z3446,(R (R (R (R Z7524 u44 44) u82 82) u98 98) u108 108),(R Z189 u72 72)⟩,⟨(R u91 Z971 91),Z4584,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1626,Z5475,Z1626,Z1626⟩,⟨(R u52 Z2663 52),(R Z6783 u98 98),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z510,Z3708,Z510,Z510⟩,⟨(R u85 Z1178 85),(R (R Z4769 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1883 37),Z5861,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2894,(R Z6953 u82 82),Z2894,Z2894⟩⟩,⟨⟨Z680,Z3887,Z680,Z680⟩,⟨(R Z1357 u82 82),(R (R Z4867 u8 8) u72 72),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u37 Z2290 37),(R Z6194 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3136 121),(R Z7090 u82 82),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3305,(R (R Z7382 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z793,Z4344,Z793,Z793⟩,⟨Z1532,Z5323,Z1532,Z1532⟩,⟨(R u57 Z2490 57),(R (R Z6652 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3545,(R Z7633 u98 98),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1021,Z4653,Z1021,Z1021⟩,⟨Z1646,Z5596,Z1646,Z1646⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6833,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z560,Z3754,Z560,Z560⟩,⟨Z1206,(R (R Z4793 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5986,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2941 121),(R Z6995 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z700,(R (R Z4023 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1391 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2335,Z6302,Z2335,Z2335⟩,⟨(R u54 Z3176 54),(R (R Z7157 u44 44) u108 108),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨Z88,Z3327,Z7432,Z88⟩,⟨Z822,Z4448,Z822,Z822⟩,⟨Z1548,Z5377,Z1548,Z1548⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),Z6729,(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3591,(R (R Z7712 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4708,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5747,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2815,Z6901,Z2815,Z2815⟩⟩,⟨⟨Z612,Z3814,Z612,Z612⟩,⟨Z1232,(R (R Z4810 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2124,(R Z6048 u82 82),Z2124,Z2124⟩,⟨(R u121 Z2974 121),Z7029,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z716,Z4088,Z716,Z716⟩,⟨(R u91 Z1423 91),Z5065,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2371,(R (R (R Z6374 u44 44) u82 82) u108 108),Z2371,Z2371⟩,⟨Z3211,Z7197,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3384,(R (R Z7473 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z898,Z4520,Z898,Z898⟩,⟨(R u91 Z1580 91),Z5417,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,Z6755,Z2646,Z2646⟩⟩,⟨⟨Z482,Z3635,(R Z7761 u98 98),Z482⟩,⟨(R u85 Z1123 85),(R (R Z4752 u8 8) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1799,Z5805,Z1799,Z1799⟩,⟨(R Z2855 u103 103),Z6927,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z657,Z3859,Z657,Z657⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4847 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,Z6098,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7058 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z739,Z4168,Z739,Z739⟩,⟨(R u85 Z1482 85),Z5121,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2411,Z6512,Z2411,Z2411⟩,⟨Z3268,(R (R Z7258 u44 44) u108 108),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3292,(R Z7343 u98 98),(R u1 Z16 1)⟩,⟨Z774,Z4284,Z774,Z774⟩,⟨Z1516,Z5199,Z1516,Z1516⟩,⟨(R (R Z2461 u40 40) u44 44),(R (R Z6630 u44 44) u108 108),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩⟩,⟨⟨(R Z193 u72 72),Z3460,(R (R (R Z7532 u44 44) u82 82) u108 108),(R Z193 u72 72)⟩,⟨(R u91 Z980 91),Z4600,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1630,Z5494,Z1630,Z1630⟩,⟨(R u52 Z2667 52),(R Z6795 u82 82),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u27 Z520 27),Z3716,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1183,(R (R Z4777 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1899 101),Z5869,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2917 57),Z6971,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z684,(R (R Z3980 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1378 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),(R Z6238 u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3143 121),Z7116,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3309,(R Z7399 u82 82),(R u1 Z37 1)⟩,⟨(R Z801 u8 8),Z4368,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1536,Z5340,Z1536,Z1536⟩,⟨(R u121 Z2525 121),Z6671,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z321 u8 8),Z3551,(R Z7651 u98 98),(R Z321 u8 8)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4668,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1650,Z5640,Z1650,Z1650⟩,⟨(R u54 Z2762 54),(R (R Z6849 u44 44) u108 108),(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z576,Z3760,Z576,Z576⟩,⟨Z1214,(R (R Z4797 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u57 Z2070 57),Z6012,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2945 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z704,(R (R Z4035 u8 8) u72 72),Z704,Z704⟩,⟨(R u27 Z1395 27),(R (R Z4895 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,(R (R Z6322 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3188,(R Z7174 u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,Z7442,(R u1 Z92 1)⟩,⟨(R Z828 u72 72),Z4464,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1552,Z5401,Z1552,Z1552⟩,⟨(R (R (R Z2592 u82 82) u98 98) u118 118),Z6733,(R (R (R Z2592 u82 82) u98 98) u118 118),(R (R (R Z2592 u82 82) u98 98) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3598,Z7718,(R u65 Z437 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4724,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1726,Z5751,Z1726,Z1726⟩,⟨Z2829,Z6908,Z2829,Z2829⟩⟩,⟨⟨(R Z616 u108 108),Z3820,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1240,(R (R Z4821 u8 8) u72 72),Z1240,Z1240⟩,⟨Z2136,(R Z6064 u98 98),Z2136,Z2136⟩,⟨(R u121 Z2978 121),Z7038,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z720,Z4104,Z720,Z720⟩,⟨(R u91 Z1427 91),Z5075,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2379 u102 102),(R Z6380 u82 82),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3240,(R Z7204 u82 82),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z161,Z3390,Z7481,Z161⟩,⟨Z906,Z4536,Z906,Z906⟩,⟨(R u91 Z1590 91),Z5441,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2651 52),Z6762,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z488,Z3642,(R (R Z7777 u44 44) u108 108),Z488⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R Z4756 u8 8) u72 72),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z1814 u103 103),Z5842,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2859,Z6934,Z2859,Z2859⟩⟩,⟨⟨(R Z668 u69 69),Z3864,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4852 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2211,(R Z6130 u98 98),Z2211,Z2211⟩,⟨Z3091,(R Z7068 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z752,Z4184,Z752,Z752⟩,⟨Z1496,Z5152,Z1496,Z1496⟩,⟨Z2418,(R (R (R Z6541 u44 44) u98 98) u108 108),Z2418,Z2418⟩,⟨Z3272,(R (R Z7276 u44 44) u108 108),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3296,(R Z7356 u98 98),(R u65 Z21 65)⟩,⟨Z778,Z4300,Z778,Z778⟩,⟨Z1524,Z5297,Z1524,Z1524⟩,⟨(R u104 Z2469 104),(R (R Z6636 u44 44) u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z247,Z3472,(R (R (R Z7546 u44 44) u82 82) u108 108),Z247⟩,⟨Z995,Z4616,Z995,Z995⟩,⟨Z1635,Z5498,Z1635,Z1635⟩,⟨Z2700,(R Z6804 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z544 91),Z3742,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1188 85),(R (R Z4783 u8 8) u72 72),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1970 37),Z5956,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2932 121),Z6976,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z688,(R (R Z3992 u8 8) u72 72),Z688,Z688⟩,⟨(R u91 Z1382 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),(R Z6256 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3155,(R Z7128 u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3313,(R (R (R Z7404 u44 44) u82 82) u108 108),(R u1 Z41 1)⟩,⟨Z806,Z4408,Z806,Z806⟩,⟨Z1540,Z5352,Z1540,Z1540⟩,⟨(R u54 (R u52 Z2542 52) 54),Z6688,(R u54 (R u52 Z2542 52) 54),(R u54 (R u52 Z2542 52) 54)⟩⟩,⟨⟨Z326,Z3569,(R (R Z7671 u44 44) u108 108),Z326⟩,⟨(R u85 Z1069 85),Z4676,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1654,Z5675,Z1654,Z1654⟩,⟨(R u54 (R Z2774 u38 38) 54),(R (R Z6868 u44 44) u108 108),(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨(R Z590 u44 44),Z3765,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1223,(R (R Z4801 u8 8) u72 72),Z1223,Z1223⟩,⟨(R u121 Z2096 121),Z6028,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),Z7008,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z708,(R (R Z4044 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1399 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),Z6344,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3200,(R (R Z7181 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,(R Z7448 u98 98),(R u1 Z104 1)⟩,⟨(R u1 Z840 1),Z4480,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1559 27),Z5406,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2600 52),(R Z6738 u98 98),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z455,Z3613,(R Z7740 u98 98),Z455⟩,⟨(R u54 Z1108 54),(R (R Z4735 u8 8) u72 72),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1736,Z5775,Z1736,Z1736⟩,⟨Z2836,Z6916,Z2836,Z2836⟩⟩,⟨⟨Z622,Z3824,Z622,Z622⟩,⟨Z1249,(R (R Z4827 u8 8) u72 72),Z1249,Z1249⟩,⟨(R Z2141 u44 44),(R (R Z6074 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2982 121),(R Z7043 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,Z4120,Z724,Z724⟩,⟨Z1447,Z5082,Z1447,Z1447⟩,⟨Z2388,(R Z6454 u98 98),Z2388,Z2388⟩,⟨Z3259,(R Z7214 u82 82),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z165,Z3432,(R (R (R Z7505 u44 44) u82 82) u108 108),Z165⟩,⟨(R u27 Z938 27),Z4552,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1597 91),Z5452,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2655 52),(R Z6769 u98 98),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z498,Z3661,Z7789,Z498⟩,⟨Z1156,(R (R Z4760 u8 8) u72 72),Z1156,Z1156⟩,⟨Z1822,Z5852,Z1822,Z1822⟩,⟨(R u52 Z2864 52),Z6940,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z672,Z3874,Z672,Z672⟩,⟨Z1329,(R (R Z4856 u8 8) u72 72),Z1329,Z1329⟩,⟨(R Z2220 u108 108),(R (R Z6144 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7075 u44 44) u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z757,Z4212,Z757,Z757⟩,⟨Z1503,Z5171,Z1503,Z1503⟩,⟨(R Z2430 u103 103),(R Z6545 u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3276,(R Z7293 u82 82),Z3276,Z3276⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33966 ok33966)
