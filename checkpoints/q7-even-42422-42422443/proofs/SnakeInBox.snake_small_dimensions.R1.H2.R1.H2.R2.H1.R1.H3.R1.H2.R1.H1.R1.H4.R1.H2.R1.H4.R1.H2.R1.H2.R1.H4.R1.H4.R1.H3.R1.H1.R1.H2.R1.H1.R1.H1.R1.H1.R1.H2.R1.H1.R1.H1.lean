import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186634616894) (lf 81365605449740) (lf 57349)) (node (lf 8338730055520019054755) (lf 954846693215076376) (lf 130853293113386) (lf 8338730055520019054755)) (node (lf 4362592287) (lf 123155772080156) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 1144008871808729132) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 110512261111941) (lf 3383707) (lf 15570108428) (lf 110512261111941)) (node (lf 128104447402149) (lf 900812293779554344) (lf 130856782774366) (lf 128104447402149)) (node (lf 119310502125705) (lf 123158187999296) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454227497) (lf 8486529204579442917448) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10671562903) (lf 3473717) (lf 9445777878926756741134) (lf 10671562903)) (node (lf 61026049777679) (lf 1144021519816441908) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571222) (lf 7822176177757792567324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 131407344877742) (lf 135801497583642) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 120957017759892) (lf 3252619) (lf 14764703770) (lf 120957017759892)) (node (lf 1098977826827436180) (lf 1135023667417153620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709890978005) (lf 9150611967044938924060) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549845) (lf 1071984266676387944) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1204363) (lf 2105473) (lf 213004) (lf 1204363)) (node (lf 125906229436579) (lf 756690508633669660) (lf 11811815472) (lf 125906229436579)) (node (lf 17114325151) (lf 94569274638376) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 8412580087702768582708) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3293455) (lf 1044953867785797644) (lf 96217938911367)) (node (lf 1342097980676988962) (lf 878300894926897196) (lf 990910671452045392) (lf 1342097980676988962)) (node (lf 893009) (lf 123159530176596) (lf 893009) (lf 893009)) (node (lf 136904835899593) (lf 1117015860944175200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84628054252200188107210772) (lf 3162439) (lf 765693305882492948) (lf 84628054252200188107210772)) (node (lf 131403384938639) (lf 1144016569262653498) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769429) (lf 9150359765465805717532) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129722695729) (lf 891811143516471332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 122606352326799) (lf 3441023) (lf 999920069864292378) (lf 122606352326799)) (node (lf 3825639465) (lf 123158389456992) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 8265006123018195828766) (lf 69825498701911) (lf 69825498701911)) (node (lf 113643749955258445950943288) (lf 8117233999950018412552) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11074183301) (lf 70926889394241) (lf 1044923081459761164) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 963877533110681628) (lf 8191345257408394657840) (lf 8412526040113757855876)) (node (lf 140750441808032) (lf 105564659515436) (lf 140750441808032) (lf 140750441808032)) (node (lf 1892455) (lf 1008908578629353530) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 3277083) (lf 8117234003248553295886) (lf 46731190542357)) (node (lf 3020251173) (lf 1144008872681259052) (lf 8191345279398627213400) (lf 3020251173)) (node (lf 1744981) (lf 16643981424) (lf 1744981) (lf 1744981)) (node (lf 16040943787) (lf 1112511162878771208) (lf 16040943787) (lf 16040943787))) (node (node (lf 972861642219094152) (lf 3490135) (lf 972858889278717972) (lf 972861642219094152)) (node (lf 62126769446953) (lf 1116998270033264704) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930391) (lf 8412553052910864777244) (lf 136904298930391) (lf 136904298930391)) (node (lf 111830139851395718072385586) (lf 1466448) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 35736342732825) (lf 11678081070) (lf 127554087092256) (lf 35736342732825)) (node (lf 1126004372998078634) (lf 126456924340326) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1144037465621479582) (lf 8265096200508301541416) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 8523833403) (lf 108860778528776) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13356032135) (lf 141304224555201) (lf 999892582073188364) (lf 13356032135)) (node (lf 26940786663461) (lf 864777999202385950) (lf 14764703824) (lf 26940786663461)) (node (lf 963880284776317062) (lf 102266661453876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076843046387410583718) (lf 1135012667536048192) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516071190661) (lf 3457321) (lf 792711605111881742) (lf 99516071190661)) (node (lf 130304007577771) (lf 900818890849321012) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098999269653364884) (lf 8265105198911463276568) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135037413930598572) (lf 135804450734092) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 51129237069845) (lf 3359079) (lf 999887084514967578) (lf 51129237069845)) (node (lf 434227) (lf 1117002668079775816) (lf 434227) (lf 434227)) (node (lf 8265118743802991411352) (lf 8265096193911231774748) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2007157) (lf 127555362160720) (lf 2007157) (lf 2007157))) (node (node (lf 123708011454621) (lf 15301959780) (lf 129753378816036) (lf 123708011454621)) (node (lf 8389140533) (lf 1144052856904466556) (lf 8389140533) (lf 8389140533)) (node (lf 53332555735073) (lf 7084387488397454164012) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224768237) (lf 8191345235418162102280) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 286727) (lf 141304358985919) (lf 9932275724) (lf 286727)) (node (lf 55528894308389) (lf 1008913529116033048) (lf 972870983906623530) (lf 55528894308389)) (node (lf 4228243487) (lf 136349911810076) (lf 4228243487) (lf 4228243487)) (node (lf 141302345441441) (lf 864786793483468846) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 900812293645844612) (lf 3260681) (lf 108857020432396) (lf 900812293645844612)) (node (lf 97318121808009) (lf 1008898684836642856) (lf 140753058660456) (lf 97318121808009)) (node (lf 118760746303624) (lf 136352327729216) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642313) (lf 9150620998433449492552) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14429642899) (lf 3522871) (lf 990873288056193044) (lf 14429642899)) (node (lf 97318524510351) (lf 900827140340645946) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777753) (lf 756690506821730332) (lf 1777753) (lf 1777753)) (node (lf 62129856946281) (lf 12013142042) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 3449251) (lf 15972810778) (lf 1302559)) (node (lf 93696104730989123072213014) (lf 1008923977362178134) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 9150620974244193681436) (lf 121510733455517) (lf 121510733455517)) (node (lf 16443416757) (lf 74768535617544) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597587) (lf 70927023841345) (lf 120952453283852) (lf 1597587)) (node (lf 99517145063557) (lf 783712106397941788) (lf 127555160834096) (lf 99517145063557)) (node (lf 8657575985) (lf 109962437656616) (lf 8657575985) (lf 8657575985)) (node (lf 13134604257418583777316) (lf 1008905280094470196) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 95668115988618) (lf 3227925) (lf 1071977664975962124) (lf 95668115988618)) (node (lf 102816082665643) (lf 878307491996762156) (lf 999920069864292432) (lf 102816082665643)) (node (lf 892941) (lf 125358687682646) (lf 892941) (lf 892941)) (node (lf 1117020816129425608) (lf 1035953266137808996) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 88520954929301) (lf 3293511) (lf 8560081965106489327636) (lf 88520954929301)) (node (lf 8781442908838841073806) (lf 954868683447631936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426865689) (lf 9150368772665060474908) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926084153425) (lf 972870985987063850) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 855771900802154638) (lf 3178881) (lf 1153049056546455578) (lf 855771900802154638)) (node (lf 4362543129) (lf 1135030264486920288) (lf 4362543129) (lf 4362543129)) (node (lf 1576329145255452758) (lf 900806794409476126) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141303956283625) (lf 990866690986426376) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4764803079) (lf 70926084087873) (lf 792723697592205324) (lf 4764803079)) (node (lf 6912598055) (lf 1035935127148740636) (lf 8560289146082511536176) (lf 6912598055)) (node (lf 1630279) (lf 11543642156) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1026922977138868282) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980732527781374738436) (lf 3211553) (lf 9529671694) (lf 83418980732527781374738436)) (node (lf 7315234859) (lf 1035923581135798318) (lf 8560289170271767347292) (lf 7315234859)) (node (lf 102762974726248130400632852) (lf 139654620758136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727060930661) (lf 12012699660) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10404224882845128286226) (lf 3211615) (lf 1062930883168305172) (lf 10404224882845128286226)) (node (lf 11216124835161333678120) (lf 1144019867797536832) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136903762043033) (lf 9371783744745506291740) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007251) (lf 16577658968) (lf 2007251) (lf 2007251))) (node (node (lf 10625756950164884652056) (lf 12483387450) (lf 1153009474127659040) (lf 10625756950164884652056)) (node (lf 4362559541) (lf 1144040758518464614) (lf 4362559541) (lf 4362559541)) (node (lf 53332690051161) (lf 9150593959243499175976) (lf 53332690051161) (lf 53332690051161)) (node (lf 16980598971) (lf 127552476479496) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40134926082057) (lf 9482770506747171569856) (lf 96762392346636) (lf 40134926082057)) (node (lf 26940786647049) (lf 1008893187278503966) (lf 15972810832) (lf 26940786647049)) (node (lf 1646665) (lf 12080513076) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 9372081002112122585152) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6641530511650192507012) (lf 3260715) (lf 8707655914397899292686) (lf 6641530511650192507012)) (node (lf 1062946280693907620) (lf 1008905281906409524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641372183) (lf 6641539521041959993372) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856897071) (lf 135805524606988) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143888187405) (lf 3309929) (lf 1153009474127265818) (lf 18143888187405)) (node (lf 1482931) (lf 1144024269602144328) (lf 1482931) (lf 1482931)) (node (lf 9150593986187708924056) (lf 9298113862040845713436) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8121131061) (lf 999917870841004083) (lf 8121131061) (lf 8121131061))) (node (node (lf 8265006124671624773784) (lf 1138800) (lf 1153011673150914596) (lf 8265006124671624773784)) (node (lf 3557138461) (lf 123155503644696) (lf 3557138461) (lf 3557138461)) (node (lf 70925010280481) (lf 8412616112101741101100) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224719069) (lf 9445777875628221857800) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138821) (lf 140204578824415) (lf 1044916484389896204) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 107212585173016) (lf 1153014971685797930) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 98966650126366) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214430691488) (lf 7084387492795500675124) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1171595) (lf 3195149) (lf 118753162035212) (lf 1171595)) (node (lf 792726454291169416) (lf 92368305782824) (lf 972886377069412422) (lf 792726454291169416)) (node (lf 127557845983368) (lf 117661166649416) (lf 127557845983368) (lf 127557845983368)) (node (lf 108807456308923179341512744) (lf 8265105231896812109908) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7895918115861830975622) (lf 3244349) (lf 720657309608706068) (lf 7895918115861830975622)) (node (lf 105015240155279) (lf 1008913531397734458) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106603545) (lf 6641602571436743295004) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926084202601) (lf 122057803939866) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 52229017165839) (lf 3187075) (lf 120952453726234) (lf 52229017165839)) (node (lf 1564839) (lf 1117010364661170262) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 9298275991627431346204) (lf 139103322218653) (lf 139103322218653)) (node (lf 974935) (lf 1044909887320064008) (lf 974935) (lf 974935)))) (node (node (node (lf 872488965) (lf 70927023743073) (lf 130849265893388) (lf 872488965)) (node (lf 125906229502117) (lf 837755301926486044) (lf 990888681219424304) (lf 125906229502117)) (node (lf 106115691323553) (lf 126455112319016) (lf 106115691323553) (lf 106115691323553)) (node (lf 134706081112293) (lf 9298185932829023305780) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1812111379) (lf 3375385) (lf 1153043558988234764) (lf 1812111379)) (node (lf 8633913991695816810634) (lf 1008913530458210348) (lf 1044957166320730192) (lf 8633913991695816810634)) (node (lf 1728595) (lf 138553498501216) (lf 1728595) (lf 1728595)) (node (lf 1117020816129196200) (lf 9298276031209849946212) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 119307817394327) (lf 3244369) (lf 9932767252) (lf 119307817394327)) (node (lf 1450033) (lf 1008911878976176192) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 7379508363183486566428) (lf 66526426767385) (lf 66526426767385)) (node (lf 111225898279995991999184976) (lf 12013928496) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 999903581552427150) (lf 10470121500) (lf 9445498665645463912480) (lf 999903581552427150)) (node (lf 8120639513) (lf 125353654616164) (lf 8120639513) (lf 8120639513)) (node (lf 1576329145188270110) (lf 810740299420041256) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 9445854497302812360920) (lf 90169080578056) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 9597689991) (lf 141304359002361) (lf 999889283538255884) (lf 9597689991)) (node (lf 15503532199) (lf 1116999920441557020) (lf 13288210502) (lf 15503532199)) (node (lf 1468229558448218118) (lf 102266258800686) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 131407277777095) (lf 8412616123096857378880) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83418980840616371656237060) (lf 3178789) (lf 720654011073822734) (lf 83418980840616371656237060)) (node (lf 59926672416805) (lf 1116999921649516590) (lf 9445795937305731367006) (lf 59926672416805)) (node (lf 119311307530389) (lf 9150395792063801491480) (lf 119311307530389) (lf 119311307530389)) (node (lf 68726792429613) (lf 135801497583628) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1270046982769172498) (lf 3342687) (lf 9445723839029763080212) (lf 1270046982769172498)) (node (lf 106114751783081) (lf 963880280748900424) (lf 106114751783081) (lf 106114751783081)) (node (lf 136903762026697) (lf 7896107269240841109532) (lf 136903762026697) (lf 136903762026697)) (node (lf 2023603) (lf 15570722920) (lf 2023603) (lf 2023603))) (node (node (lf 88521357631641) (lf 13422911560) (lf 7969759141945038684196) (lf 88521357631641)) (node (lf 3959857197) (lf 138551552344176) (lf 3959857197) (lf 3959857197)) (node (lf 70925010329689) (lf 1035920280788975656) (lf 70925010329689) (lf 70925010329689)) (node (lf 16846250171) (lf 7969885227341442498568) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 79791760605869319544422404) (lf 3195139) (lf 1044931877552914444) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 1116979578335592478) (lf 127557845188696) (lf 57727649128457)) (node (lf 57730333745223) (lf 116560715481146) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642343) (lf 8486466154184659615816) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 127552879132686) (lf 7822230220957683957892)) (node (lf 1433647) (lf 1035926879670681652) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 8264852999531353325596) (lf 119311441748167) (lf 119311441748167)) (node (lf 1648379043718676526) (lf 972855592824274958) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 51129505521677) (lf 3260783) (lf 96762392346650) (lf 51129505521677)) (node (lf 1482805) (lf 1008922877850550356) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 9371909845535072895004) (lf 14967070931) (lf 14967070931)) (node (lf 7852564565) (lf 1071975465952673843) (lf 7852564565) (lf 7852564565))) (node (node (lf 1335331) (lf 16912572540) (lf 7969786166841337839658) (lf 1335331)) (node (lf 11658630516849915559964) (lf 94568469331996) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 106390194929471084095471648) (lf 9371909854331165917228) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606975724) (lf 738668406630367244) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1138823) (lf 9445881521099734106302) (lf 87963077918732) (lf 1138823)) (node (lf 99517145063587) (lf 1135014318682636312) (lf 8560289142783976652842) (lf 99517145063587)) (node (lf 12819325087) (lf 123155906297886) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 9297996781644673400884) (lf 15772459235) (lf 15772459235))) (node (node (lf 148436083138566) (lf 3162383) (lf 130849266335756) (lf 148436083138566)) (node (lf 1044931881915941000) (lf 1135014319756378152) (lf 1071965570347958342) (lf 1044931881915941000)) (node (lf 1794187) (lf 13422690376) (lf 1794187) (lf 1794187)) (node (lf 128108608659625) (lf 1008923971792142422) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 18143619751945) (lf 3375425) (lf 8781370836397368541204) (lf 18143619751945)) (node (lf 131403384971431) (lf 1116994971498381370) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526426882121) (lf 7822194192156302082076) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926084202545) (lf 972865486348247072) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 52228882915343) (lf 3539325) (lf 130849266335770) (lf 52228882915343)) (node (lf 2023591) (lf 1144031962425442390) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520860) (lf 8264916051025648255006) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023639) (lf 5903624711100845686792) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2483134469) (lf 70926889590881) (lf 10737680396) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 900827138327379996) (lf 1071953475720052784) (lf 8412526040113757855906)) (node (lf 106115624206496) (lf 139649252048936) (lf 106115624206496) (lf 106115624206496)) (node (lf 1062977070778040484) (lf 864793390553235514) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14161191059) (lf 3522841) (lf 666610811921399822) (lf 14161191059)) (node (lf 26941055131685) (lf 1116987274916986924) (lf 1071984262045827152) (lf 26941055131685)) (node (lf 14698602707) (lf 136354743648356) (lf 14698602707) (lf 14698602707)) (node (lf 16846266603) (lf 1144052852273938544) (lf 16846266603) (lf 16846266603))) (node (node (lf 119307280490633) (lf 3391829) (lf 127553281785876) (lf 119307280490633)) (node (lf 62125695688745) (lf 1035933476740448320) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441764553) (lf 7084387479601361141788) (lf 119311441764553) (lf 119311441764553)) (node (lf 958563) (lf 1112519961656279088) (lf 958563) (lf 958563))) (node (node (lf 53328528793629) (lf 11275427880) (lf 108862389141536) (lf 53328528793629)) (node (lf 3959775259) (lf 1135032459752079460) (lf 3959775259) (lf 3959775259)) (node (lf 122610245099679) (lf 8486403086197690269736) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153058410315186392) (lf 7969759126551875895304) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 10134610055) (lf 141304358969537) (lf 11408850956) (lf 10134610055)) (node (lf 15503581351) (lf 1144021518205829148) (lf 127556637229126) (lf 15503581351)) (node (lf 118210990497927) (lf 123156980039726) (lf 118210990497927) (lf 118210990497927)) (node (lf 131407143526567) (lf 9150593972437638709312) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108525670547) (lf 3309861) (lf 765690007347609614) (lf 117108525670547)) (node (lf 3020201997) (lf 837768496066019380) (lf 3020201997) (lf 3020201997)) (node (lf 134705007206549) (lf 9150485864056349065240) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104127590573) (lf 2023436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214830107) (lf 3539297) (lf 792721498568917018) (lf 2214830107)) (node (lf 97318457409704) (lf 1026930679290298440) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709622395033) (lf 900805694897848348) (lf 123709622395033) (lf 123709622395033)) (node (lf 1859795) (lf 16577839214) (lf 1859795) (lf 1859795))) (node (node (lf 123705863954585) (lf 14362435670) (lf 108862657576996) (lf 123705863954585)) (node (lf 8389091373) (lf 1135043458626453624) (lf 8389091373) (lf 8389091373)) (node (lf 70925010329633) (lf 6862999537914772619308) (lf 70925010329633) (lf 70925010329633)) (node (lf 8658067565) (lf 999873890375827464) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 655372) (lf 110511187370119)) (node (lf 89464347826477860678582280) (lf 810740301231980584) (lf 129757136912476) (lf 89464347826477860678582280)) (node (lf 48933703852041) (lf 136351925076026) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500754985) (lf 8486511190180933402696) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5838675991) (lf 3309873) (lf 999877188910710798) (lf 5838675991)) (node (lf 61026184060943) (lf 1116999922052169780) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 9371657643955939688476) (lf 122609976631495) (lf 122609976631495)) (node (lf 131407411994799) (lf 98416223453204) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6241361941) (lf 3441009) (lf 1062946276330831898) (lf 6241361941)) (node (lf 134702322458773) (lf 116557561593940) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057749) (lf 9298167905236374257692) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114405) (lf 1062970466325332060) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476967587) (lf 878294296514854936) (lf 11409162282) (lf 11476967587)) (node (lf 11658900736126092673052) (lf 105563585773596) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 141302345490653) (lf 8486529189186280128556) (lf 141302345490653) (lf 141302345490653)) (node (lf 1153060609204256988) (lf 990869989521211404) (lf 1153060609204256988) (lf 1153060609204256988)))))) (node (node (node (node (node (lf 155653) (lf 115457138711701987074490430) (lf 720657306387382284) (lf 155653)) (node (lf 1351717) (lf 963853892469833752) (lf 140748897910826) (lf 1351717)) (node (lf 8523358271) (lf 125354795368476) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474265) (lf 9372062976718496792620) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110512261243017) (lf 3178761) (lf 15838576652) (lf 110512261243017)) (node (lf 97318121824393) (lf 954855489308098600) (lf 140752387571806) (lf 97318121824393)) (node (lf 128106595147913) (lf 125357211287616) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738633) (lf 1026930673720262728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268893319) (lf 3359031) (lf 720657306387431444) (lf 10268893319)) (node (lf 91277957943850287122169894) (lf 864793392365174842) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076770979996205891734) (lf 8264898035527627112476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139654017663150) (lf 1466394) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14765260957) (lf 3375481) (lf 14898937882) (lf 14765260957)) (node (lf 466983) (lf 1144030862913814612) (lf 466983) (lf 466983)) (node (lf 139103322218715) (lf 9298185919634883772444) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549813) (lf 1112519965414375528) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335435) (lf 70927023841401) (lf 108856348983308) (lf 1335435)) (node (lf 99517413531813) (lf 878294296783290396) (lf 118759067680816) (lf 99517413531813)) (node (lf 1581121) (lf 95668786282536) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 864790092018352180) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 783713206178758790) (lf 3326223) (lf 1153040260453302284) (lf 783713206178758790)) (node (lf 1342104577880981547) (lf 837764098019508268) (lf 999917870841004112) (lf 1342104577880981547)) (node (lf 663565) (lf 14227996756) (lf 663565) (lf 663565)) (node (lf 136904835899561) (lf 1135030259722092640) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 84628054252196339615170568) (lf 3211591) (lf 96766955749396) (lf 84628054252196339615170568)) (node (lf 131404458745999) (lf 1144021520219095098) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332287332377) (lf 9297933718055750565916) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926084186193) (lf 891811143919124522) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 122608365609119) (lf 3473791) (lf 1062970465587003418) (lf 122608365609119)) (node (lf 3825639449) (lf 1117015862219309152) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001951) (lf 864777997390446622) (lf 53332690001951) (lf 53332690001951)) (node (lf 113643749955258445950812216) (lf 8191020976244990836744) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 90169886703749) (lf 70926621089889) (lf 1062937480237678604) (lf 90169886703749)) (node (lf 1368103) (lf 1008892087766876188) (lf 8560280138883256778800) (lf 1368103)) (node (lf 1630403) (lf 109962706092076) (lf 1630403) (lf 1630403)) (node (lf 61029942616135) (lf 9150593969139103825978) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 46732801155093) (lf 3293467) (lf 8781316789903305113614) (lf 46732801155093)) (node (lf 24741897609229) (lf 1144021519279570988) (lf 9445723876413158424664) (lf 24741897609229)) (node (lf 51133264076821) (lf 16912449648) (lf 51133264076821) (lf 51133264076821)) (node (lf 15772442795) (lf 98415820259340) (lf 15772442795) (lf 15772442795))) (node (node (lf 972865490711134344) (lf 3539287) (lf 990873288056635412) (lf 972865490711134344)) (node (lf 11215908654132681343016) (lf 1116999922857476160) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709622509721) (lf 837755300114546716) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023669) (lf 974928) (lf 2023669) (lf 2023669))) (node (node (lf 53330676293661) (lf 13087653934) (lf 8560181050895361425440) (lf 53330676293661)) (node (lf 137451705688242) (lf 1117019160754192486) (lf 137451705688242) (lf 137451705688242)) (node (lf 1144037465621446814) (lf 9150539916047970631720) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114833147) (lf 9127460872) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 7305658333200028598407) (lf 141303956119745) (lf 1153014971685486604) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 878307491057238046) (lf 14898937936) (lf 26940786663433)) (node (lf 1035937878814244998) (lf 105565196386356) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 1144019866925006912) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235077) (lf 3162411) (lf 7969786151448175050766) (lf 117108257235077)) (node (lf 130303739125925) (lf 900827139937992756) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269854716052) (lf 9150548914451132366872) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 138554371768492) (lf 122057803939852) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1946378253) (lf 3408231) (lf 1044923081459761178) (lf 1946378253)) (node (lf 483379) (lf 1135017066589290568) (lf 483379) (lf 483379)) (node (lf 9150593986187843240088) (lf 8412670146501176623132) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8389599349) (lf 130853897093200) (lf 8389599349) (lf 8389599349))) (node (node (lf 123708011454617) (lf 15302418532) (lf 130852890460196) (lf 123708011454617)) (node (lf 4362444829) (lf 85772107743256) (lf 4362444829) (lf 4362444829)) (node (lf 70925010313249) (lf 9150422824656682041388) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224768221) (lf 8560280116893024223240) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 286739) (lf 141304358887647) (lf 81369229328396) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1026904287253135384) (lf 999892582073499690) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 138548935098396) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 1008901981559586862) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7379454317793297612932) (lf 3293449) (lf 990900775847247884) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 1008913530189774888) (lf 130857722298476) (lf 128104984289445)) (node (lf 127556839325832) (lf 138551351017536) (lf 127556839325832) (lf 127556839325832)) (node (lf 66528037642281) (lf 1117002666804641864) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671546503) (lf 3359035) (lf 999880487445151764) (lf 10671546503)) (node (lf 131403519221931) (lf 954870335869190202) (lf 131403519221931) (lf 131403519221931)) (node (lf 53332287348821) (lf 9150341751067296202780) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926084202605) (lf 16576544794) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 18144022454287) (lf 3473785) (lf 990900775847247898) (lf 18144022454287)) (node (lf 1564851) (lf 1026938372113596502) (lf 1564851) (lf 1564851)) (node (lf 139103053766813) (lf 1116978477548830748) (lf 139103053766813) (lf 139103053766813)) (node (lf 991351) (lf 792708304429219848) (lf 991351) (lf 991351)))) (node (node (node (lf 1597603) (lf 70927023808625) (lf 122052099129356) (lf 1597603)) (node (lf 125906229469349) (lf 878297595318222876) (lf 129754184122416) (lf 125906229469349)) (node (lf 8657575969) (lf 117659019165736) (lf 8657575969) (lf 8657575969)) (node (lf 130307766132963) (lf 9298167918430513791028) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 783713206178758790) (lf 3277077) (lf 1153042459476590604) (lf 783713206178758790)) (node (lf 102815948431523) (lf 900814492802809900) (lf 1044956066809086032) (lf 102815948431523)) (node (lf 7584096337) (lf 139652339056726) (lf 7584096337) (lf 7584096337)) (node (lf 1117020816129425576) (lf 9150621013826612281444) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 84122774184073) (lf 3342663) (lf 8707655917696434176020) (lf 84122774184073)) (node (lf 8781505959783715651726) (lf 954870336271843392) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526963769417) (lf 9297942725255005323292) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926084153393) (lf 1112507866625540138) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 999887088878010510) (lf 3309953) (lf 738678305187987488) (lf 999887088878010510)) (node (lf 8120705081) (lf 1144037459983581280) (lf 8120705081) (lf 8120705081)) (node (lf 1576312652513853470) (lf 1035914783230836766) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141303956283609) (lf 1044909887320178696) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 4764852231) (lf 116061638510497148659695712) (lf 11006148620) (lf 4764852231)) (node (lf 11342766243) (lf 85771236016156) (lf 8707863098672456384560) (lf 11342766243)) (node (lf 56630687899719) (lf 136350985551916) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118569510) (lf 9150611983537613340730) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 83418980840616371656237074) (lf 3244321) (lf 78070694494222) (lf 83418980840616371656237074)) (node (lf 59926403964941) (lf 95666840666158) (lf 9445732885811436437596) (lf 59926403964941)) (node (lf 12544308436063486623764) (lf 139654889193596) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129722662957) (lf 16576102412) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1270031589472165906) (lf 3277151) (lf 1071938082557263892) (lf 1270031589472165906)) (node (lf 11216124835161333661736) (lf 1144021520621748288) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709622493385) (lf 8265006121918684200988) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007219) (lf 16577691740) (lf 2007219) (lf 2007219))) (node (node (lf 10625756967207516225564) (lf 13087752250) (lf 8560280130087163756576) (lf 10625756967207516225564)) (node (lf 4362559533) (lf 1144040762276560998) (lf 4362559533) (lf 4362559533)) (node (lf 53332690051153) (lf 8486529186987256873000) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816747) (lf 130851011411976) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740061028098481635332) (lf 1157564759124213952) (lf 972874282441244684) (lf 9740061028098481635332)) (node (lf 57727649128485) (lf 1008913529518686238) (lf 17180917840) (lf 57727649128485)) (node (lf 48933703852103) (lf 138550545711156) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 8265096218100487585864) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822122132367603810436) (lf 3309867) (lf 108861181181966) (lf 7822122132367603810436)) (node (lf 129754184655018) (lf 1008913530995081268) (lf 129754184655018) (lf 129754184655018)) (node (lf 103367511432038939215151126) (lf 6862900449926877265948) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826572574767) (lf 1112482575978676238) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214830101) (lf 3162479) (lf 90165322481690) (lf 2214830101)) (node (lf 1532083) (lf 963886877818667092) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 8265105201110486532124) (lf 14967087323) (lf 14967087323)) (node (lf 8389566565) (lf 1112511168247480408) (lf 8389566565) (lf 8389566565))) (node (node (lf 1008911880453079196) (lf 1597552) (lf 8560280132286187012132) (lf 1008911880453079196)) (node (lf 8389042221) (lf 10201464856) (lf 8389042221) (lf 8389042221)) (node (lf 70925010214945) (lf 900814490990870572) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224653533) (lf 666610811518697484) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1204357) (lf 140204578824383) (lf 1062930883167813644) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 1116976279800709144) (lf 8560262121186212380714) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 109961766567966) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 7379535397975390371892) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 3244301) (lf 120952453726220) (lf 1400971)) (node (lf 1044931881915957412) (lf 107213658914856) (lf 990900775847329862) (lf 1044931881915957412)) (node (lf 1794243) (lf 123158724870216) (lf 1794243) (lf 1794243)) (node (lf 108807751488355205487591464) (lf 9150548947436481200212) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1253401) (lf 3277117) (lf 8117288049742616723476) (lf 1253401)) (node (lf 131404458762415) (lf 1035935129162006586) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287348809) (lf 6862963500321660567580) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856913489) (lf 135804584968218) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52231030448159) (lf 3219847) (lf 122052099571738) (lf 52231030448159)) (node (lf 1564823) (lf 1117010368419266646) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 9372062967922403770396) (lf 139103053717661) (lf 139103053717661)) (node (lf 2040055) (lf 5460875831733246869512) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1409359877) (lf 70927023743041) (lf 140746078502924) (lf 1409359877)) (node (lf 125905692565637) (lf 878304192388087836) (lf 999895880608383024) (lf 125905692565637)) (node (lf 141300197744817) (lf 11275206696) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132901) (lf 1035926877858742324) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1812127763) (lf 3408153) (lf 1062977062656868364) (lf 1812127763)) (node (lf 8633913990596238000266) (lf 1026927928967725100) (lf 1062971565098647632) (lf 8633913990596238000266)) (node (lf 5839167571) (lf 139653010145376) (lf 5839167571) (lf 5839167571)) (node (lf 1117020815994978472) (lf 1117019159479058534) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 119307280507017) (lf 3260753) (lf 118757188632596) (lf 119307280507017)) (node (lf 26941189365801) (lf 1008913531800387648) (lf 26941189365801) (lf 26941189365801)) (node (lf 103971162662587912732344344) (lf 810733702350274588) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 111225898279995991999184944) (lf 16577331248) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1318945) (lf 13087506460) (lf 96767761055776) (lf 1318945)) (node (lf 1531963) (lf 125357412712548) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 9297996775047603634216) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315284712) (lf 738665111048454152) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10134560903) (lf 141304359002337) (lf 1044925280483049484) (lf 10134560903)) (node (lf 11745419427) (lf 1134992877333479452) (lf 118760544075846) (lf 11745419427)) (node (lf 12027736550504451858438) (lf 105564793733166) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131407277777063) (lf 900825486107148352) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 99516071190675) (lf 3195173) (lf 90169483231246) (lf 99516071190675)) (node (lf 3288702989) (lf 1135014320159031342) (lf 9445804950002544263272) (lf 3288702989)) (node (lf 121510330785941) (lf 7896107267041817853976) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127639781) (lf 417804) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1286173) (lf 3440993) (lf 8781650059574266019860) (lf 1286173)) (node (lf 106114751766697) (lf 1008916277022687304) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311307448473) (lf 8265042150715703230492) (lf 119311307448473) (lf 119311307448473)) (node (lf 2056419) (lf 16577790056) (lf 2056419) (lf 2056419))) (node (node (lf 106113677910173) (lf 13423370312) (lf 96768029491236) (lf 106113677910173)) (node (lf 3959857181) (lf 139647305891952) (lf 3959857181) (lf 3959857181)) (node (lf 53332690018337) (lf 9150620980841263448104) (lf 53332690018337) (lf 53332690018337)) (node (lf 16846119099) (lf 8191246156226359771144) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740205152083657170950) (lf 3219847) (lf 1062946276330831884) (lf 9740205152083657170950)) (node (lf 89464347826477860678582308) (lf 1134993976845107230) (lf 129756868477016) (lf 89464347826477860678582308)) (node (lf 48933166964745) (lf 123157785346106) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243913) (lf 963880278936961096) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7822230220957885309060) (lf 3211569) (lf 129751902421006) (lf 7822230220957885309060)) (node (lf 26941189349391) (lf 98965375549492) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110881991) (lf 8412426952121298173980) (lf 122610110881991) (lf 122610110881991)) (node (lf 1648386740367253550) (lf 1112507864746491918) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 6241394717) (lf 3285391) (lf 990888681219162138) (lf 6241394717)) (node (lf 3557072917) (lf 1026937272601968724) (lf 3557072917) (lf 3557072917)) (node (lf 16846151899) (lf 8412724189696705167388) (lf 16846151899) (lf 16846151899)) (node (lf 7852564533) (lf 1153040260453302323) (lf 7852564533) (lf 7852564533))) (node (node (lf 2885984291) (lf 16913031292) (lf 8117360119431282688042) (lf 2885984291)) (node (lf 11658900736126495391772) (lf 95667980976156) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 106390194929471083827036192) (lf 8486511174787770613804) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1153060609606975708) (lf 792711602964119564) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1204359) (lf 9445881521099733975230) (lf 90162369609740) (lf 1204359)) (node (lf 125905424130211) (lf 1143997877564981272) (lf 8707863095373921501226) (lf 125905424130211)) (node (lf 17114325179) (lf 136350046027806) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 7379562419573154644020) (lf 15772475619) (lf 15772475619))) (node (node (lf 148437156880390) (lf 3211535) (lf 140746078945292) (lf 148437156880390)) (node (lf 1400875) (lf 1144006673658003496) (lf 1153030364848586822) (lf 1400875)) (node (lf 1925259) (lf 136352864600136) (lf 1925259) (lf 1925259)) (node (lf 136904835915977) (lf 9150593984532266614870) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 48930482233365) (lf 3440961) (lf 90169885884436) (lf 48930482233365)) (node (lf 105015105904783) (lf 1116999922454822970) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106505241) (lf 8264916049926136627228) (lf 48934106505241) (lf 48934106505241)) (node (lf 62129856716849) (lf 1112507865954451488) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521357582479) (lf 3359103) (lf 140746078945306) (lf 88521357582479)) (node (lf 2023575) (lf 1026943869671735392) (lf 2023575) (lf 2023575)) (node (lf 1135028616763703452) (lf 9371720695450234617886) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2039929) (lf 6051198663690790535176) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 70926889590849) (lf 87966299193356) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 954848892238331932) (lf 8117540266714912718896) (lf 8412490009117514285188)) (node (lf 140750441922736) (lf 95669054717996) (lf 140750441922736) (lf 140750441922736)) (node (lf 1099005867797004452) (lf 9298023806540972556346) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 945853788350218387) (lf 3162395) (lf 5903624714399380570126) (lf 945853788350218387)) (node (lf 3288703019) (lf 1116999921515298860) (lf 1153049056546455632) (lf 3288703019)) (node (lf 14430134419) (lf 138553766936676) (lf 14430134419) (lf 14430134419)) (node (lf 15906726059) (lf 135798813048840) (lf 15906726059) (lf 15906726059))) (node (node (lf 119307817394313) (lf 3359063) (lf 129752305074196) (lf 119307817394313)) (node (lf 62126769446959) (lf 1035935129564659776) (lf 62126769446959) (lf 62126769446959)) (node (lf 136903762043093) (lf 7379535384781250838556) (lf 136903762043093) (lf 136903762043093)) (node (lf 958547) (lf 13289021510) (lf 958547) (lf 958547))) (node (node (lf 35736342749209) (lf 13087604776) (lf 10738073632) (lf 35736342749209)) (node (lf 8254873627) (lf 1135032463510175844) (lf 8254873627) (lf 8254873627)) (node (lf 140202699579551) (lf 900812291967615016) (lf 140202699579551) (lf 140202699579551)) (node (lf 2056315) (lf 8560054936911655288840) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 141304358772929) (lf 93463857414156) (lf 11208351879)) (node (lf 15503515783) (lf 756691608145297438) (lf 130855172161606) (lf 15503515783)) (node (lf 127007083520135) (lf 126455514972206) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407143297191) (lf 9298167925027583557696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136283283) (lf 3375401) (lf 7969759129850410778638) (lf 117110136283283)) (node (lf 59926403915789) (lf 878304193998700596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269854716114) (lf 7896161310237346398232) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138554371817700) (lf 108863664209932) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 51129505521691) (lf 3375461) (lf 10737680410) (lf 51129505521691)) (node (lf 105564995961004) (lf 1035937878545055816) (lf 105564995961004) (lf 105564995961004)) (node (lf 136904298930329) (lf 9150485866255372320796) (lf 136904298930329) (lf 136904298930329)) (node (lf 1859763) (lf 17181892736) (lf 1859763) (lf 1859763))) (node (node (lf 123708011454623) (lf 14362894422) (lf 11006509092) (lf 123708011454623)) (node (lf 8389091357) (lf 1144050654123114616) (lf 8389091357) (lf 8389091357)) (node (lf 53332555800657) (lf 7084360466799689891884) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067549) (lf 1044909887320621064) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 110512261111943) (lf 3482023) (lf 14496235532) (lf 110512261111943)) (node (lf 89464347826477860678565896) (lf 878300894658461736) (lf 140752253354076) (lf 89464347826477860678565896)) (node (lf 57729796874249) (lf 138550948364346) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273269289) (lf 1008916275210747976) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5838725143) (lf 3326257) (lf 1044913185855504398) (lf 5838725143)) (node (lf 25841409253391) (lf 1135006071473012788) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 6346436651858344083484) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203773485231) (lf 135799618797588) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6241361933) (lf 3457393) (lf 13288128538) (lf 6241361933)) (node (lf 99517749035156) (lf 116561319690324) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332555767837) (lf 9371954881531346681884) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114389) (lf 1112518865097424988) (lf 16712114389) (lf 16712114389))) (node (node (lf 15235063971) (lf 810731505138958360) (lf 118758665027626) (lf 15235063971)) (node (lf 1564735) (lf 109961632350236) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 9150611975841031946284) (lf 123710025212065) (lf 123710025212065)) (node (lf 2089087) (lf 1044913185854963724) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 286725) (lf 141304358985967) (lf 738671705165299724) (lf 286725)) (node (lf 29140078370853) (lf 963877532842246168) (lf 891806190077001770) (lf 29140078370853)) (node (lf 4228341791) (lf 126454307012636) (lf 4228341791) (lf 4228341791)) (node (lf 123709890961569) (lf 8486313017503677579310) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 756688309476966532) (lf 3211529) (lf 15972810764) (lf 756688309476966532)) (node (lf 128104984289447) (lf 954870334661230632) (lf 129757942218856) (lf 128104984289447)) (node (lf 128107668906121) (lf 126456722931776) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738601) (lf 9150611991234194735176) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14429659287) (lf 3408183) (lf 9932324884) (lf 14429659287)) (node (lf 97318524510375) (lf 878307492936286266) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061472918) (lf 8412471988117571960860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139654017630382) (lf 974874) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14765236372) (lf 3408249) (lf 15570108442) (lf 14765236372)) (node (lf 516135) (lf 1144030866671910996) (lf 516135) (lf 516135)) (node (lf 123709890977949) (lf 9371972895929856196636) (lf 123709890977949) (lf 123709890977949)) (node (lf 16443547861) (lf 1153057309863182440) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597579) (lf 70927023841393) (lf 5368922124) (lf 1597579)) (node (lf 95119098552453) (lf 774704907143184412) (lf 120958090969136) (lf 95119098552453)) (node (lf 35738356162593) (lf 102265856147496) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418583777378) (lf 9298023803242437673012) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 86871016292486) (lf 3178773) (lf 999920069864292364) (lf 86871016292486)) (node (lf 1342104577746755618) (lf 878304193461829676) (lf 1044953867785797712) (lf 1342104577746755618)) (node (lf 893021) (lf 138552693194836) (lf 893021) (lf 893021)) (node (lf 128108474212521) (lf 1144037459111051360) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84628054252200188107210760) (lf 3227975) (lf 792714903646765076) (lf 84628054252200188107210760)) (node (lf 7010555477762724118670) (lf 900825487919087680) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526426865737) (lf 9371720694350722990108) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926084186161) (lf 135801095192618) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 122606218043535) (lf 3506559) (lf 1153042459476590618) (lf 122606218043535)) (node (lf 8120639541) (lf 1117015865977405536) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 8265042151815214858270) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643491687329514818043960) (lf 9127018504) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1105927) (lf 70926621089857) (lf 1071944679626637324) (lf 1105927)) (node (lf 3154452519) (lf 1008913529384468508) (lf 8707854091473201627184) (lf 3154452519)) (node (lf 1728707) (lf 117659287601196) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 9298167921729048674362) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46732801187861) (lf 3326235) (lf 720654007852548110) (lf 46732801187861)) (node (lf 59926403964965) (lf 864786795295408174) (lf 9445732883612413182040) (lf 59926403964965)) (node (lf 12544308438262711230546) (lf 17046683760) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16846250155) (lf 98416222961676) (lf 16846250155) (lf 16846250155))) (node (node (lf 972865490711117960) (lf 3227993) (lf 999880487445594132) (lf 972865490711117960)) (node (lf 11216124826914795126824) (lf 1135012668542779456) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136903762043081) (lf 9150422815860589019164) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056437) (lf 2023504) (lf 2056437) (lf 2056437))) (node (node (lf 53330676293657) (lf 12080734260) (lf 999887084515360800) (lf 53330676293657)) (node (lf 137451504287914) (lf 1117019164512288870) (lf 137451504287914) (lf 137451504287914)) (node (lf 1144036915530088606) (lf 8265105207707556298792) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16980599019) (lf 118756383326216) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 1157564759124410592) (lf 11811553292) (lf 1122313)) (node (lf 57727112241161) (lf 900806796221415454) (lf 15570108496) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 109963242962996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 9298276011418640646208) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136316053) (lf 3195179) (lf 8191147080333092323342) (lf 117110136316053)) (node (lf 130304007577765) (lf 954862086377865268) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 9150593950447406153752) (lf 1761367) (lf 1761367)) (node (lf 1957999) (lf 135804584968204) (lf 1957999) (lf 1957999))) (node (node (lf 51129237069837) (lf 3424615) (lf 1062937480237678618) (lf 51129237069837)) (node (lf 417827) (lf 1135017070347386952) (lf 417827) (lf 417827)) (node (lf 9150562459341049888920) (lf 954848890426392604) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8121131109) (lf 140754065293392) (lf 8121131109) (lf 8121131109))) (node (node (lf 864779649745649816) (lf 15436177510) (lf 999889283538616356) (lf 864779649745649816)) (node (lf 8389140525) (lf 109961363914776) (lf 8389140525) (lf 8389140525)) (node (lf 70925010280529) (lf 9297996777246626889772) (lf 70925010280529) (lf 70925010280529)) (node (lf 139105067180253) (lf 8707854069482969071624) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1161947396767268868) (lf 141304358887615) (lf 990873288056143884) (lf 1161947396767268868)) (node (lf 88255274414894044227608610) (lf 1035911486507892760) (lf 1044928579018293290) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 139648446742556) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764448) (lf 1116988373153480750) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 900812294652502150) (lf 3326217) (lf 1044943972181000204) (lf 900812294652502150)) (node (lf 128104447385737) (lf 1026927928699289640) (lf 140753327095916) (lf 128104447385737)) (node (lf 1044953874296258696) (lf 139650862661696) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129453998121) (lf 1135017065582559304) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14429708439) (lf 3178813) (lf 1071938082556821524) (lf 14429708439)) (node (lf 97318524477583) (lf 963877535123947578) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106603593) (lf 9297915703657241051164) (lf 48934106603593) (lf 48934106603593)) (node (lf 62129856946257) (lf 118759269007386) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 52229017165851) (lf 3506553) (lf 1044943972181000218) (lf 52229017165851)) (node (lf 1466535) (lf 117657073221718) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 1134992876326748188) (lf 139103322218709) (lf 139103322218709)) (node (lf 1040503) (lf 9126903816) (lf 1040503) (lf 1040503)))) (node (node (node (lf 7158066364012550996100) (lf 70927023808609) (lf 127550328356876) (lf 7158066364012550996100)) (node (lf 125905424130181) (lf 810733704162213916) (lf 130853695766576) (lf 125905424130181)) (node (lf 70922862469153) (lf 123156577386536) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108474425509) (lf 9371954894725486215220) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1204243) (lf 3293461) (lf 1044957166320730124) (lf 1204243)) (node (lf 6862972516324592599178) (lf 900827139401121836) (lf 1071977664975962192) (lf 6862972516324592599178)) (node (lf 62128917192777) (lf 15033303136) (lf 62128917192777) (lf 62128917192777)) (node (lf 1049465172316979368) (lf 1117018059967430756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 119307280507029) (lf 3178833) (lf 8781442893991406600212) (lf 119307280507029)) (node (lf 8781505959783715618958) (lf 963875882702389312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287234073) (lf 6862999529118679597084) (lf 53332287234073) (lf 53332287234073)) (node (lf 62129454063665) (lf 1112511165160472618) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 999903581619609750) (lf 10201686040) (lf 8191120068630932701216) (lf 999903581619609750)) (node (lf 3825541145) (lf 1144037463741677664) (lf 3825541145) (lf 3825541145)) (node (lf 1576329145255452702) (lf 1134993975838375966) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 136905641238745) (lf 87970057289736) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4764917767) (lf 116061638510497148122693696) (lf 90165322481676) (lf 4764917767)) (node (lf 11745435815) (lf 107212853608476) (lf 8781650074967428808752) (lf 11745435815)) (node (lf 1468229559387750471) (lf 138550008840236) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131407277777123) (lf 9298194943326812946490) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 83418980840614172431630340) (lf 3277089) (lf 6272613639069771235342) (lf 83418980840614172431630340)) (node (lf 3288703013) (lf 107214061568046) (lf 9445777921807710224476) (lf 3288703013)) (node (lf 12544308438262711230484) (lf 7379400274593406222360) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8389533805) (lf 135800423710732) (lf 8389533805) (lf 8389533805))) (node (node (lf 1270046982769180699) (lf 3293535) (lf 1153002877057892372) (lf 1270046982769180699)) (node (lf 97318524526761) (lf 954873081494143048) (lf 97318524526761) (lf 97318524526761)) (node (lf 136904298930389) (lf 9298023790048298139676) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056439) (lf 14899634270) (lf 2056439) (lf 2056439))) (node (node (lf 10625756967207516225560) (lf 12886040640) (lf 93469494558756) (lf 10625756967207516225560)) (node (lf 4362559517) (lf 136348770959472) (lf 4362559517) (lf 4362559517)) (node (lf 70925010329693) (lf 1026913081534218280) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114816731) (lf 140746616209416) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 9740205143286557491204) (lf 1157564758855778496) (lf 990888681219162124) (lf 9740205143286557491204)) (node (lf 31338833158153) (lf 86870747643934) (lf 120960775323736) (lf 31338833158153)) (node (lf 57729796874311) (lf 105565599039546) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 954873079682203720) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822230220957885309074) (lf 3326251) (lf 9530114062) (lf 7822230220957885309074)) (node (lf 129753983303844) (lf 1026919680415924276) (lf 129753983303844) (lf 129753983303844)) (node (lf 103367511405016791359471638) (lf 7379409283991684235292) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438291503) (lf 12013649934) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129505521685) (lf 3211631) (lf 93463857414170) (lf 51129505521685)) (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 963856089681149980) (lf 14832853203) (lf 14832853203)) (node (lf 8389566549) (lf 1112516665805701208) (lf 8389566549) (lf 8389566549))) (node (node (lf 1008911880453079192) (lf 16644137080) (lf 96768432144426) (lf 1008911880453079192)) (node (lf 8389042205) (lf 86871887822876) (lf 8389042205) (lf 8389042205)) (node (lf 106390194929471084095537232) (lf 9150485875051465343020) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139104664527069) (lf 78067070517260) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 1071938082556772364) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 1116999920173121560) (lf 8707836073776157229098) (lf 88255274414894044227608580)) (node (lf 17114341567) (lf 116558836432926) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 8264979113515059462196) (lf 6913040483) (lf 6913040483))) (node (node (lf 1206988891270258692) (lf 3260685) (lf 122052099571724) (lf 1206988891270258692)) (node (lf 1044928033423917192) (lf 1116985075893731368) (lf 1044943972181082182) (lf 1044928033423917192)) (node (lf 1925315) (lf 125357748158536) (lf 1925315) (lf 1925315)) (node (lf 136904835916005) (lf 1008922872280514644) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 18143619768341) (lf 3309885) (lf 8191075026037589147668) (lf 18143619768341)) (node (lf 131403519221903) (lf 102263910432826) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769431) (lf 7084324429206577840156) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856913457) (lf 135805256138778) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 17044242358287) (lf 3391869) (lf 127550328799258) (lf 17044242358287)) (node (lf 2023615) (lf 1135024763170685014) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520916) (lf 9372080982320913285148) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2089207) (lf 8559928836122088685576) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483101701) (lf 70927023611969) (lf 765699900402040844) (lf 2483101701)) (node (lf 125906229436549) (lf 864776899690758172) (lf 1044931877553176624) (lf 125906229436549)) (node (lf 141300197744801) (lf 136350717116456) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079461) (lf 1144013269855240244) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5570256915) (lf 3473689) (lf 1071984262045827084) (lf 5570256915)) (node (lf 8633913991695749628042) (lf 94567329038380) (lf 1153043558988234832) (lf 8633913991695749628042)) (node (lf 14430150867) (lf 126459138850916) (lf 14430150867) (lf 14430150867)) (node (lf 16040960235) (lf 1135043453861691504) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520954912905) (lf 3293521) (lf 120956211920916) (lf 88520954912905)) (node (lf 62125695688749) (lf 1026926277485690944) (lf 62125695688749) (lf 62125695688749)) (node (lf 103972048137830297584074776) (lf 9297969746852769595420) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 111225898279994892218925104) (lf 1112507867028193328) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 18144022470681) (lf 10604339230) (lf 792721500716531744) (lf 18144022470681)) (node (lf 4228341803) (lf 1117018061242564708) (lf 4228341803) (lf 4228341803)) (node (lf 123710025162911) (lf 8265042157312772997160) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315284696) (lf 8560027915313891016712) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 11208302727) (lf 141304359002305) (lf 1062939679260966924) (lf 11208302727)) (node (lf 15503515811) (lf 1135014318951071772) (lf 120959567364166) (lf 15503515811)) (node (lf 1468229559387742214) (lf 109962840309806) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 128108608413863) (lf 9371900858127027437632) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108257235091) (lf 3227941) (lf 738668409583337486) (lf 117108257235091)) (node (lf 7315267629) (lf 1144009972192886830) (lf 7315267629) (lf 7315267629)) (node (lf 134705007239381) (lf 8265042148516679974936) (lf 134705007239381) (lf 134705007239381)) (node (lf 130307900350637) (lf 1466380) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 18143888236565) (lf 3490145) (lf 8707908119275567382548) (lf 18143888236565)) (node (lf 864788446912544936) (lf 1008916280780783688) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 136903762026649) (lf 8412616103305648078876) (lf 136903762026649) (lf 136903762026649)) (node (lf 2056403) (lf 15839158380) (lf 2056403) (lf 2056403))) (node (node (lf 123705863954589) (lf 14228217940) (lf 792723699739787300) (lf 123705863954589)) (node (lf 8389091381) (lf 139651063988336) (lf 8389091381) (lf 8389091381)) (node (lf 70925010329681) (lf 1116985074618597416) (lf 70925010329681) (lf 70925010329681)) (node (lf 9372081034554964132026) (lf 8560181037701221892104) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 9740205152083657170948) (lf 3227907) (lf 1071953475719790604) (lf 9740205152083657170948)) (node (lf 89464347790445215167578120) (lf 1144001176099864606) (lf 122060555403356) (lf 89464347790445215167578120)) (node (lf 57729259986953) (lf 126456320278586) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243881) (lf 9150548940839411433544) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1237015) (lf 3244337) (lf 130851414065166) (lf 1237015)) (node (lf 61026184060971) (lf 107214464221236) (lf 61026184060971) (lf 61026184060971)) (node (lf 122610110881943) (lf 9150296715071022415900) (lf 122610110881943) (lf 122610110881943)) (node (lf 13503584177088541540398) (lf 12013699092) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1946329101) (lf 3309935) (lf 999895880608120858) (lf 1946329101)) (node (lf 7852171301) (lf 1035944471856726100) (lf 7852171301) (lf 7852171301)) (node (lf 1126021967399051474) (lf 1008892085954936860) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 7852433461) (lf 1112511168515915868) (lf 7852433461) (lf 7852433461))) (node (node (lf 2886000675) (lf 17046790270) (lf 8707655929791062081578) (lf 2886000675)) (node (lf 11658900736126495326236) (lf 98966515908636) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 106390194929469984315408416) (lf 1008900882047959084) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 1153060609606910172) (lf 9529573388) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1335431) (lf 9445881518900173848766) (lf 93461307146252) (lf 1335431)) (node (lf 99517413499043) (lf 711654512359882780) (lf 9445777894319919530026) (lf 99517413499043)) (node (lf 12819226783) (lf 138549069316126) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 7822284277342989189172) (lf 15504007331) (lf 15504007331))) (node (node (lf 148437157003279) (lf 3244303) (lf 990910671452045324) (lf 148437157003279)) (node (lf 32438747504683) (lf 1144021519011135528) (lf 8191345269503022563398) (lf 32438747504683)) (node (lf 128657491771530) (lf 138551887888456) (lf 128657491771530) (lf 128657491771530)) (node (lf 136904835915945) (lf 1035951067114553440) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 48929945329673) (lf 3522881) (lf 738671708118220820) (lf 48929945329673)) (node (lf 131404458746027) (lf 1135009370007896122) (lf 131404458746027) (lf 131404458746027)) (node (lf 66526426882073) (lf 8412490002516081475612) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926084186217) (lf 1112510064977739808) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 122606352326807) (lf 3383707) (lf 990910671452045338) (lf 122606352326807)) (node (lf 1107989973884518550) (lf 1026943873429831776) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1135030266232471708) (lf 810734801861902366) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926621024345) (lf 81372987424776) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 10000343173) (lf 70926889525345) (lf 990879885126008844) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 954870333855924252) (lf 8560262124484747264048) (lf 8412526037914533249156)) (node (lf 140750441922720) (lf 98967589650476) (lf 140750441922720) (lf 140750441922720)) (node (lf 1099008066820260004) (lf 900822187572265018) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1220629) (lf 3195163) (lf 81373390077966) (lf 1220629)) (node (lf 26941055131661) (lf 1135001673426501676) (lf 1071986461069115472) (lf 26941055131661)) (node (lf 14698569875) (lf 15435956326) (lf 14698569875) (lf 14698569875)) (node (lf 16040943843) (lf 12013600776) (lf 16040943843) (lf 16040943843))) (node (node (lf 720660063086346376) (lf 3408215) (lf 130851816718356) (lf 720660063086346376)) (node (lf 62125695672361) (lf 105562445316160) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441764505) (lf 7822257242551085383708) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007715) (lf 16577511494) (lf 1007715) (lf 1007715))) (node (node (lf 53328528793625) (lf 11543863340) (lf 118757993938976) (lf 53328528793625)) (node (lf 94905178124557991190806554) (lf 1144039659006836836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144037465621479638) (lf 9150485872852442087464) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8523849851) (lf 96766150443016) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355835527) (lf 141304224751841) (lf 972870983906312204) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 878296495940796446) (lf 140750776959046) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 11677859886) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266394310) (lf 9371954901322555981888) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516339658901) (lf 3408169) (lf 9445498655749859262478) (lf 99516339658901)) (node (lf 7315234829) (lf 864790093830291508) (lf 7315234829) (lf 7315234829)) (node (lf 990910679573217428) (lf 8265096191712208519192) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 130307833233580) (lf 12013142028) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 15944730714125) (lf 3391845) (lf 87966299193370) (lf 15944730714125)) (node (lf 105564995961000) (lf 109960491827272) (lf 105564995961000) (lf 105564995961000)) (node (lf 136903761928345) (lf 9298059818845317169180) (lf 136903761928345) (lf 136903761928345)) (node (lf 1728691) (lf 999907980940656710) (lf 1728691) (lf 1728691))) (node (node (lf 106113677893785) (lf 15033524320) (lf 120957285662756) (lf 106113677893785)) (node (lf 4362510381) (lf 1144050657881211000) (lf 4362510381) (lf 4362510381)) (node (lf 70925010313305) (lf 8486313016404165951532) (lf 70925010313305) (lf 70925010313305)) (node (lf 8389501021) (lf 1152996279988125704) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 92919001325701) (lf 3514795) (lf 14764703756) (lf 92919001325701)) (node (lf 97318121824421) (lf 864783496760524840) (lf 127558247841886) (lf 97318121824421)) (node (lf 57730333745161) (lf 139650460008506) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642341) (lf 9150593976835685220424) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 84023517438318590189256710) (lf 3375413) (lf 1062927584633421838) (lf 84023517438318590189256710)) (node (lf 61027123585067) (lf 1135014320561684532) (lf 61027123585067) (lf 61027123585067)) (node (lf 122609976533143) (lf 6862945485923151052828) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773452463) (lf 1112507865149145108) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506840682645) (lf 3482023) (lf 655386) (lf 121506840682645)) (node (lf 134152566751396) (lf 1117009265149542484) (lf 134152566751396) (lf 134152566751396)) (node (lf 68725987057693) (lf 8486529180390187106332) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114357) (lf 1112516666208354398) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476983971) (lf 864774700667502616) (lf 127554758180906) (lf 11476983971)) (node (lf 4362592315) (lf 116558702215196) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490649) (lf 9150620983040286703660) (lf 141302345490649) (lf 141302345490649)) (node (lf 70927023726687) (lf 1062927584632881164) (lf 70927023726687) (lf 70927023726687)))))) (node (node (node (node (node (lf 155655) (lf 141304358985951) (lf 792714901499052044) (lf 155655)) (node (lf 55528357437477) (lf 1008889888743620632) (lf 7969885246033140170794) (lf 55528357437477)) (node (lf 8523341883) (lf 10469900316) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 837765195719196718) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 900803497552822404) (lf 3227913) (lf 17180917772) (lf 900803497552822404)) (node (lf 128104447402121) (lf 963862688562855976) (lf 130857453863016) (lf 128104447402121)) (node (lf 127557845983430) (lf 12885819456) (lf 127557845983430) (lf 127557845983430)) (node (lf 57731139051561) (lf 1035937872975020104) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10671546515) (lf 3424567) (lf 81369229377556) (lf 10671546515)) (node (lf 105015240155307) (lf 900822189384204346) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076798001593970114710) (lf 8486258964412544385052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144045712696983726) (lf 108863664209946) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 120957017759892) (lf 3424633) (lf 15838576666) (lf 120957017759892)) (node (lf 319511) (lf 1008923973604081750) (lf 319511) (lf 319511)) (node (lf 139103053766869) (lf 1035913683719208988) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547829) (lf 666607512983797768) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335443) (lf 70927023841377) (lf 118753161592844) (lf 1335443)) (node (lf 125905692598437) (lf 878296495806578716) (lf 122057602613296) (lf 125905692598437)) (node (lf 4362477601) (lf 105564391079976) (lf 4362477601) (lf 4362477601)) (node (lf 107598678076773038304280612) (lf 9298059832039456702516) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 95667109314694) (lf 3195157) (lf 1044956066809085964) (lf 95667109314694)) (node (lf 96218878664867) (lf 864785695783780396) (lf 1153040260453302352) (lf 96218878664867)) (node (lf 761869) (lf 123159664394326) (lf 761869) (lf 761869)) (node (lf 136904835670185) (lf 9372063005305799114848) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 84628054252200188107194376) (lf 3260743) (lf 8117360107336654782484) (lf 84628054252200188107194376)) (node (lf 8781505959783715651750) (lf 900827140743299136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972287513) (lf 6862972507520915324956) (lf 48933972287513) (lf 48933972287513)) (node (lf 62129722499121) (lf 972870983906385962) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 122608365592719) (lf 3539327) (lf 1062977062656868378) (lf 122608365592719)) (node (lf 4362543145) (lf 1135030260728823904) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 8486403080700132130846) (lf 69825364418591) (lf 69825364418591)) (node (lf 113643749955258445145505848) (lf 891787497707880456) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1006706695) (lf 70926620958785) (lf 1153009474127265804) (lf 1006706695)) (node (lf 6912548903) (lf 1026927927893983260) (lf 8781641067768174051376) (lf 6912548903)) (node (lf 1859779) (lf 123156845821996) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 8486529196882861523002) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 83417800140907063963435012) (lf 3178785) (lf 792711602964217870) (lf 83417800140907063963435012)) (node (lf 3020251149) (lf 1008913530592428078) (lf 8707908156658962727000) (lf 3020251149)) (node (lf 12544200349672429731860) (lf 138555109113976) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1941613) (lf 81371846574092) (lf 1941613) (lf 1941613))) (node (node (lf 32437673631771) (lf 3162463) (lf 1044916484390387732) (lf 32437673631771)) (node (lf 11216124835161333678124) (lf 1135014321366990912) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119311441666201) (lf 9297996768450533867548) (lf 119311441666201) (lf 119311441666201)) (node (lf 2007267) (lf 14496981080) (lf 2007267) (lf 2007267))) (node (node (lf 10625612834976808796184) (lf 13087703092) (lf 1044923081460154400) (lf 10625612834976808796184)) (node (lf 1126004372998078634) (lf 1135033563021803622) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 9150548923247225389096) (lf 1843297) (lf 1843297)) (node (lf 16980599003) (lf 120955406614536) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 22541666164743) (lf 1157564759124410560) (lf 891809487940616204) (lf 22541666164743)) (node (lf 31339370061861) (lf 963857191004717086) (lf 15838576720) (lf 31339370061861)) (node (lf 1035945575395639430) (lf 123157382692916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 9372062987713613070400) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 3244331) (lf 8560081961807954444302) (lf 117110136348821)) (node (lf 96768634470564) (lf 963869285632622644) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232775721031) (lf 6346391615862070296604) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826572574823) (lf 135805256138764) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6241361947) (lf 3539303) (lf 1071944679626637338) (lf 6241361947)) (node (lf 417811) (lf 1144024265844047944) (lf 417811) (lf 417811)) (node (lf 9150593986187843141784) (lf 9150539909450900865052) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131093) (lf 1112510068735836248) (lf 8121131093) (lf 8121131093))) (node (node (lf 1008894837821505688) (lf 15436636262) (lf 1062939679261327396) (lf 1008894837821505688)) (node (lf 8389140509) (lf 116558433779736) (lf 8389140509) (lf 8389140509)) (node (lf 53332287299617) (lf 9298023798844391161900) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224719085) (lf 8560289124092278980616) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1106053) (lf 141304358756543) (lf 999880487445102604) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 83572212760600) (lf 1071950177185169450) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 95668115193886) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564909216) (lf 1144009971320356910) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 900812294652502148) (lf 3178765) (lf 1153030364848504844) (lf 900812294652502148)) (node (lf 128104984289417) (lf 1035935127954047016) (lf 140753461313646) (lf 128104984289417)) (node (lf 1044953874296258696) (lf 116561655005256) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500509225) (lf 1144024264971518024) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14429642887) (lf 3195197) (lf 87970862596116) (lf 14429642887)) (node (lf 131403519221927) (lf 1008908580441292858) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526426882133) (lf 6420241642551826022428) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129856946225) (lf 135804182265882) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 52229017165847) (lf 3539321) (lf 118753162035226) (lf 52229017165847)) (node (lf 1466519) (lf 117660831318102) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 1144000075715706908) (lf 123709890928797) (lf 123709890928797)) (node (lf 974951) (lf 990866690986311688) (lf 974951) (lf 974951)))) (node (node (node (lf 1089541) (lf 70927023808577) (lf 129749620047884) (lf 1089541)) (node (lf 99517413499013) (lf 878300893853155356) (lf 140749300564016) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 125355600674856) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307497681061) (lf 1026919678603984948) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1543675923) (lf 3227927) (lf 1062971565098647564) (lf 1543675923)) (node (lf 8633859947400709554314) (lf 1008900883859898412) (lf 1153042459476590672) (lf 8633859947400709554314)) (node (lf 1513271053890756680) (lf 136354475212896) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9150634525732254580904) (lf 1135032458745348196) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 88520954929289) (lf 3211601) (lf 108861583835156) (lf 88520954929289)) (node (lf 8781505959233624260750) (lf 963877535526600768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769369) (lf 7084360458003596869660) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926083956785) (lf 1112516662718693418) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 999903581619609742) (lf 13087473688) (lf 8560054950105794822176) (lf 999903581619609742)) (node (lf 8120639529) (lf 1035953271707844708) (lf 8120639529) (lf 8120639529)) (node (lf 12913288357932668993566) (lf 1144001175227334686) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141303956185305) (lf 8560009900915381501960) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 4765048839) (lf 116061638510494949099438144) (lf 990882084149297164) (lf 4765048839)) (node (lf 11342766215) (lf 1116978478823964700) (lf 8781695110963702595632) (lf 11342766215)) (node (lf 1468220762355195910) (lf 139649520484396) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 128108608643271) (lf 1144016568390123578) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 83418980840616371454885892) (lf 3326241) (lf 87970459942926) (lf 83418980840616371454885892)) (node (lf 26941055082509) (lf 1116988374428614702) (lf 8707908159957497610334) (lf 26941055082509)) (node (lf 121510599237843) (lf 7379508360984463310872) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727060930605) (lf 98418102239244) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1270046982634954770) (lf 3318163) (lf 8560280123490093989908) (lf 1270046982634954770)) (node (lf 106114751783085) (lf 954873085252239432) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493337) (lf 7822320292945868685340) (lf 123709622493337) (lf 123709622493337)) (node (lf 2023635) (lf 16577708126) (lf 2023635) (lf 2023635))) (node (node (lf 10625756967207516209176) (lf 13087801408) (lf 765702101975515172) (lf 10625756967207516209176)) (node (lf 8389140539) (lf 136352529055856) (lf 8389140539) (lf 8389140539)) (node (lf 53332690018385) (lf 9150611973642008690728) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114816699) (lf 891787498379329544) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740205152082650513412) (lf 1157563659344150720) (lf 999895880608120844) (lf 9740205152082650513412)) (node (lf 57727112224777) (lf 107212987826206) (lf 122060286967896) (lf 57727112224777)) (node (lf 44535120453641) (lf 109963645616186) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498665) (lf 8265105225299742343240) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822230218758660702340) (lf 3440943) (lf 122055320911886) (lf 7822230218758660702340)) (node (lf 129754184655012) (lf 1026927929504596020) (lf 129754184655012) (lf 129754184655012)) (node (lf 122610110882003) (lf 7895918118056491204636) (lf 122610110882003) (lf 122610110882003)) (node (lf 1648386740367253606) (lf 972855590743597070) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 2214830093) (lf 3244399) (lf 11811553306) (lf 2214830093)) (node (lf 1466515) (lf 1008922874092453972) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 9150548916650155622428) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 1062968271328608344) (lf 8389566517) (lf 8389566517))) (node (node (lf 1008911880453062808) (lf 16644595832) (lf 792726998274670634) (lf 1008911880453062808)) (node (lf 8388976669) (lf 92369446043676) (lf 8388976669) (lf 8388976669)) (node (lf 106390194929471084095537184) (lf 8265105209906579554348) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131228) (lf 720654007852449804) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597573) (lf 9445881521099734106334) (lf 1153002877057400844) (lf 1597573)) (node (lf 95119098552483) (lf 1134990678310223896) (lf 9445705836725881471018) (lf 95119098552483)) (node (lf 12819325103) (lf 117658348077086) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 8412553066105004310580) (lf 15504023779) (lf 15504023779))) (node (node (lf 1171471) (lf 3293453) (lf 127550328799244) (lf 1171471)) (node (lf 1044931881915957384) (lf 1116999921246863400) (lf 1062958370958999622) (lf 1044931881915957384)) (node (lf 1925339) (lf 126457259802696) (lf 1925339) (lf 1925339)) (node (lf 128108608659657) (lf 9150593983432754987092) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 18143619768329) (lf 3350935) (lf 8560009907512451268628) (lf 18143619768329)) (node (lf 96218744414351) (lf 107214866874426) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348761) (lf 7379472334386467536924) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926084202577) (lf 16577200160) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 52228882915351) (lf 3416479) (lf 129749620490266) (lf 52228882915351)) (node (lf 1368215) (lf 1135024766928781398) (lf 1368215) (lf 1368215)) (node (lf 1008927827197329564) (lf 7895981169550786134046) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023655) (lf 666607513386516488) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1409392645) (lf 70926889590897) (lf 792721498568917004) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 900805696709787676) (lf 1062946276331094064) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 138549740404776) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008067021611234) (lf 8265006138411358617658) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10134659219) (lf 3490073) (lf 1153049056546455564) (lf 10134659219)) (node (lf 1417261) (lf 107213927350316) (lf 1062977062656868432) (lf 1417261)) (node (lf 14698586323) (lf 15301738596) (lf 14698586323) (lf 14698586323)) (node (lf 15906726115) (lf 1144050653250650224) (lf 15906726115) (lf 15906726115))) (node (node (lf 119307817394325) (lf 3342673) (lf 122055723565076) (lf 119307817394325)) (node (lf 35737416622121) (lf 1026927930309902400) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622509781) (lf 9371756723147742019612) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007733) (lf 1112510066051481648) (lf 1007733) (lf 1007733))) (node (node (lf 35736342749213) (lf 13087522846) (lf 8560081971703559094304) (lf 35736342749213)) (node (lf 4228341787) (lf 1117018065000661092) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862815) (lf 8412616109902717845544) (lf 140202833862815) (lf 140202833862815)) (node (lf 1121531563521933528) (lf 6494019600652427411464) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13355786375) (lf 141304358969569) (lf 792726996127137804) (lf 13355786375)) (node (lf 11745419399) (lf 1144000076588236828) (lf 122059079008326) (lf 11745419399)) (node (lf 127008023060679) (lf 116559910174766) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 1008911877164236864) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339626131) (lf 3260709) (lf 93468018163726) (lf 99516339626131)) (node (lf 59926672416781) (lf 1144021519413788718) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237781) (lf 900803495874592792) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104127639725) (lf 974860) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143888236557) (lf 3514795) (lf 765699900402040858) (lf 18143888236557)) (node (lf 864788446912544936) (lf 1026930675532202056) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 136904298930377) (lf 8486403079600620503068) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056371) (lf 15972810803) (lf 2056371) (lf 2056371))) (node (node (lf 106113677910169) (lf 14228676692) (lf 8707655926492527198244) (lf 106113677910169)) (node (lf 3959791645) (lf 1135043454868357240) (lf 3959791645) (lf 3959791645)) (node (lf 53332689952801) (lf 783720900679024684) (lf 53332689952801) (lf 53332689952801)) (node (lf 2072701) (lf 972852292208951304) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 13288128524) (lf 92919001325703)) (node (lf 89464347826474012186542088) (lf 878297596123529256) (lf 127558113624156) (lf 89464347826474012186542088)) (node (lf 57730333810761) (lf 12483166266) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 8412724213885960978504) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2080579607) (lf 3260721) (lf 8560181040999756775438) (lf 2080579607)) (node (lf 61026184060967) (lf 1116991672963498036) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311441649815) (lf 9297870667660967264284) (lf 119311441649815) (lf 119311441649815)) (node (lf 1648386740300070958) (lf 891811142442729492) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 51129237020685) (lf 3342703) (lf 1044931877552914458) (lf 51129237020685)) (node (lf 93091568007182266614972436) (lf 1035944475614822484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810525) (lf 9150593952646429409308) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 1112516666074136668) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 17047249022) (lf 108863060230186) (lf 11208532131)) (node (lf 11658900732827557789724) (lf 102265050841116) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 123710025212121) (lf 9371954890327439704108) (lf 123710025212121) (lf 123710025212121)) (node (lf 1139548161054703836) (lf 78070694395916) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1597575) (lf 9408965512754617893054) (lf 96760244682764) (lf 1597575)) (node (lf 125905692565667) (lf 878288799225069596) (lf 108863462883376) (lf 125905692565667)) (node (lf 17114325167) (lf 139648580960286) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 8265006135112823734324) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1215997190170861574) (lf 3260687) (lf 999917870841004044) (lf 1215997190170861574)) (node (lf 10994520702001000833058) (lf 810742500255236140) (lf 8560289158177139441734) (lf 10994520702001000833058)) (node (lf 761937) (lf 139651399532616) (lf 761937) (lf 761937)) (node (lf 128108608430249) (lf 9298194964217533874272) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 48930482233353) (lf 3547567) (lf 8117306064141126238228) (lf 48930482233353)) (node (lf 131403384971407) (lf 1135014320964337722) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287332425) (lf 774704905331245084) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129722695761) (lf 12013830180) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 105014166282383) (lf 3408255) (lf 999917870841004058) (lf 105014166282383)) (node (lf 4362543157) (lf 123154631360608) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 837756399626174494) (lf 1826911) (lf 1826911)) (node (lf 113643749955258445950943320) (lf 666607517010395144) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 11074084997) (lf 70926889525313) (lf 999887084514967564) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 963856091493089308) (lf 8781623053369664536624) (lf 8412526040113556504708)) (node (lf 1153027620231053472) (lf 102266124582956) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008067021611172) (lf 9298059835337991585850) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 29139004497941) (lf 3244315) (lf 666610815545278478) (lf 29139004497941)) (node (lf 59926672416811) (lf 1135014320024813612) (lf 1153052355081388112) (lf 59926672416811)) (node (lf 8043744303020015894674) (lf 136354877866086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846282987) (lf 98415418146824) (lf 16846282987) (lf 16846282987))) (node (node (lf 972865490711134356) (lf 3424599) (lf 891794095449096212) (lf 972865490711134356)) (node (lf 62126769446957) (lf 107215269527616) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622509769) (lf 8264979100320919928860) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007699) (lf 655411) (lf 1007699) (lf 1007699))) (node (node (lf 53330676293663) (lf 13087637548) (lf 122056528871456) (lf 53330676293663)) (node (lf 104466155454634) (lf 1144039662764933220) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708973726) (lf 7896161319033439420456) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 8389615675) (lf 8560081958509419560968) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355901063) (lf 141304224751809) (lf 990885382684229644) (lf 13355901063)) (node (lf 1384489) (lf 810734803673841694) (lf 14496235600) (lf 1384489)) (node (lf 1035945575462789314) (lf 138550143057966) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266394278) (lf 1116998268758130752) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108525703317) (lf 3424553) (lf 96766553096206) (lf 117108525703317)) (node (lf 97318390292645) (lf 878307492533633076) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070630109332) (lf 9150539907251877609496) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 138554371817644) (lf 135804182265868) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1946378261) (lf 3457381) (lf 990879885126008858) (lf 1946378261)) (node (lf 105564995944616) (lf 109964249923656) (lf 105564995944616) (lf 105564995944616)) (node (lf 9150593986187843240136) (lf 9371846795140289593372) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 9224480056518695862450) (lf 122057803939920) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123705863938201) (lf 15033983072) (lf 127554355527716) (lf 123705863938201)) (node (lf 4362510365) (lf 1144052853146370172) (lf 4362510365) (lf 4362510365)) (node (lf 70925010313297) (lf 9297969755648862617644) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672658419804) (lf 8560262102494514708488) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 14898937868) (lf 110511187370117)) (node (lf 92919941079177) (lf 878307491728326696) (lf 129757271130206) (lf 92919941079177)) (node (lf 128107668906183) (lf 109964048269376) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129454227529) (lf 9371954905720602493000) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10268893331) (lf 3391797) (lf 8707908115977032499214) (lf 10268893331)) (node (lf 61026049810447) (lf 1144013270727770164) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798002144061571270) (lf 7379454319987958022172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139654017663206) (lf 135801094881306) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10738704532) (lf 3391859) (lf 14496235546) (lf 10738704532)) (node (lf 134152566751380) (lf 1135023663659057236) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718556701) (lf 1026906484464451612) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549861) (lf 1112519964743286878) (lf 16980549861) (lf 16980549861))) (node (node (lf 15235113123) (lf 900803497686532120) (lf 129753781469226) (lf 15235113123)) (node (lf 4362592303) (lf 117658213859356) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179297) (lf 1116987273641852972) (lf 123710025179297) (lf 123710025179297)) (node (lf 115457138711704186634747966) (lf 1152999578522468364) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))))
set_option maxRecDepth 524288 in
private def p39762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dac011877d002208f401080190ab6155c0778a0301162d4406180691f353e760348f9ca7431f241e353958eee1eca43dc87b137125ee4be897aa7273e8c40d537582e2440a43dc9e910f627b49ba89cd106627d29bad3750ab627d441889dca6eb4dcc9ba4ac194ae2b041eb8b20a6eb26b44fa8831104a27744f8854d0aae27440348acf1f2707845ebc59103052b3e4ea89ad004200444d880eb272603042ff81db1f2626d243dc87b082a10ec5eb9375159e21ec4f489ed082a1a6c35085510a8a277441e843d082a126c24c802100324e541a786dd2742074c2df81111f6d4e8624c85970fea27c29cac7950936008c00c870104ba207440c938527031d5c1ce4bd7a6ea2b3c43d89e917ae277441e93810f8627c29c0d373082a1e5440d8819272a4e8424d8701003200944b4938108760c3c1ce84f5135a27440348fcf13ca112c4ec53858042006427a9384a7034e0475f53958f2a105440d88190f5a1934329843d272a3d049d0c4ad13a14e5601080190ebe0e742779385833a04425ebd3730f2a2e8c2b38a130ad21ac43598b61107a1e1425a8617095a01a45eb8ebf26ff1f0c3af5373803200449b9537590f62b3c20a879513d227b42a48fa310361f0c4ee883d13e13e8e24c8091004a008c00c80110b7e337c0eb81a8959f4e9400c801126e621ec5678f97882a10f2567c5ff03b607844f68021002215342ab80eb135a27444ea89b5136201a40608f9290f71e544f4849b093200940109385272a17fc43d85570a7e152c5a084bf107e2f5c3e1881b102e0e2c20f841b0e02193458c875f116b1e0c1e48af690f727a49c293a1272a4e942ff86050cce142456787ad0a9a15049bf88b510f62c9441f939916c522d69ba89fd107e4e6450b487b866206cc3ca93a3107e27f45948b2d075a1e4407c84b3024a22c445a888110f624ec47084ed04f2112c1228b39158a1bf420f881c9f2702447c98fa303323e5a7dbc795083e206c40e8757061e0e72567c79501262d0450986b316c20d0441f806917ae1f0c3bf881b0fde107c20d86d9159e2c641ab8ab9053a3eda9d2c55b13d94e8600c8011273b12149cdc13b01154e569cd89e88657281c5cd8ae916a60824195538593d24e6c9ce89e9270a4e843d6855b0a824e544e6883f27494e5620f879510361d5c9ca53a58bee4e8e9cc89f0a743107c3ca89e9168220fc5eb87c31032206c37e85f70d564e7e3bf9398a73b27a41ae939b270b27b49bfc55b270a155c4e689d106824dfc7de539b939a21244ee53998f861fca9cbcb4110922e8a9cac0910042006420f881d035e0c3c088839ca72703047c35391a20605c480050039f32400c0ad900c9f3305940ab91129f0f3e5c7cc81571f0d4e3e43e88b6a71b2f5c9b18b18a71716ec0d8538986d61e543e7875ea70f0da41be438186d20e029c2c01900224dda9c1ca07142e21044fe538193a24dfe03489aca6fb04e4045537b97ae2f6c4148b40a6f321045eb5377890a02229bac06913a14dce242808aa6e3267449d4fb18f862062195c0691f610ca6194839106554dbe35d9368a6db181409b936b82fa07ba9b4c09303f20aba9b3c1f704b922ae4b988aaa6cb12d426f47f986d60f043a6839c86f70da41bd47f58ff21d143fa536386d61f241e253618f32041425a85008f6f1e4c3bc87b6952b0dac1df4a8995122a542908a8292330ffc2178389263224629afc7930f6d18fe3cb82550c3a197a31cc6390e8e18fa9aec39105293ad672f8eb510523ada9adc85b082a206a9acc1d702854d5e219839c92d313cc230487790ee25a29aac29726a70e4421d44638886118a6e4c7930f71138e5ed8ba3106a2d0226ec4dd0e92138a6e3c7450eaa136a6e2c36f020e4be26e1c2510cc5337e08080ff0b7e12640164cdd99ba337c671850b19c9370607284de9b7f36fc6e38dc90a16370a6dfcdbf1b8a143c6e04dbf8a2a14846df4cdd99b633842878cdc99b714542908cdaa6a30244053534f84b2185c32f534d8ef21ec29a5c891132623ca9a4c091014a029c044810d083a4be29a3c47526494d164c888e291cb0c2c380487390e62394150534383164d060258098a67f129c961533d806a09bc03748eb90ee23aa99dc6b509394ce609a80e891b3253c46c53378ae21d7a99ac7ed0ebd4cce35a86dca6634c04150532f93262392996c04701354cae025932985f2026a993c09b26034c044725325809201ba991c2f505414c863bb87b4a63f265c4bf49219322248298ec8d31326221298dc38911fa4c664ce8902a62f1044197531585120222989c8e31322223a988c04b01354c3e1468088a5f710843e192faa61b0b9436e530b911e4c264c88898a60f04bc1ce5305932222ea981c8bd2603264c44d52ff912623564c088d492ab255c4aa52fd896613aa97dc7950b6e214c40d52f98f2e09441ce52f788361f3c1e152f5843608b401646298f2212cc3b884ed0c5224ec4ce895aa5e710040df842ea5e31e5437e92ef84b21992181c6e904920c0a976d2ed1d661a046e952ed8cd219bc6ea52eb8cd219b474552e984a2197a973c54725bd4b9627f8507020a15a2971c2510d3e115c33052e18cd2185431352df820a140296ec28507394b6e02f8466a5b3185432452d78936125496ac217044a00b23cfc78b0f3d33461cf83a919a1) (ReplayFast.packedGroup 6 0x26c409385f70356271405f8b791369049e8d693a71f2626c4092938d024e4ea45164127a74e04949c680f5235a3e4c2a593b700d22b849d48a36824b03d49d38a0f235a0cac0108011024a0784075854b277601a44dc412581ea283c8d6832b004200445eb80eb0a964edc03493ba81eb0cac1d893a7235a0084008850910fa049c5eb80f5017a03ac0918537087a104c53340f5a35a4e9c284832b076221f40938bd701224e34092812301ea03dc45b81af143922de048801900222d447c385f7011606ac29f8a66824b46b49d3850906560ec443e812717ae0494459c413087906d60b4815502da40a2092c3b10a1226c405f8a5f01ee06d40924127836607840ed8127024a02f407b938d143a02fc52f487d86560ec49d38a0f235a1e2c00c80110a1222cc45b887910fa24e44c68a0b09821d9c3d28a9114da07840428ace94db1304010801117ae03ac9c68a6c952320ac3458a9a94db1d9c2848a9114da2bcc9dc8577018614fc26484b317192de60da910294db130451693a91495282e8d68b7914162f5c0108019002203ac51d938d15ca02fc0428f8694172de49db88b710fa263419583b1141e46b43cd878b0032004428487810b1a152c045818314da20ac3458a570f4a282c3b486b315fe0da41be86330fe929b65e985370a96142445b887d131a22c4440893b07621e2c04893b9171a1e9407c873b09d6167c2d381ab14d94ede507832b153620ac5484b79937246b49d381db141e0cac9db8b8310562de29dbc8b710fa2634458888112760ec43c585090a9614dc53393b90f4a1cec9de8bd3171a4edc53653bd905627d29ddcb6710562d729dcc68b0d1e2d729dbc5a709d54ebe060818514694e9e4e68a0f06564e4e41789f4a22b0084008818301d529f6010801101d602440d58a35165227f45628a60941f46b4195802100221e549d387c314fa18142fb85910b1a4eb49ad80eb222a283c51a8b2913fa2b160da8ac4941f008400880eb108a283c5258b7903762b16060910294fb0cac8d693a70a1229f42ff85b7158a3e5c88a89fd27262ec60c08a35036a2bec5a84a2d95ca4ebc5164ac5908a27a253ec7c30f2a4d6c40d83fb0836108420f911514fa2b144fe8845141d29f653e884515212b1607b83b127221e2c5d888450d162c0c5628b3506c609149db4bb18f162c545658bb106c6091434293b78eca240a88aca61108a29b2881c091217644540cc910292070e243d28903276b26744c1531b875e1e2c98d53b393e220ec4e648e192fa23829d8cb7f106e2de29d7c0c116a14eb604885b703554eae04983c786d61f3c1e353a9817e2d429d3d3a70655299e07c80f714cd4e9e4f8883713d14e963c087f297572d244238baaa747246c4c3c989130d4e4e01080110f861fcc3c0878301dd4e463bf87f2a71f2774421882d17a54e363c19160a7174e3c4c651ada35a0caa9c1c82d105e2cc2573c09306d62b9a8d6d1ad13b94c6e13c87a523bb23844be898aa35b210c4f4516186d20dfa88fc8471679444e47f8984a007400c5d3883b1661400e41c884716892d5e21081a8835f104c0d441ab83560e4c0d74afb95f605dc0b0901896a32d5c5a84b638302293c0628b6316a121ee210887a9f6b293c57b809307da0f4c9c64bb9a2c20ee48d64b9b8f061fca48ec783273121fe43f891c96c715ec5d18559142603045abd00327212d46801910895f740f4889815d22bd2bb630b863695cf103c1df4a0b9f563e440b28fe2940316343f9487b812204349c5432b93da21ec19589b91402282a50bc7c30fe1282e47e8ae90f261ecc3bb8afb107a2bca500c8fd003200442ad8557011627ec5708069140e28045764a078f261de43d94a018d0e3f2247ec7930efa1eca195c793137221ec0118021003200441b887b30ef21dec11e832b0ab6155c077808b140223f45058b5116ad23f6104931b1f3a27fa195c02306e2004443d87930f661de411e877b0eee26e4503832b16fe20f45bc432b90f626e419587930f661d843bc87770ef6008c1b88011047a281c573874511fa2ee441e8bb091fb12642ca84e50f261424104931b11fa15745b1882716ce10549c948fd84120e841b88021002203bc47e8a17107a283a47ec3610f2203e40618377223e23f42e688811f69281e008837100422dbc5cd820926362d4c2ae80ef140e3e76061911a95cf477457383e1174d2b9e8ee83a10a1221045738bb904123e749c1855d16c64c6e34391de9f3b0d8407c80c3038a0ddc7ce8120a3d7265c45951dd893216545948b31166a2d14104857923b93ed649d92fc9f434dc44584f9d91fe22ca7cdc6170cc123fe4cb88fe97171f3c40d426587420d84137826526360dda5c3c88112060e22195c87b0f260cac3d94b739236237e4c488de96a3030c7ce4961933a2582573cb7f10822ca2195c9b910f6126400c80110ef21ddc3bd877d06562b945738aed15f615142a0854901162b84574859513f601a434385791fc50cae011877d00221de411e877b0eee26e443d8499004200645a885450a821524045859501de0cac5c38a0194022dcc5a6820900d21a1c7da4b87970e08245058bb916ae030c2bc80691f412e1e5c38a0b142e27fc2bc868723d52e1e061911f1f3615e40348b6296a31ddc4dc8b9516a22e1c41e8b8c96a31de45c582090ef6)) (q (ReplayFast.packedGroup 6 0x440758ae1169a28dc53289ff0186076c88c901502ae4432258c0250032139423380111f26008423486a90ab603ac9c684b115922bc45ba8a0d0dd62206061913c90f30d441944181916a2a0407a849b004a0064440818114c24bec5a4882b16821a9c34e8541164a118459c86ff165a12c622586e724b5060644088b5150203d424d8499012602440128023004200640c4818116821a9c34e85410d462c942308b39165a2a442258b490b8a169c92b4181910222d454080f510562d243e181810f0228020c0c7c30cce142459484b1165a03ec0c0859f0bee29b41d28b9b15b91316315875e83032ca42588b2d096600940108499097e1d9c3cd878b0cce14245678b670d3e1e0c2b28add074a1e944c28879127213142658577017a031451a81df030112c63b387c30f2a1e2c33385090a8616cc4fe881b141e2b3c1d883930ca21e942838985096221e449c84c5099615dc05e93ae910322d45408021002214245878b410f1620ac5a487950f864bec5308a2d0e8e1d843c087830efe2ca456e8b35074a19f43d28983110224ec52d881b159e0e44330844914fa2cb42a189fd01de030c89c4a7d81f612cc2764a5b8b3e16cc52d8b2c945b4bec5308a1d16062c3c5a08a2d164a1a249cc8591146a051c8c24a2d8a9615644fe8a2d0bee17fc88a8bb0945b152c2ac93990c0a164453e48b5950203d44228b510f2a1f0c50e8a2d272a2c645b1854b0ab22de440d842114e222d45624b798bee17fc88a8b78958b1e549ca8a1316fa008400893990c0a164452780eb15892d8e3ca8a2d272a1f0c5b18251171a18142ff881b084229c43f98b6101221dfc5da867f230a43c40cc927c971b2d8c5b08a1d16321f0c3ca80250042006400893ad14e22e344b484611036283c29b854309e20e2c32b8b7d14261d7c0dd878315ee03bc0619102971b3e6c5da867f17ae293c0db814722c52d8e56785ff0b6616dc55cc01908c602445b08bc3172229c4339844b238646340c590f6945b1f0c3ca8499004a008400c8a2d0efe1a8c34c86a516c22f0c2318acf0bee17fc2d987ef17221b64319862b08962ae45b1875f097e13445bcc12717292d8e0498f211db60b0c7914a2d8f862e342ab854b0ab21a7c5be8a13159e17dc2ff8b79222a06043c18b6314592b3e3e1879509362b3a5c6c49b0932024c048802500460084548869d143a2c6445a8b8c972b06045274b8d8f8628043e1879509320244012802116f2206c5b38421097e29c42a18a1303761fcc30290cf22b606648df4b798bee1fca5b3c7c30f2a206c507838b0c9a1d7a548c7c30f2a187c35487770a9a150425f8a910ebe1fbc1c585f710352d464198845150203d424d80190a122f6c3c987770f661a9c34e855b0a9a150458a866716ce118c37f8bc914362e0c5cc8bbd0f1e18543b884b3089603e4276925b12761c2c440895b0c492cc6126835106492c563c986a30f652c3e3c9939495f713cc2df4ae9899e1d7a572c13701d12abe00c8011153704ec0434a838eaa1fca540c0f515020da43c1837d0456088c24d86dd15361fc2540c09301ea126c24c8091004a008c0108a81155e2a0c3bb87930f661a743e187f1152212fc2778acf9036283c55ac41f0e012abe4f680f510fa4e3c20a843b06a62aba43ec87d173e447c5e6487da72e21f44218b30955f024c9b18aaf16322bdc1e88ab8955f2abc4218af3162a0f4455a4aaf961e2ba41e88aae90fb21144238b9e89c721f42714a818f022a042c987f315371f0c5414a87a71e2a1a541c9dd13ea20c44f44a818f02024c9b180f509360244012802315022a0c3e187f30fe2133c4f68a918f2a1ecc34e86a30c3e1b743af838b071a2064380834d06492a0e5488a83161e2ba41e98a4295232c8457f83d314ad2a0e4188a8315e52a1e5d18bdb10622f32540c09326c62a04541884313b92a0e58a83d314952a06574884315e529e6072859694db1e2c3b392fd0f4a299e9da893a94bf09cc1c4931911b5296e07d92fc90fb4e0c5d5432b95fe03145c140f581ea46b20dac1792051049e0938b5081eb03d419581b503be21f40bf4a1d88364eaa43ec1df012228740d585430ab2153c28480bd01ba04e443e87670ed22b9243ec87d0f16297c5418a81150e296c25980fb14ce21e449e898525fa13b43d284751f4a06347d64a67927213242bb818294bf21f452f81830aee16443c58a670966132449c8879130a4ee43d24a67972a20dc5c64a5f830616449d84a1d83be17dc0c1487d875e0e9453c41b5836a03d42a185590a9e21f41954a0f8f2a1f0c40b487d8a12276443e89b8941706dc4e6487d93a227541d784b30ece1e2c347887c916f440c45b900f02ae442a45bc0910322063485c487d8f4a261443c8939099510364c28265932e24e20dac0f5136206d409385f704ca10340b4915a881b02440d5901920563fb40c889b484cb05540ae9038836b00942ac854300321184302813b036a09948c0815d20f909960b081772046409423789d0836b06d47c781611f1106d60bb815d1f51049e05e81b515f503d650780f513e904969c5812281eb0cac07a882313e103d64d691ad274e3e4c507832b0f1614241d880f5024a4e3409381b303b627143b489b9136227d44da80bf081a03dc132812127161e92093d3a7024a4e348d68f930122) (q (ReplayFast.packedGroup 6 0x3b3c7f9905720de0ee40cc8a6107ce29cc1df8b1c94c3024c5308b03077f10641df4a8182ce29d60b1906c94e3128c8b84a69882a10ea443c981110d282e5058a3107b22892505c3db07de2a8a271cae70936024c4f889c907aa0f644e289bd03870b9c17582310db506f619282590dfd06060de89f1030206cc22081c3030206cc42a81bf15ed070e0de89f1038606040d98861157226d20e1c18103662bc40e189b103722bfc4ee85f90881070e5788181037a070c0d981bf13e2215422041c3830206f47c989f0837f12642e08a5b0b7906060de89f1037e06cc0c08a0b0936070c3818a70838727340e18509030206cc0df8a6909c648bc0488499035616f408681a908320fec2cf86670f5e27d44e489ed0f1a1f041d588010f4e266e9da899a94e306cc04881bf035612640c08a690b7a070c279810d03520e443cc8663036606fc0c08a0b13ea27044f286ed2459070e0c081bf14d206cc0488499035616f408689dd139a070c0e289b115c226b2271c82109c605945094a69837a27c453481bf036602440d585b51416060424d8a7114ea48bc42e870313da26b44ec89c10a3a2c6253ac821142627f2534c1b3012206fc0d581bd13e229a4538c5fd02ca48ba534c181037e06cc0488101035206f44f88395035604fc534922f0bf22bfc56289b094d3208499089fc9417024c0488a80837f06040df8a0b139a48bc0de849914d22bc42e289f5105e1e6452b89ed13e2150c9904a6994ea29cc417816514e2284e3c99320941706fc9178181093217045788a6914c220d453a41bf8302126459481b315ee282c2fc8182830306f40d981bf275a27a44f88853142606049174a138366284c3084b198126024458c4b298b822bda58cd1f121c60bfc91f4a5b8122104c0e0c10d035106fe52d89cc837b07044ee81bf163206f44d64b1995ee06fc0e089dd0fae126458c8b210a7a16544ea857924492c8624c8fa3082a16f258ccaf7165207040d98b2116312bde0d9809103562bda0dec1b3037a26d4596c41308712c8659080df027d2ca60e087d7093226c42cc8afe9643009401180110032041466f4b19838227743eb84990b2a27542bc923b0bce48c20dfc1c1012206cc4ee87d7093227344208a5b037e07140e1922f10d206ac4d689b10b7a04042a48ae1958a04fa0e0cae103822732570cae103661102570c1c115c2273257fcb19203e05c48b94ae195c206cc4da8af10bf2060c57389b107b62722570c1c10366126c0498091275a06ac2da8ae10bfa27d44ec89cd0826218c0d489e913da0e5c0808325135a2704381851d0dd648fa570c1b303822ae44e641c195fe2b840d989b5164226b40e0818313612c860d98091020206a420c83cf13912c660ab815b20d926764ce899a95ff2b8421181b30312060c5054ae195c217e4917883f13d12b865708af7936a2bc60488af122ea062c8724af1812206340c890c695c306cc04893ad035617e4917882913e92b768018b408f671e4c3d94ad58332052a567c393087d2b260f08440958b024408080dd0352271420c841313922b061e489cc9573104c21f4a91a60a223a3dcc6a70f712a0620e8325072e06a253ec04b08a20264532c9251302227252dc1b3004a008c0088019012206fc0d585bb084206a466f89dd038a26b20dfc9b5037e277252bc9b5037626b2516c139010d242e4ce890a943710741924a138b22282e4d88a0b13692836048903f203206647f74a0381264d8a500c19922b527fe22089cc93fb27349c989ec93f70944330416582ca27a249dc021002204dc0754165950205942a687810b1a4e6449d48b788222cc2258c2230db90df63c084e082cb060454081650f2a1f0c20a935b065717fc21e416581ea06045408f930936024c0128021003200440b28b0f06560da43c1938d10f24d8c1be80eb044615642a181e30dba1184220843d0fe209f41ca84130ea61984560882b15710cae7c988810122008400880f1096218142fb81ab13f620ac19588b714e927ee04881ab16fa2bdc53880c5116d12c601080111f2603c444081271f6a078c7c9882b0961059607a81650d4624ee9de89ec9103293c4158a5690f31dfc1b4822b06f9059607a818115023e4c010801102ca20ac52b84b103c621e407883690f060df4145844090f34e34195910f2012055c88244b194ae024c010801101d64e3457f83d326c62c820b2cf9309361264049809100420044440818913fe1bfc49d887901d64e344fe86a70a8217144fd816517062d342588b6a93f7126c37f8f93146e295c2588a3e82cb27ec45b81b3140205948838717221905960cc81649403454c38b914493f7030406289fa82cb024485d8feb0c0a059486049fd80420044075809117b62df45278a1316f227f4060910d218606648a949ff80223e4c04880210d3a2df452789ff01d6284c5bc80c1226e44140cc90bc93ff2f6c0c484990a86078c5c885c50b4e22d68c1907f02ae46fa440c09111021a7453881db082606ac0d4810116f122060088f930936024c04880210dfe21e449d80eb271a22d456a8a1b15fe2e0c5e486e9110122d67c9893b13fa22d423486a90a8212c4010801101d6280c51f8b6b018244f24fec6eb0dce2b2249dc55b0ab21aa245acf930122008400880eb271a22d42ab8a7116f2076c0d548b58042) (ReplayFast.packedGroup 6 0x4f2622893c78de24f164ba8928a78700fc1448084a78310c49c750e5826a43929dfc31526a14ef63288700a777011c04c53b7a71e02129d0c12907394d2632986aaa5fb18b4326861ea5d70c5405452e580ba02aa96cc65304b92d363608b83169a0ac26b6cd750b4635b28a9c28d01153e660cc8ad5000e02627c7c65108c53b3e141839c9b8301740524cdb808e223c984809a9663024c02b84432751297e0188a5e963301449a446298a1a18a2536c79925c926ae2878a6c932f12148a9499581263b3a4c9c093166126463c78b18931305747cc49818f1237024bfc52f19b525f63c792d88c971e3c32546498f1e19221dec363077913ae3c884ea92d71e4497e47a38f161e8a3d3c78b0f4d1e863c587a08f4b1e2c3d244ed8f2213b2400c78d1001200e3c688028fff1e343ff49578cd64baa1bbc36106ed247e1b593a0922f024c7c748b9923e22e21c4c989071123b648b88ec918b245c46248a3922e228a006c9930019234e4c988d29283255c4a0495f92fa257a4aec99712fd253e4cb8994928f265c4ae4945929e26aa48ac94f122903f64c080fc90eb260443a492593022512483c981124922be4c8896a90e326444a34389920e0e2207ec8af01f90036438800c90eb21d40065385812206aa3dcc7930f712b762058adc93f71e5c4fd4af789762bda7d8c7951f614d6e0989384940f1a545034f9b8f2e3e6a9a7c79526b54d363c9934ca5df1e5c9a74dc38f2e370a159c09305650ab604982ac88cf110c233445f8886117a055c09101554b6e22192da902f1e5440b4cd1875633421e2c36b0789207e3ca881e90331e5440c43c186d60f02158c09305610ad604982b4855f024c15744bf888a12fa3d8c7930f6120763ca881c81770dbc05d47b58f261ed2330c7970cc14ba63cb92ee8ccb1e5c332465d8f2e1972973c79725d1197e3cb865e8cc71e5c331446588861192230c44308c1187e223861e84030db410052e38f324b8a054c0910151029604880a4a5bf1e649734bdf8f324b7a27fc79909fd141e3cc85068a031e6428045058f3214125b3c09317bd1d463a88b6682cb20840b240f5904203d29b0c53d26c14dbe171936ea76b1a8c3db53b38b5a25ce4b8894b92e6252a9d8c65b04b94ebe16f9368a75b08dc9d5c78722c14d662b79358a75300fc0fc802c814704d487b82831652028c0f253a7861a0e724bac94f12e94e663fe86f28bbb15ac2fd85dca72f0c5438040a3965202442188351073a0164051531f826a4c7a9cac04104754e3e029938ea72710c4189835ca71f01541ce531fa63e03aa5c1c0931705297e5a8806d075a297a9c1c56b0bf616fa9bdc033023a01b298fc01b0109223648b888ca2a704ec047c28f011b0234007808e920b01245a847418092454a120c3890e824c7c48242398482005411c40a78122016c19080a6a6f31dfc3fb53598ada1d7a97bd2f723d62a541e286bf21c54c862428086a633060c5f8515da2ba229e0b788a6a2bb40ec0b1915ca47f23ac461495992b224261c4891f121148463d78568917b264c45e51eb863e3fba8e1c02701dd2f7e3618bdea35b1ea44374891932622428d0c4450939454e08f847300d940560189014a23f0dac97b5119a23242940b3902aa233058c0bd91a0a22b1f3440d510da6960d2a885c31b0739440e0778184a1ef0144872c03d0109438e40683230e05431e7d4813c87870dac20c83c2a07b047c0365019a03205bc0ac81732051406681e817b02ce406281ed03d02c6457a861cc8d190220b464450c186d60f0a0e0c41d0381140e3cc8502a177109c1a349659312259247dc91711f542e621d81eaa07f12d43af501584e24d1a801c5fd1f0d25fe4bf87409fdf1b043814fb5a3360ee49084fad803a08ea767c31f0d823b3a453c159204901d64c988a680e701d400080729f530e4c21c4fa58842206a7d1c10126b122a64c088a892a7261c4a9493f931224fa7c9c1f904793e3e22386c309393e2636286c30ebd22ee45d8991118d3e1e3d788649e4701449a84a618ad62982467c917119d3c8635f86bd0ebd3b6e21381ca9d9f0ad400e80aa927347ac49c4cdf82fa165a5efc1ff05692d163008b4497b720542e04bd790161c0a5e9c58b09392f3624e8bc9888e1d7a5e1c6c109392ef60fc8236921f264c4874bb5967207b25d8c135010d244e4b98912975700749a848cd92e62332471c8e3132223c25ccc56b0b812e362b5880b17192e562b58b8d8bf217025c5c09100a202925c1c6c105692de647c893496eb1e643ca85c496d71e643ca85bc96cf0e343ad865e96c70dc411e4b51806201ba460c97311812d360fc82ee969340e42f3907a968b202c2e04b418f5e21ba59cc43507392cd61b7836d005923e64a788f88bbb06842df45c98bba17242e785db259517262ee92af0b924ad22eec5d10bca17749544b318d761272594c19b033e0e7258cc24725b12bfe24b85be95ef04242804af18f2a106c5c5481b8f2a206a570c7c90fe12b763de878d104a1bac3ff437f86d203741bf4ac581260efe1b583be95734dec55c8b4510462d2255cc82f10762f7a17dc2fb12312a060368899913226444414a7395ba400c9bc8ba294e34ecc4f64a618bf616620c0c18114e2407a0c0c18114c2058c81b4a618932054c54085990bf6138c049809102c6)))) (q (q (ReplayFast.packedGroup 6 0x566e3fe85acab33139c227c04b089d565e35d82b2ab2b0bc49a85593826a00f42189481271e02dca1f55918092113a5b9c3a716e5563e240808b0a921182ac6c7650f3d562e12c865eab1301a434785312635094e0168b3504a60e72ac3c4b50a7a140a5b9c27916e610ba3e2c7c50f8e1272ac2c5490285560e20587feab0319ac4be557f801e007411f557d8646067c054557b85ea0a8aabcc48300ae3e3aabbc86d10d61ddc9af53af8d824ebaabac7690f4955ce20790c0aae3078421e556f80ba4d42ab6c7bd0ffd55ae02b84610a86021aab4c7670a5204849c587a2aacf1e0c3e490c126c6105c9b79386aacb14843d155638f060dfaab0d5611b7a36e43358db6aac3558434286791d015586744866f1d09557e35a86deaabb1f0c40d555b8ad61272975c30901261b049df92eb093a0074aacd4031705555e3e482b2a6d30b7c0fc84970ade4da4159830721815556210881eaaa712fca4155518c0654a257fcaff0b7a108440c554f8d6a1b6aaa6c8e11201551e3029546aa9715ac2df5549892e1b72aa3c4370f5e1fac4375545a5c223764a388dcaa87125c2cb54058bf25012a52c0332949550626784d5290954fe098839ca7fb4ff4441553d8f261aaaa41c6e30dba1f14a41553b851654e6172835eaa6f068405255358fd6181c2cc8b63892e1b6a066cb63019954ce0f9800caa6310dc1af552f914624daa96c88d126d54ae2b585bcaa531fac2ca5527912e223c46c892108a219d4334820eaa4b07cc1075523920e24c2a90c345013a547e98488f0aa3b17e42cc551b83220272a8cc01b0115545e35a8702aa0b1e1ca82551584fe4b5405b839caa270024037532182724c82a88c6210fae1b8298ed31d041d4fa623993e8aa1f097c1ac41a5a74e0694052550d8ae61b1424e550b8902021aa84c4850119541e45194b2aa0b08c49c3550385f2027258cc05708c62c64230550180ae110c2408968a9ff0e943d054fd85fe4c42a7dc89b117a052aa7cc47f1f1d53de221847f12d11f3e05894ca88371f3c20d8818a9eb0bfc99393daa9e706240e4533185fe4cc2a78c049006611d49e5940b294953be4ba88a0a9db062c9dd54eba97a0272a74c051274d539e326944ea9cb17dc2ca54e386e2082aa70c10d0a09537e143839ca9bb04cc1ce4bcd8fca52145e653a7814a4e9c9a8432186420c8c1ce54db89a65212a6cc139090d535e02893c2a9ab15ac2fb8596a2170c5c88553a7883a4e9aa69c03f00a24c52a68c4bb0a054fa63a0804909ce4fa2a67c4f9097d5336110802ca99706340a554c989ee0e72a63c05900b60e7249ec4b309d61324132893c878f106c1e354c5803a08f2096c12d0739530e17f947129834c0404e54bf88864ceaa5ec8cd113d4df601e937ca97700fc04354b982560e72a5bc061073952d60c58098819302c406454b383220262a58c4ef097d52be0fc82df047552b617f809ca9571fb426c859aa95307fc30f5461a8c21d7aa53c26f268d529608c806ca947093419354a1882e0cb2a4fc2f3013552764558894a9371df43da5409807e5022a4cc4e7290d39c63218e70a92f0c141575495803a51eaa49c19901395246074878901d5523e3e483c2a91b06845c5548b814e2ca45c554898c0e1662a43c6430899521635c94838d6e1d7aa40c0e901d61e249c3547f8f0e0e02a3ec0b102ba2b52a3dc237047651e631a9160a8ef1fac36f547588a20bc43208700a8e7108c1a5547185864f6aa37c4e7089d4f6e0f993daa66b12742cc86b9266951b69ac875f0d721272a35c09128b71ad4319945aa8d313c425f53bd8d6a4ef2a33d3e5113201aaa32c1fb0c9e187aa31c4f128c302e425f545f853230a2a2ec02704754e569ca916081e71144532931081db03cc00980eca8b74bf4a2754598d760b84157544d8c6a18bca2654578fca1d7aa2ac6d30939514e97580a71651514618f936e92c7258c4a38626a89f1b6c8d0c7ed0fca4d648d0875ea89b4d642cc85970fca2ba29fdc15d27f54c3635a930ca897221c036544983320262456c8eb1159511e170828f06b151162738c90a8870024228544180a207440cf819b287f3b3c042543d8fce1d7aa1dc7eb0db550e601c81f3012a4c4c991539385ca4e4aa03c2f32852226c448932f280e0252a1bc88f012950d63eb86daa86700c4a12930ba6160252a18c86f10da50be3e1881ea85b106c3e7881e898b18c4262542b8c2e197aa14c2f32621509e42887f2a84b0bfc996542386124d42a10c0a500b20e72a0fc30926dd4e4e01f828906b24e4c187941da60e4edaa0dc4fd02215066183839ca82f13dc08854158c661b72a09c1f90565504620b90c0a81f16ac4a58926a81b07fc3af540b9242220aa04c28d0109501e00282a0a80b202c2de52118c124842a01c7d3078550061ce93ff820e042c01653fda61202629fdc0b102954fe62cc859b0c0a137a998d331013d4fde00d8086a7eb07cc15053f38ca2117a9f8c05700594fbe1d982b2a7db0abc15881f1076621d445f814ea7d7188410753e99106248422753e7827602329f2c04726514bf60fd92fca7c718242b353e1886e07b29efc7550a054f76147835ca7b70bfc15053d98c82139422a53d780ba0bc405553d583ee00b29e9c80b10d54f460978ecea79f116c01653cd8162053a9e5c64308a1) (q (ReplayFast.packedGroup 6 0x475a296cf0d05aa146e16690548557311c6228515189502fe0f39403017e0a9c3f486af03dd02fe2b581e7017e500c00a82250a5a2e0c0d8831906160e3c1cd829305de1fac5b1862b19a64d6205fc1e70ad6124c24c851b017e2dcc20c82ab27fe06c2671c10700592dce05f851b03ce0a9c3f48b730b390a9e2b58493093256e40d8839b0216041c66e82a700592dce0f3851b017e161c357877b10dd1abe2b58493093210d421b81b10736042c083802d03f20a9c1778cdd19a62d8a05fc51b017e079c2b5849728060acc158801d06da07fc18e81b1073604349ac87e919a616743bd84d512fe4b6c04284890a261abc938451b83ce125c00a851b28060aca28dc01503ce146c18595588a37338c5b981e70ad6005429681b1021a0e6c1c780bf092e500c5c195350dfa0bbc96d94a9007e4d643f4859d0ef61354355848d0a35338e0f3856b002a14b40d8839b071e125c1198cd326b2185c671862b0e020c2c1774ce3817e56da670c4a324c92dce2b581e7002a14b40d8839b071e125c5b98cd326b2185c37f4cd38fd21e142ce4b7383ce15ac00a852d036204341cd838f017e125c38186ff2a6a0c2c5b985870fd24d643268cd299b340b47ae80b12021334e0f7885f0ac6148c9634b73892e1c0c17895350dfe15ac2ce88650ef646349ac808d0c9a4d7c26b8fc916e630dc6198da90d9230ba5b9cb73227201a46d48d9f17d52dce64e8c99192a1b246d4452d883a10645c1452b87fe0cdc1228b728a374b1c289c5130a3614ac66a851519b114ae28e85171cf9146e2898e6f19a614bc73a45138a26146c670852b19c5146e298852d1d35144e28985190a363392963d2c709424a9205fc56b03ce125c24984990cce02fc2ce87e92806569cadc81b1071e0e5c1cd810b020e4d6466e81ff2b560c2c01682b32b7656f433395bf10be07baadfc563090d56f633384970ac24d7c0f788550dfe185c74555bb844a0a4aadcc395083a337205fc0bf03dd246619b8245123155862519076a59f419c897c4a121ff128c84150cb8c4636da833d2671fdb12a483c40bfa1fe079c2b7856b092e124c24c84352ae6569c0d8838f0736042c083935919ba07fc159802d0ad610d40d8839b071e4d64ad5802f056e0bc41cb84370b0e199c0c4856d259e135c8b09561007e0a4c8658fed2b7244bc05f84a320cd02fe3968beb18d202fc6034feda17a128c7f88fed1fe609ac0af872d1a1156e6adc889b117a128c80490210162057c0a550cba4a2432c447913122fa41e40af8094a1974c2498295b9219642fc9fd8ff6ab73012c04f5561886e199c14b9560ab57195c96d55618cce122c2b38f110c2e5584aced59d1f8611d4928559d88da11ec7e05561985232643408c949c7f0fb41e98e3ea59f199c9af84df12fe00f402092db053212448d3cfcf22ab30a47448c98a1ff161c0f3856b09aa1e143bd8b63280621bc21a843703622d344bf810d072e199c96d848721fe0a4c14b803f2b3943fe04695609d5f498c0cc90ec99d345548d392cf19d243fa745d5ab1d15367e75780b11b3d492e891916f0162492a724d16f1c9202c48914da99b52469aa7fc76929fd25e64c38978a00f19e46c34e898d1619d47444dd38ce61a243468dd29e1b407c7f9900701623c32adbd2651ff7128c8404f5da02240b47fd8f5d215956d6251917ca1d756d487592571b3a45eaadac46d22fa498c6ce90ecab67125cad8c7970f2a1bfaab0cfcf2ac156be01a9291808e01ba93fc04101d13a5e74b9186a497448c0ae8e489e1b41bc7ae90069e0f3c1c78650f3892612641c7806316693a5e89d927f1eba43ca724d2271d26437a6cfd24b1d2e367c7ae8e48a4974a7c39390e724923d748944fd188d611bc7ef4fcf9fa23f3c23884751fad3f3e7e8929108fa3f3a7e8c46d08f611dc7e84f11892e216437f4f079e223c2478384e70b9e11ac737518d8d3615449af517981623a4a674c19902be33a2895c56b2256469c8bc872d232d44ae6d4912b016246340af8e9321d21cb487e518da4961cb4959512ba2561cb48a44ce999ee33a41ea8cea9b534554967918d21fd34ce2b58d331b523abc94f872724514a7e87d9147256246360588f5d82be3a4a757d1770e4e46526d4d0f11b5245dc8c683472a3e4c426d4d229068e23c46d49309262136a694f8d9d833236726b6ce3d1ab2051c6d44d338ad635b46998e4921da42f4875815f08da3562724c71f0e4243826b6cd6d0e3e1c848b84d6da20a36748c18d6d02ea4082717ceaf1c920f547174d338ad634cc6cf8d9d1b5b066489b4d9f8e3e1c848924d9d9b5a36741ea8d9e9a6702c40af8e931d2e363469983d51a853a5e38f872124653a4ea498e91a6062b5266ecb8316ce0db49ac497f8dfa2192291ccdd12fe148c28b85111d2d148e74985231d3525fe294897f0a3a3a4277bd3111dee3d74a3e8f06ab5b12a47aa4f6f89523dbaad5d5ab2b5a1a3433f8dceab5b56ac6ea86871d5956ae344868f0d063732745d5ab2b5a3a0c3428e8aab5b1a043458e84ab5736ec6de867d1b6d56a61a188f126124c447fa55a78f3215ac08681b128060e2c20e8b6726b14bae2b78493063e4bac0f49403169907a60f495731329569602e8968ab47015c23055a1886e04ec0f7559f809611425e1c093178556760858101010d) (ReplayFast.packedGroup 6 0x54c2c595a716c656b205fc63705c618ea05ac52300f645849af856d0ad62f7c3c992c7092e02fc35086950e02117c37f830b223e0acc38f831f016a4d6238fd2fd0c560bba05ac2b7092e1a5437f88510e020bc478887930ada02d4177872109be054c2ce40b58ada15ac31984df0b3a054c15380b51d8502fe8b092c7092e1c7c9ac836f06d60e3c62282b302820c2c05f82ef0f531fac5b1471f8c9a52a2291c7e90ef22d8c96742419682420a0f4c319063a4c1a05fc52300ee463203dc7a9095202fc03d82f1048205f40f4856b1d2d01ee03d8331048215bc38f47a980f60cc4120856f017e05f40f481530ad62d046d482f10e3f334c5a64523892612649d4407b848201ec24b80bf02fa07a42c5856b0a4630443d4877d194610dc185936910d6447c15882b71c92420c70b900b200a404474d871f1c5d385e9b4858b20963a6c1b98e171c420f3c7184e9b8c464202724c17d0ad612a425190fd232e45249598d9d83323bda66cd30526123e62651cca320d24384892923322e248dc01b819905ba3a6a651c4a3094241ca499c8c112653046120856f017e05f40f4858b02a615ac13083bb169a0bc47244523848201ec2b780bf02fa07a42c581530ad61de413083bb169a0bc4786852321c248cc8b8923705ba3bca291c56b0ade02fc0be81e90b1601ec3bc826104820eec5a682f109463c321ddd11f2ae621a2130c43710dd090603d856f017e05f40f4858b0ad62d8caaf86210f0e1de43188635056e0b8443781d32ae6098489185231fe641bc80f82410775148e01b916f1d360d9e913819921bd09860be858b0b12054c2b5826106ce128c6709131006e025444b888f11b24c141ba91e528fa45aa1bac26b06e608521b3cf092b6e434c3968c6906e642f2130cff504c20dd4396904d212a40941b3900a877706646084375a0a640b480890ad06cf06641b98c1084c331a45f58ca301863672120c373209101ee24b80bf02fa07a42c4856b1fbe31141858523258e01ec15982e3056e162c2c4817d02a62d8c2b5852322c20bc477e8f0d016a3b0c7fb8feb04823fc205ac56b1e1a3cd405a8ec92002406c120d35906e618ac1208cd8816b15ac7868621016a3b8c828900f26b202c41b9862b1eba09063968c68816b524c0cc8e931136002c0018367016202d405988bd11a63b147639005029a4d64109820f076e0eec30983a106ea09841204f35a12a40948bc900a9dfb0bc477e856b24953bf65b18efd1e6a18ac77693589e6b18842518f09a1aa43ec85f803904d60dcc04a92ff04293bf65b186211dfa128c8b58f09220e00e49ac8373012a18ac44b919511b209ac10a4f078c564d6277ec2f11de63bf401b8b6305e23bcc77e86210ad6025444b88d9094647947af837326b20854315826b253d3bf62b591369de7524c749889b0006224404a45238f321e4c2b185231e1e3bcc79a8edf1dfa3dac0cc82d31def00dc74d4e979d2e44ec05891869b3b403c6ce90009b533ff480990af22f240ba5a0c4a120f11c862b6856b092e4bf45a086a126b213fc78392f7054f3bdc01b8ef480f7124c24b80bf02fa07a47ef92c70566311418582ef00f608cc153822706320bc42c481530ad612640f6872125fa4d6459a8f6f21e6569c3288f110d6211fc22c8da89edf125c97e9359071e15b42b58fd5011a121428386a11fcd1c8624b80bf02fa07a47ef92c70566311418582ef00f608cc15381ed044e0c7418c82f10b1215b42b587209b53148c7b747218926126431b875b0c2e2ce478893b70e42017c2338d9f821200b2390c48b14da159c8d38d9f1b5101ee7ef8c45061602fc24b92c705660bbc15b858b02fa458417881e90b12054c03d92eb047a00bcad492fd29521bf432b886b0846074c245856b1f4e3364786872121d63262390c72122553e9e2b58095112e223c47c930921d24c44996809d1f4e06647e950e9ab5612a487455ab868e44ac390872721f556a6178817d02a615ac9ac95ad2b4f3b2497bcec51dc645e47614ef7812a223c98493051dee3bb2975c30b063215b42b584970926126411292eb26b20e3c8798b35052e194497b87af0d4e140422f52f78d52116423f8fe6a5d70c2c18c92fd052d01ee7ef8c45061602fc24b92c705660bbc0be91611faa01ec8c652c786da07fc9ac518d83f200fc11e4fd5807e15b4249849900ae2cc459a80bb021256ac9ac407b851a097c2498497017e05f40f4803f1fbe07e415982a7056e1624622831d06160bc42c581530ad6126403d875b29524e3c37e802d10d602b4211908d1faa3ff42508ff69fab3f547498f0d2b52408a7eacfd5212942862519262a11b12a482ac4a324cd01ee2b6856b092612649ac89fb071e2cd4283807b03da15847888fe78a463d1a622cc4519b93f7e2b78cd3878655cc0f641e9863e4d4400e8b8306d64bda05fc56f017e0c7c62292eb03d21fac5b1940319a633727eac4a1215d3f462478fdb1fce3f547ef85cf1fa2139c7374e9ba7f6057473ec8c1112a02526cfc4a919cb123c8568f912142423427390970b9e11e47374c45892e1e5c3ca87068a5b0c7c24b8bab055d02fe0f39403017e15ac0f3849705660ac4013801506da07e40ff82f106160c740d8948107360dec9ac87e92abe14b46268bf107da30f2296c52d16e70b74357c2d305b2))) (q (ReplayFast.packedGroup 6 0x12641dc816713924274501859aa31f229406e95d5231d57663c19386a41341742519208abaf229406e89b0abab058c4d855d182fe077cae88184914b024c452905d204e45843a283b9078a2722452c8a5231f128c8c755d383be1652452c09306e2044c45284a32281229601b80b102ba031c45293050946053c1dc9208a80f0af4a0355d181ba12648b095630f1216525bfd5d10af615f45bf55d1947615e452955cf8886111471855cd93be277401655cb90b229a2ae4c1dd218d4d2e1a3934b012928b601e8a2cab8f203c0d185c0ab8b4cac0258a652795570e37a89730b5157064518950ab7f0274a8f8346ab7b0b4c84150bb859a42eaaddc1f3264556e6140865526cd4d9629d9364ab5b09a4167834aab57447c2e1554d823a5532059c0b301ee052aad4c05d0059569e27b865b073956960f982a4a0270b34809554d88fa01caa96d3e505f2541aa94c2f3293e541ea8f8344a9d7110cad251eb8c860bd48f5487383e60d1443988f28b5b01742d652dba5b6026aa5bc4f32a55529e02b8088a8eb0ee4152541380964f2a9fec49500594f8e18a956ea78f04e404653bb8efa0dfa9d4c55b1b914d1e8ff82c721054bdea4884db01d54bae3fe8c9e9f5b003c7d652db914225d437952b3803a18fc231529f88ea190c228924b925225d43775237806a529a8f5d3c708a1470e01f94aea35b1bc48d3c8ed12ed465e02b8462a31b185c32e51798f3a326a8b5d40b00e145260248475268e502c9e5512b80a20a0c59480aaa227230c47582a4a20f062ca7581caa1fb09fc0fb8236a1e702dc09580eea1d70a241af50e98c6a18bc3af45ad926a24b44ba88710b5a16a40c484e50156119c17886410de9438e17f8522880b0d8c2028908a1a71cb425750c18c6a18bc9ac5069827607b2829c2e32825414635a955b222a127280dc04b26122484a3a809aa027109c1a5500fab32012ca83892aa00b05bc04a4c5b98aa31743398c5a9fe32ca40f64451809211427f5c1f905593f9e05281ed00b2016c59c4fdf8a6e14027eac6330dc53f4e0d08dc09fa315ac2fc95289f4f16d466a44cd8ad6264a263c4cd0e76131a7ccc0fb12d53e4e1d287a29edf1ebc9f14f5f80be52da7aec7fd0ddd3cd64c787a49e232f6c3324f0d8bca12ba784c027002a03ba781c041238608fa77ec2731deb47743d24eed85d63e4c1774ee389661322763d54d06ed3b1687f92669d8754b42574e9b8e5e12ba74bc44309393a2602e84609c93169c07d893c9c6304142814e2f8726050a710c04928dd385e6048bfd0a1e2ffa6f6c00f298937ae88983769bcf30242908c009bcb01040778027047937861e58c629bbf2f8c5fa80c317f9376e0cc93ba9bb305d46dec2d9012936a62ad8a129a6716dc674c4211039339662384ad188533766348c87079231da622c3e307d20f5c70846af8d5e2d0468883c91a292d0635783cd07a6376a540ce891b7a19c46dc499585ca557a4bfc04727fa01ba3d4cdeb1bd219f46f6475b89463d02357cd131bb20f7c6f04659858e0b4c16e91f48a5b0b741649056863b1abc83942a78fd246b20f4c1e91bce377c1e48de483d307a46f083d51bb507a61e783e11bb1035623c847324a102d6929807b88de497a021c49701aa010c3f4831d00f64bf43ad407b80861fa42c580d500f615bc24b80b5054e10d442a95732b661bfc38193590cb2195c0f493a1091645845fd8c6507a631ba153c07b00861fa4153858b03d50eee2d1893c816b01ec02187e9054e162c05a81ea854f15aca0195b9188a0c7c13040b588d2010c3f4858701aa02d403d856d0ad6125c42a95b30dfe1c0c9ac865703d21c8453681312b3a0a9c7e8431d80861fa43d487eb0ade15ac24b82ef0a5a0c74963839b072a06c41dd47a9892e0c2c5a08c448777010c3f5858b05de0eec0f5431d863a0aba1ddc7e90ade125cab995b3258e0aca153cc1124e1098608081b080870a9c05a80d500f615bc1dd886f086a0984aaf82e30f5256cc3c28cdd258e0c640f4872115024e84021426180f602d4130856f077621bc0eb8995086a108c2b582a726c2162406a856d169a0bc418c897f19a656cc0f48b39274204c496d84df09121e1435482971d163394674922905ae34ca669c0e519471e248b04c1188e64962540c4930932040e08180ff00591d6ead99358863b0c2c18e82ef21820aca38fc2ef05650a9e05a807b0b3a077443740d58e960dac622831f00f615ac06a82a7026e3d041c7838b03623bb47818f4d1e8e06642e78c18854f0dac3a58c45063e0bc42b58eed008e026c44d88bd1e063d3477a947d1da903563a5836d092e0dac159875b01aa02fc15b8c45063e0bc403d856b0e3e3af4abc8ed51dea05d4153471f826a3af2291c0471502026a071cc2f0d1632da06ac7a919a502d603d856d0ad6125c24984990f26148c96380b502fa04d409b812926be2f7c38f859d01c603540168c111946018c32893f30e021a843908b6319a73d042508f549947125c18f90e319ba0dac1ce4c11892e194c18c87008e3f125c42f885123d61c0c18e81b103d502d63c9852300f6125c05a81310e3e4d643908b671683447c381472186320c741ce471f8a4602d43d7875b0f264b1c24b836b056601ec2aa80bf0ad604c41c58c45063e06c4178871f0b3a217c0f5471f8ad6) (q (ReplayFast.packedGroup 6 0xee4abd923f2c2d570e3fe95c2ac7706342d556398c0658c2af4cdc12bd255bab1bc2f50de158d6216834aac6758c43f49358ac6316642ce84d526b158be0b781caa99b10ac0e5537582de05d4888515f8122014401f8b34931326249ba816902ee457a9bac98926ea442211ac235299958b69c68238a8bb004ca2e4cb5996a32dc3388cb8ac570b1c16c91ceac53110c24589d2ac4f125c36f562580ba37040cd93a6ac471e5c3cc805d08cd586e1728633051654f411c83692c35588629d961f896a136ab0ec311033e02aab0dd61b061a0c449df561ba6a202a41ac8059033e4b728e5c13521ed042e18a96092afa1ad4381810b06b61d5c21b881aa22f1aec17086dc99c7472c0bb911681030204ab78311061a37042218051012200f4ae38b3529d257fc3a8c79708cd0206ab783111b82484c028828f19c6020423184610ea2043497c4ce3851e55bc188830d1b82110c909805101222cd458c95ff08ce1e5c31f8ce2a9b3014401e90f729b202227efc4b51fbd586636d84970b29069602881a4ac2f06340a656158d760c241585613820e040493f561183f25042b07ca91029d58360288bb0a8230acca0882aeac1713c43af5609834202a2b03c017005608dab02c787270d50863a287530c754efe594942082170c5435a9397277e1c0c1ac80a90216108497c55ff8f3204341ce553d8f2e54f2af3c6dd0c761dfc36f4ce380a20244767808119c5571e09590f6a8471ff466252f780a2508a622c10925ed0bee16382fa86eb00ec1ba4b41988a2d02ac7c0572b1d55a61d89568aad71204ab55439857a50e2ac2c2e52bfd22960a988a49de31804ae34dd3906e3bc206ac031200902d606a80b480f711cc03d4c1188fa3042540cdd31501010e3038042aacb1d9cab2541b80be506aa0ac2e5282947c617195e6a1fb104c8f850c58a1643127c9c6691f2543ce01e90f28f1b00fc87e4407880e1e32abac3a52ae952c60829584a95315c4a5849918cde2642829c6bb20a536a642e8da88d871b0ca545587820a561a97ec6bd25f92bde3cc8af6962b1de458a56039992323441d8ccaa72b4e5411c5601858e2a8a489c2ff0322244aaffc28f007e18cc11c930d047607dc0fd86e30fd6580400e95feac03120c242866529361aaaaffc6ad0d661994ac78a12abfb0d8c1b282c7054957ee2168346abf3104419655f78d761b7a97bc10509ee13ec97b4969888625a255acab50dfd2c0e01f8b02aa1b024ca8655f58c2e1a6497355f38bf6165aaf8c48126f957be2378450a9cb15aca7253d1abde021c9e88088abdf015402993071d9e0232af6c5d309ce16aa5d8c03d176157ae09a93c2a62b00fc98a5321807a014499055e9883a0c9aaf3c03f051a07e4319823a9537014454d55e5833e537aaf1c13b090d578601e931eabbf190c65e55dd82360722aedc0b12baf0be474948d591aa239aaeac0d3005957462c1849ca7e713cc23f93f2a9f30174a7c550f808e52caa7bc05d29ed245e48b875e979311145e447cf831202920aac1550f9d333e0628ccea9831b0415840c98232055406453d58ef61ec29d7c2f12a1d239636088e4a6631aec15752ff896a13fa90ac4752795484e02893bea4130b3c04a520783e64cc28f8c1d708794746154918f882e247a883c44300c24f5237dc6fb0939436e18593aea19b024c5dc50c58b463e627dcc0dd2ba13e4e12486e912f906fe24c81bf03ae17027b9c3af0f413dc626b9160837b126c0498091037a0ca27b4c10d03613ca607c81209e4f0d0478cc845245d3bc63b1868b0f413bbe42f8a12974f03740bf4b6f8126024486683b921892d163b48f9296070a2411d4ad98eee1ec2562c41f10391ef63de880094b7105c381415b82b6441a501cb0315b20f8458e49d98c661b6a4b5d3450545250e145835e9233253c4c24913a9824f6a059c0b320f52426510868b149d23be04881ab0932296c43088550b791e363e0880088a71e1c1158380876f128c92f43898efa4d7a181c77d270d0bee0b183b9012a0fdc48988948387126c17286de81cb4bfc10540b3a2fe0394049809101663bbc86d8ef1058e0ee44de89c914ae1e344dc40b385f62dbc4d880e5135a45fc1b8849b00220064049891908462b9c5bf89c913aa0edc50182b714ae02144dc8fb9075a01a40188047012a225c4478915260a248466c83f901661f5c0e189d101263c9c7948331069e27044f48245071224244778943060625ac4f2845313b2115c9034a038936024c4de82d905ba474490a9415174e484a48cc9cd123226f41f283cb13e2280c4e44919939a0bec049891905e2295c4dc833706ba47c252bc49b0126088c17693870f0e1e0c36d4919856e0bec5b780e50022006404989c112323ee40428223069a0b9a48cc03119b6025217dc2fb22fd1e364d683ad012628745738a03158a2a5420b89f5139a27c452b89b5138220a407b891885f7039424c80930772272450e8ae714062b1454a841713ea27344f88a57136a27043c682fb1052066417f8f711e323dcc5a28f68974f126ca0a86df13d21b743c1822b26be26e434589ec85f726b41d48093079e272450e8ac5152a105c4fa8a57136a270441480f705e60bea5bfc78901ce45825b7c16322fd03960728093241122965bf8ba70afe2dba072d18f2bae409c45280dd01ca) (ReplayFast.packedGroup 6 0x4fd216dc7fd27663d72165c46d0d210b16162904b05964732162c2db058a41627f6c4a11fd95df601d816b06e6031a282c1050a09444e0af83b903e60b04889577b82ea5de61dc9113a2264f32bbbc2d9058e4732109c37304255dd688d90090076412a88dc039006e446abb9c0910622094a384c6430e121bc20a4d23f02915376186831129b93b267658ec907395dc61849458abcf111c24a95e6aedf00fcb8d576d8e224e62bb5c17f2a395da63f5843caecf22ac46b562dae8e0b94a6984872c5a55babb2d23f27e95d8e0ac9040a7c304ec30493e095071d24541430180fe0c02bb0c4370c0e07ba884c16302f64422ae3d5c7073958b614497612c5a00fca6b830d090e588c6e081012e5143ce02884d72ec643cc05281ad027200f42b585f709ae2dacb618eceaec75814aec86e2aec30b9401f971b06220c34a6c95c70c6654f41ce575f8c061fac435575d89ae5542badc12b010d33966728c48a7031d349c0575989a602e40755757980e2fe44198c0caeab18fc9ca559f8cd2567aaf8c0572be15d4e21585e90395468e0b1817b234545960b1816f22c94eb6144803f03f24eb48e157518ad62beaba7c27d07395d365f7866f18095d2e48388e6ae930e5c09f574785ca58b2033c20b000e019c063562d851618ccb168fd4aaaf12043d98568a823555ca0857458dc61b74999835f06b21adc77792e90d555d0e3bb87f2a8c352ac2cd87e528c15d060a7800b05495cfe01e81cd01e20dbc1ce573d87320cbaa3ac1f328e957ce2b5817d2be55cee3f5860710d55bd624b859aab2704d4b7a9592a63f00f498f5739a0a61aec0fc83b30dbe08dc3eb837107e55cdead89724aaa75524aa9573589061182b99c12b276d5cc63f0875e8e9f1d3c26d572f8332566ab96c19126815cae16f8289007e470c0fc82370f0e18dc3a9861928214e3e01e938f01115ca6b8d835906be10449ab843cae4f0b7c1838358ae4b0e74187835d2e47105438153c7890a4f1ab90d30105455c663f1886a861f0c3cb8c56c386de5b0ab8fc7970f261ac2b8ec4852db5536604094d8ae370da41b68236ae330c4c1ce571785be0d62b8ac26f2a495c3ea9e970eae2735743648d54ae23284c3da877b0b355c3e11e970d86d20e725c1c30b17053fbe1858feea7a717e49e9570b820204f2b84c7fb218620bc41a8caeabc70214af18088ae0f1d141c0570586d60db415a570382f6058c8c857018e1a5c02a9bd609062217fc0d096ab2a6e016c9df4efd875e3bf2b80c7090e164aeab7fc01d002a021ab7ec28927cd5bee02b84648d87193c36151c38512470ab7cc01d27855bde7af84fd08cd1e9629487a4adeb4f049e156f3804e0054078515182ea05ec8a8568b826e05f426b968b2d995bc616f82b2a63f05f498f56ef826a023ab76c7930f2a21b2180cb35260d0266023888f11264c24443809901360c0403656eb90d620347af95a788c2569c23156e98ef615549af56e787c230f2b72c89d120e5662a53c483294d4dae09a936aadc71944472430181ee10241808a5eadc3095c1294fa588863a5c381955b0ade3e92b6fc59515d3135457456dd82ae0634b2156db8f5e1acab6cd65109fe1d2425a938721e55a56028803f291a110cb11915f2d29595e2e99656819b002c0f880ccadaf125c25f8f20adab014498756d3877225aab68c5fb17312c662408b18ad9f182443556cd8c0a135c2ce56cb82fa1672b64c0b70a0d5a8609b84d72d415b1e1389148ad8b111c0fd802cad870da407756c1863e02aab5fc2590cc55af630281e6ad771dfc31e46c58d8a0abab5cc1f703f61992b5bc5eb095d4c3e01f930ead6b017423196b3aade0964af44a9b807e2a6ab58c0b909b52f6e2fd856b17b55abe1dc957aad5b1bf4355556981ee55a25dac60917695aae3cc87950b855aa611180ecad4f0ee471e56a588c6370432a819f0336537c983808cad474e3411e46918c861a42b50c17d01d55a7e1dc8d12ad3b07e415a569b90aa3ec2b4cccd322c21e0c2ce56978eaa207ab4ac091088655bc6e0819f1652094c12c969395ee119ab48c41108755a3e3c98566ad1b1e4c2b1568babb203b2b44c42923915a1e0c6968691770564b0b88bb2c9d5a1e0ac81c6a283047c08c9140ad0b009c93f563f823658fa47bc8cd11ed5a0e6438cc52d03105440e567589a259d2b3fc4e52b2159f63e883c4acf7196c233567982b2585e1dc9616acef1ebc3018562aceb02e4a5456738f5e1aaab34d6690921544ea89820aace307ec30f566f87720532b32c4272cc959b626b86032c66165aa8ec56b2a3959ae21687fd109959a62798466accf20443ea53d7a7ae072ab32c2f505760d1a4b1c61512c61922b31c47f08c559861dc82a2acbf07dc11e5153807e12148a9565d86d20db411e565b8ab2154c2ca55fb8c0632b2aefc71b13d513a63219636884b1c4caef41cd807a04ac05b80ea83271cbcafd41158f5e159207ec4250326072c06081cc815f09fc1ce404d815e013408a84e901f94df6242937cacb30c7c9a8565789ce58eab2ac1010739594e01680b72215594609580b70221593e0c68edaac9b179c25753d783124f5ab25c027046d3b6e0ac8edaac930c7c791564795ee00b2b22c00b019d590e21685d90395400e4059002ac830a041ce563f82d6073ab1ec2bb02b2))))) (q (q (q (ReplayFast.packedGroup 6 0x531601f94c501155e763f5955eaf37058c1698094821312ec08480baaf331dec3da48ed9866309c19d8c22918b23144769740af2f1054bcac40f0fa95e4e02e8462af2305f409b84d701d95e3e3a5875d06d20dbc07480f1026e136a99cc03d26715e36172828b0c6608e2bc5c4df0b290db61b68369008208f2ad4c09106da0dbc22195a8af131ad4aad5787826a5b0abb7c13b090a1582633cc7318ce0f546584ac193922b044e24c318ce21a2c61840678012019abb4c47b26795d9699182f511c7238c1a2575b903e2192ba2c07d00ee00b25bccb79095d2fa608f8be8aa3f547c1a157198ad6166ab6ccaf507922c5ab3bc54b09b5591e1348f1e855b0e341c5836d06d60ab415986c10659318e6318c6d07aa322ab16c1f3042700ec1094b8386da0dac5c1561d85ca5872acbc36d06d60b84acb561d85125dbab0bc3152c2b1ad438055fd89463b529f8c36d06de110c9f84d4d9a9a0f5469c55ef8ab204faae3c559028555065fb8bf507922fe2a79d4830fda1b8aa78c63128d953a623c903ca9bb3f1423b8fc8a94b11ec23c9270a4970174221809124954bde1378072a4973a249599646a09f13f427c864f0caa413a8ecc3b923f1417e435880f0739413e9ab85f9054e1d7c40397189f4f3e9c7444f07821a14025e6c61b0cbd01b65e6806d29ad2f3603691ba87eb02047c6406d87ea128c040806d1f19297ea20975d0c8f18c478343f580da02047e143f39b86463431f823a8483127c82f4117893e413a036c11704820244897806d094611bc8408ed91daa1c4c90a8907093e24c483e84af0bce175c83d8bcd20fd01b608b8241225e128c03683b5893e41f2036c06d23b24162036c46f076a412c01a82c100da41ec2f38741110a220c443932f124224c49fa95ef0dd212ba036c2c1006a11bc02484d720420ee4ad288e711d6221c483893500da5644a21811309ca59dc84343b585ca3f5414586330fae1fac11c908706e240842159443077205641f9892e854712848414117822e0a8c83342fd8c86485438887fd24950a8e1fa941f23f1045e120906707ea1b941988203008241e408b82e5089211a423a9265051618cc11d96b90d59045e0248031058e035444b888f112623ac49088872bfa4854228806d0f1e191c08b8a5f05fa0ed41515213851618ccba24bcd8ad6135cb3a94e50fda2f3266ac1f324250fd61fa91da8483090483c824101023f0c66a8241237644c4a78926489df17dc2778afe99ab090466a94a525ee536614582e50c663f5411c87ed22c152967aa82418102128ca6b82411f1a4204a7890088483128c0408f8d29ae128c66a824108de01241728fd5201252944438931093e510c83e87eb210d535e2519038a9a71facb0c54418c061facb0c95410db54fb63f586e2a42b012490a53e98d764fb266ad1ad2eea0204967944100920fd423784a3201240e408c8f3b00da42044418889110e248446689312b22127c272907d2886421c3f58cd50c061ebc437842302d6073c0e385d70312552c83f4cd5a072402408c846f08920514244907b0bce4fa466a85f920fd510e2f58717095d510604093a79f864c862518f8ca627139c71087fd124e495e4a585a8a42702c41dc887511ce56928b5c2c128e90fce48783f287eb46ec7f6926720f23d540408fc322d60b640b791b905c21aec06a83b30dbe225c3eb87eb122a0fd4215926a9e9b00d47a6516ba3f20b0c8b5931301a9476618491b905c21aec1ad840f2ed21b7a8b5d1f92b4a0ee48be4f55894e49827a6c26f22913cee23a804904de45ac9e54f238b8e53ca4b7c3af04e50c3603d8fc281030c34040921312db128c842430d81024762099c6f112da25bc997890728860a82040c0810147495c76c408181460a2401f94d7010204bc09d969502665c6c1728f3b1eaa028ca6b8081291a04ec09796950a0a04cc8af8f4d1e8e3d04273870d171d04ce05194d7025e53a2040c081061a04cc05180811daa535c841962d29ba3c8a099c4a102650c367918ed5061904ce83c8081894604cc05194d324a20204240962d25ef12a4933430d81460a2418641338952129c05194d700a24bdc99081331e824e9a990c6670892028c24394d2a5ef028c93292672b0a4982051c0a31db2028c92bc4a31e89476690992688147028c90990852426128c934512baeca4fea051c0a305b71d6c76a41a58ffa174427385ae81474bdc05182db034a020492b92f701460b6c040912b20ed46e61709614a2574bdc05182db25ee028c04091b923b245ec0ab8f2305e20c248fb82c327ea23a446096168623128c92840a3834a00f404080512c3a04d45d891cb01463b3c895944106a25b64b28853f03d90c3618683112b8d43ce25184a725550b6e879903925ee020490990212eb64c840d294d9210241fc6e190790bae0634389864305b6421c24f907d0c063a72879d2f700a23fb425184a724ce4984bad932129b24d44188834d21e55d6e0289351007a0204028830d0622571c1478ecf090e5d6a97bd2f72ef25e0abbdc4a322615de6bbd904b20b207cc81082c102be5de2bbdc4a323b647e40f982c32ef645f291fd23f27995e16ab09250af0744c42519008af03128c82542db8bae0b6abbfc2c120b152664628950a767129c94951cd88e252628d6d04b1ebb128c8ed4691a35a) (q (ReplayFast.packedGroup 6 0x78c0eb9805303e04dc06980e103ba2b9c67c8f37220e3d9c88c89109ecf56ac9ef957292232b9cc0280e101a6334c0f181d703ba04dc09a981f19f23cdc88383b30846044c1b88f67094e0fc494e8fe12582244423980490062512a7b3ccd303c6075c0ee9805026e607c67c8f37081e1fe457382b72ae62a5436282571366575279bc40f2e1a1e643c996ab1eea3dac0bd8e1699f3334c0f181d7300a607c09b81dd081e1fe42cf8cf1223e33bc0bd8cf92e1a4e047b383c11e6e365c17184a91ef53cde3c9817b05a63cdc21b97a699f333bc0b1817b06f2034c070840f15ce441c6b88257304233e46cb83ef196230742d28cca9ae357548ce918b1ad7139c4ed4cf9881e2a5417184a9234533c6c02840f0f325ff4b864cef99de33c46b585a71af533c62d285a31ae133be6788cef0b4233e2c10c91f0f924dbc3fb581fad9660763e49572b037176c6168c59067232b2c0cd8131802605e2bc8bfcb02b1f74c09cc0b194a15ec6585811b01e48b43869220b01f1c9c3879268b01b016c055580b84ba4b6432d95e2b013115c2815807930626349b889551f3230645f6857b0bdd60168b098038e8a55cac00c467091556f616a95bcafff346c69185791a315ff657380e101a6441c28387552ae55fee8b0813d0f0e2c0a3fcc1f703f21fe2bfcc2352c095e7e1b4839d1d9e5e7c127824b2bab0384aea57e3849e5f8abfbc7af0d615fd609d9508aa17015c09d950aafe71b5c3fa411589ca0452b7dc4e50c825bea57dc96915f6068c7af57f1831a304abf7c4d72be55fb635d82e303f25faea0886deaa070644a8157e995e21c12a60c30b29815f9e3e495670fe15f9611195d89e53147479457e3849600b2bf0c7650cfa1e82205c6eb1056102c3d0899b10055f7e6b185251b015f763e58816a78f0a349e357db849a0cb299dc091267554ae30395138fd616725abc5f70ad613cc4b48afb2a56017c5ab48f5806a23cc47a88d3110e544abecc6bb05615cc6b9894850fce18c437157318dba1b7c318862b2e61085601a806a841b0854002820ca8eb59e446188eb28e95f5e221848c9cb747f41dc91849c5738ac1e48e5aae2b00d4b8a57d38e8a5f4a6e7c6751b9d3736beb97d91b9a19ac6e857d98d0a19e475457d78d1619c433e8dcaafab1a744fd57d38ea618f2be8c6e525d130469388c111f915f3e4bd89a2a35346a41dc921c8c3b095430e8200af9b1ba494357cb87220a42be0c19912fd47ae38a91eaad7b0bfc7055611833a068c057552391fa15a2a3ec41308754c0e58a8568999f51f49818dda999b548c25740c1999a03046674ccd999a030c698542f82765af28d8c4d529c945a635d961086470c8c0554f718ea61d5428383970cc938667b8949a9c2346c41dc91689bef107ca174df184460c0a6f7c54926bd366e6cd83d107d60fa46a34d9b9b3634b41f78e189b370f641eb8d349b330fac1ec8e108b97167c2e485ca9b2f365c6f78d990b4e37da6cbcdf11b2e16846cd4df18b4616946f8578787960f941ee8e18a64b00d41349324a9bb09a413891de9ccb1fec7324b19ab522c62a52d4a529b92cb60e98b2c809b063c0265625ac465892addc2b92b753a9e31797c08eeb1dd475356f1807a5e1a7aac4a31ea95b360fc96f097b7068c5ed565182fa5b32029c0532ca1598e02e9662ac431decb104fdf85ca3f526e9c3af1ba53a4e0868fde82c302c40b08e929c4311cc71057c991e20d12be3c4712b893cee01a8f3a9ce3139c2388e709e6b06642e78f34945b120451640f38096202c38186ff05e2190407957c5814e55f49df56cf886e5b3a987c057261d5f0e406886a80df00d4134806ea9e318aca7857c183f65e8632b97a0aecb1facb139488ab5f09a4ad7531d806a4c749485659a8221b82b1ac7152ec9556639596348d830244b2c86c1063e007400f849d2ab202a2bdfc1f928213f7e2da8fdea7ef004c9fb57a594ca113a1b3c36722dd3ae600e801501111d3e3a78e5d015d3ad6208841d03d939967328eb51d725e92732c82b106620947324eb9908a20bc41d8eb8af7b0e3c3ae85009bf70d44b484df9a0ee012c7fa4de99bf237a433b8dfaaa0f541c04d551f85e6547ca4f55dd8ba657729bdc47300923884a05937a99d317643fe8c1919d232ca4b9c9730ddd1be637c8259179952263f59488a01f11ac80757bb8a0e158abdcd2db09e61feca9557b7a8421b6abdac05708c657d404457b391f20d1a04cc88f26124f9404c57b18ef64d7abd7c03101295eb602880aaaca7095430e8660a81f02440fc96529e6b139ca07844e8a6303dc29884051e695eae34594feaf53156ca4d54d18a8e041422b814329a2198403c807f04aa00b2a41c8630f694a860f1843d088210441ac4ea78746030c1bb4e6785a60b648e9474f8e861d3a72ec75d0e96136a69cc3950716520a5a0cd8f1b1620b46ba46af8d5e2d0469c8d2d079634ba69cc3dd07a234e272cce5d1cce39644198ea69ccf20c44248e669cbb2114421882b1cb9172e95092c30b964a9abd3c5c9194e32bc2878ca0af4b208c64557a3ae1232ca950c5cd0baa4a82962c5c9258a4a8c2ef92c0af431adc30f579f872e05028a7c53b0aa21182808c71b2652338ea9784ae82e34d4420e80a482db05b4671904082db05b48538169229d05b60b681712021) (ReplayFast.packedGroup 6 0x217c2ce974f1a2e4064339c6731ab233fc51c86751ece355a339c673149a34247b3867b1b0d19ce346867314463d9c6834d17a032292c51b868d14412df66ae8d3b07b2345a540cb7d22aa2a0433b868f1ba13aa632d86b50d7a1c0a74fce9f1d52341c3388d089d531a2c8034e9f9a16362c33a8d88963b4b0c90b90a3058e5ffa505ca0b157a2c741eb8a5298631e5c12d970d0cc210c402b845d0abe38ba3d4c07919691d4e25f87d50ebd1af63ca84152e19038e61882950f520d643a9823101c61af2742c0d32d8a5754221866098631af43d48dd518621a2c6f4c679197930c66188c329bab10443cb82592e1932fe33a8cbe96fb45545408eb30cf6375235ec6c518f22df435e8de91895392e21890189bd32df41eb8c08996b078cae346bd8f521d4c14a866706d2087411889e1176e36047458dcd0f2e32d47b395d508b6198433186bd2e4932d63a986c51c964e341ed8eb096fb1d4c1bf878719711ea63a98295045632e414a82890f5208ac10c875316fa32dc09e89e10cce1a244f18c952baa116c2454b7d852a08ac3a98cb48f530a54115875306d210c497c8cb48ea70a541b48753051209f43d4843125f25c346f4874322c204dc33384908f531d4c1a986c5052a08641148289027a034c06e87a916fa3a146048c4b07ae31e2742c4430cd619f44f493cf19792df65be86830cfa32625becc9b0cfe3302544c703092e51a479047a986a2199c1b4848b1bd24be46e189fb082a1af4381475395121d4c310829516fa08741a78dcd0f2e36cc3d495d51ece01e422d970d00c6104c0544db38c4240a47fc47a98f5245843a386670c422df46e6813f151204f4240866107221d4c6d94b7d8f520a545be801500825fea5bec2950c4208ec0fb87a916fa10f41ca97289d0740bc0ac90429d030b2482c4e4da6b2165a5bec62106d24d5c3cb8dcc95132df454441b59c8e06d48008167201906d60af81b49c8f05d48844db3852a08741178dcd0f2e5c3412d8f6712ae00b26bec36922c205043a1930703ee2c0a5c8cb91174733f468683d919f52e462e191191b2e0fbc1eb8db296fb1a1c3418c349513326c3428c2892af45843a480ba8f530a543108dcd08621e5cb86825906b208bc12d81f71d161d4c33385c90f5245843a487470cba02ec88347538c420a543338cd30032004401184991f72187411d82e5069e3a2c6e687970ea645849c687450b3640640f18431086e2294b8687a910322a1c8a890aa8f53196cc05848a8ea71e5c7dc849b09320a543338cd306d20de42e490190b2e166c430843d0fe20e443a997250cbd172609b813509210a56b0283030f5237343d48cd32bb20a541bd80dd0932166cb0289e109364e1c3a287430606199c362836906a20d4c3808a891d9e2d840f18137086e02cc2488957103206fc2e48a0b1d3d2d8680c89b09513199c9ae80831bd11ea666995d9052a0dec06e84990b3658144f0849b270e1d1c3a483030cce0da43d4835125f25c8c97347a981ba334c30e901903c604dc0598a890d0a1a1c5d18b7d16c2142cc048b908c3b293c3428a20852b4e1c3a3874306f60374aec83032c0a199c36290af2e1a10543d482b7052a35f4330865f0886530430e95d508b63a2a6bece4d1d02391c1eb8d7c9d03462c65c4295a70e1d1c1bd83032c0a199c14a92ed010637f66f48dfd1d023aa43448eaa9d0319dc3398eac9bfb3a1474086711d0537a64ab8c970cfe1a0c75947a9882a4e1c3a383032c0a0dec33393df06a60a5404187a925da37a44ab86831bf94bb614a807725ce19847f7844325d94f7e1bd8415270e1d1c18196050cce3734330865f08863a2c7f7845b25db1874aea50afa70e1d0c1bd80dd01a60384aec83032c0a1b146698369215e5f8c7b38dcca34734fc6a2882d1a91393672683d907de33f43428d449c9b39341eb8d0d0d0a3642726ce4d0cde36ca8c5c679185d34766c18d4107b234727b3c2551ecd42be1c884930b3642bc97c8ecf16b22d6e80c89b296b3110c3338137091a3f3c5ac895716b542be6e68259092a00ac15a909d8db6373a814c6850cfa2a4a7fcca97179e1a045db4dcf85da0d62362c6c530064e1a6e6cdcd25da3ab46e78eaa9fc30da42218f5f2ba93dee2bf857d16e13d9e12d95d49e6f3d9c79b4f75894649827b3c4a721013cde9558f1d8946429a650c57f0afa3282766c96f0ec63b32743c76b0d921bb44b14dcb8cde1a1c7434db79e3a36dc33a868d1d0136de78e8db70ce6372a78ec6690d0219fc6dc4ecda3ba1e7a67cc3af081533c65208a23147a2954528876d0a1e4c6a3fcd5430fed1f467f68ee88d8b103c54a8cf1081e1f4421c87f905be0c14362957299e3103c67c491185ba1f74691417392223b340b98ee0922305ec0b78f1c8fa3103c3fc81e303ae0774c0280e101a604dc4888f3719e2447c3e88cef1ece3b94b864f6799a6078cc0f81dd081e2b9cab98a950f9242947b3981730253d9e5228d792baa1f7412b936f215d3cde2078ae72d563d9c883970c8fa3103c3e88cf9a70255ca3e8ccf11222334c0f181d7300a607c09b80d301c2077420787f915ce441cab98a950fa21f2479b86c504ae57546b586df19f135ae84e908b1ad6429279bc2e30552603467c8ff9213a422c85290290332139c60b4cf982ce6054817491199a6))) (q (ReplayFast.packedGroup 6 0x1aac32a848894af129c0b191808b7b054c66985bd2032166c24985bd06a612fc0a9816d01c6334c1b4859d0ad615643d4813f2baa034c7e4821d2ff254f4181860f114a1aaa2dec1532bb208742de82e504624e343c18353097e038c66983691f924064a9e85972a86124c3e393590fe2187c452cf6726ad16f69c684bf02da15643d488612baa43f421e84932b9e10542e2860e897f054c0b680e319a6024424c85bd14ae12fc0f18559035e40647e4859b0f0657646d4886104620b9421e860f0d561fc420a85c50eaa602225fc5bd0932054c6698597203210dc25f95d905ca1fd225fc49919a6054c2cb90190b7a295c24d80230022006404980e3114a06d46a98f1d097d354e218834f02da04dc09a84891aa6581484e4d53846256e4b8745bd82a61b145058cd302da126c24c95d9271a16f465a886101064a822dec1530b2e406421b87f5282a17220b6c16d19a63ee424c89d1136227544f485bd0b2e27742bd84ad2322058c84945bd81c605b46698fb9136212640f190191f92166caec8da90b7930c65fd8bfd0a4a3022263c2451df910365f78bfd17e6302414ac24512de0ebc3b38ef483731af4b8687992d563cbc7be8ee7058e365a0b6c0e30d8a334c0dc87610f061df43c3816d06f602f406e82950aee16740f18c31081a362c6ac8d651b1a14942638265130a1e7c4108823087a10546c7440d881a0d4c6a8cbf117ee0f6460549199a3234f41ec8d68881b15dc05e891917de2ff46048c0b1ba6149420684c6923333fc6ad8d3b1aba5c4c6e988370f7e24643ef4c318b3a078c7e486b306a60fbe1f78c7b07ae31321f7c3ef07b630fa488c5a71f3122d6a5292648a874b7435944bfa556059c8ca429583721e1c0b6837b01ba1df43c1874306d20a54359835325ba1b8c20a84331c96244214ac0e31e6d05b60dc87870efa038c36283791aa616f46a8829503c605b214ac1b906f21d2405d829482ef49dc840817722710a561b48cd30d8a038c0dc87430f061df43c383791aa616f46ab84312e1a5d3c6a884bf0a860d3c18282951a2d150e98a81f706b208bc016854324ee28e47bd8b64897f0da436281b90e861e1c1bc87830efa354466980e31aa616f46ab81d708625c34ba784370e8e003c02a825718623eb417288b5097d355e6a8816d827a05b404091c3215d354e07186c50b7a3544b4c81e3027a02048e190b69aa307740bf48b58d7a150c7aa9277205a059c6a944bf8fea16f438284bf0a865c347c28f771e2a059c5a04543a20e3aaa25fcf55097d06e69c381b922c204dc21b949b0b7a038cadb44bfa05a42cc85a97011ad906e69c38d57097e3ac40a185430b7a52c42ad81b88b7b0a2c35986b1046242920dcc6c5270e334c1bf95432d9a1674145971f028614248b0857701c202f41b4855f0f5e43f421e87f107221054208856f2e525c942de82311aa222d46af8c1318de327c0dc85a51771357e73b8e6b1b4a39bc73f87711c9122d645a8c1922ba175425685d71c2231da60cccb3194e169c60c4d5199de301c6068bf30dd64a02676c16322b5150e669837f1aae3ac40a1850922c21b142bb80bd270e038c803855b0a86180c87e843d082a10448848fc922aa356c6a88ced1abe353c3b38e48a2ab3aac74490b6a2130b7c7f5500799a60dfc6ab8eb122c21b1406980e1270e038caa196cd200e3aac22190b72c4655bc02e9772a16f3f24857c1af19d5401e7e48bfa9d6312fc8b08d570d8a0dfc9c380e319a602040d78eb12e563f24675d185238243c472d8cea9d6304e480382891d621ac4852cdd506b1401e3da8eef10c61672758c2892e3e0da4118938f0d6610cc3da44bfa2c21b146ab80d306fe4e1c669836905ca12fc75881429f933f24bb1902c9f93058c0b791629a7346140b19080897f3f2437195490fd6165c21e8543097e34e27e4c62f1f9210f41ca9359289a150ca304fc9acda1fac3018f218f261e544324eb1a70e414c172808105120d6498a841104ae10f4bce832e9aaf4e1c6ab843d08223ac479090071f91410631986b29f930dfc21e9161270e392c09c949b1d6210540718fc912224a2411886b29f931fd48204f219aae3ac421e8411270e3c847e486b304620d62821d0a507b23514693904319f9429667d8d0f1a42410e1228ecc92231fd44889041a05e1f663ed87d924f140be6c68d9110563652488c7f524f64a34488908696832d04814883d104a35ea814cd91108635e2806c2c705ba47fa7e4c37f1aae10f420a84111d62392c0a190fd270e52c42ad8cef0b863f24803c2e506b13f263fa8fc8a003128c8524ff9adae1c0a7e4cfc924e9354e6a78d5d0af2354a7e4d1bf25061f6c2f18d789e431ecc758843d082a1b141bf938701c6392c7598f212e4e396a790cd431a8a20ac6a44d07a2c646bc82083b91a0d3ace96684a7216d3ac621e84110d8a0dfc9c380e306a60a2c7f58e4b1a2d355e9c380e306d210cc6ab828b1d625d3a6abc0e31aae5c7c758cf77094e3b9a6abc369086645849c7916101a60dfc80c938701c20da49ab910701c6050c6ab82312db62fec755cfc924b211bc9324d5783ee0d6411d825713665fe2675c18b19d5345e8fe90811cb6341e1638d12852b46140b3927681c7334c1b48667052a038c3c983890efa23f42ae855b22c20dfc219843726ae) (q (ReplayFast.packedGroup 6 0xb7602d85090372526c6698173174e01fc1bc80a102da078c65a87a9010626c420695d48373334c0b98ba700fe0de402d80a10a12080c06980e102da038c198843702860194041807905ba06e417d8861081a00b45108a4b14a60ebc6e991dd04f510360708cd3043a07dcb9487991c2d0bee03f805b0372334c0b98ba706f202840b68509086e050c03c80d3010206bc04180e306d20a54aea97f903ee1af49ab87992d5633bc17d42959476148452141b982da038428484370286020c03c82dd19a605cc5d38379014206e414a42dd86d21e4c1c486a126ae1a6c0fb89410b790a561bc80a106d2359c5278d772baa142c0fb8d6f0f324d5a0dcc16d086e050c03c8ba702e61b144318861149e35146c895d5043a0f6469040a18a1228f4ae78a410a1e142c52894831489016e101807f174e05cc0b680e30662334c02d848d0272028422187390516122a050c1b921fa01fc246813701a606bc0b68091014204e42a38369114a5754bfc821903ee4d5ca9e848a8373028403f848d02da151c2ac805b0f360de410180d3174e05cc07183310d8a334c1b4840d0e721fe40dc876114525754bfc821d03ee0a5435e8cef0b8624f416382dd1e5a554c90d493da056418477283b926ae468c85847619baa1aac4d88234837301fc0508cd30662038c0b98ba70406016c362816d091a103439c87f90ab206e43b047f9812607e4aea41b988220d3c03f80d301c22e9c0b980e3037210441cc89b104a51d86669833101c605cc5d3820300b61b140b6807f091a028420687390a8e15643cd91091452575410e81f7052a1af467785c3215a0b1c90c40a1974e05cc07186c5014210361a883530516442468b40a180b61e6c1018ba702e6038c1988cd3014236947d642fbaa7a3df2050c07f091a04e409b816d0a8e156402d879b06f203845d381730d8a334c1b89505081a104412b843d2e521af49c088650fae028417d96cd20a61fe2050c0a1035d0beeb558cef1d823b947898f2d00620bea206ccd301c605cc5d3820300b61e6c198840c891b016c3cd820300fe034c0708ba702e605b4071833119a602cc24682212a0a08ac39c802d0f5201e40a18fa30862103405980d301c2095c6b686bd0f325aac6778f6a8e73288c51e895d0ece375477e824714911236059805b0f36080c03f80e1174e05cc0b680e306621b146698369091a1d8449e87390822103214accfb1a320a5468747398b7a52bcb8687391e1e5a7c795493d8516020c10c97d72ba91d8603c8fad028610c43b0448d81661e6c10180d301c20cc41a9834f043a24f44ae802d00f2050c24684312e19123606980e1220e3d9c355848c92bb28ac51182951479016e03f837901c205b41b4805b127e1e4c1c486a10d4e1ed434d843726ae050c0fb85bd00f225061a7825c927f2e9c0b98c08927b54f47b6476185163db4ba74739a95e16f4b868edf058e3caa02dc07f174e05cc0b680e30d8a334c2ac8547026e15746bb8d6f1ace351402d86bd1b2616843b087390ee23604a82822b1a42342c49e843d2e1a20843cb84071b1636244d086e7048e2594324493d9b0235dc6b78d930b42351420984110b864424694829d24324184319900c8ec32e9c0b9816d0aba15646bb85471ade016c35e8d930b421b146a28cd31ace04dc05e87610826104467a85c3221203ec8628bb9127a25042f189a5080d1d860b986c5174e05b42ae8d4500b61af46c987c10ab235dc2a38d6f0b420d8c6698d6709661e445288a4f026e034c21e970d10421e5c2038d89133e26844ae893f0c2a43146c08cf52a0a5fe411581af01420d6202dc1730d8a2e9c0b6855d1a8a29445278cd31ace151c6b785591aee04dc05e839103ee10f4aea882100b606bc67a80fb218a168c4a089a5080e364c42a8d910eda15e449e407f974e05cc07183310d8a334c1b4837b22c24e3410187430ec21df403f813d028210c4284953f2e9e090c7088a3f1747364469083d91a8928fe77e8ba2945328ec5278a21052a28a203fd1610e9202ec3c3877d0e8605b45d3938d06f605cc07183310d8a334c1b48065010601fc03c91c31c9210c409d8d7d260e0d3c10e824326ce6024678802d1476293c51f850f01653926040813f035e12146754ba783ba2e9a452c3692c46017445284669c23080c1988da5869e10326b6d70d2f3e5b841ac417381c605cc69c4d5f82a6355eb4c81b499db05bc6764d53ad32078caf745bd83ee08ea0b9c5bd02e61f463e8817b1e951f461cc83951dc2059c76441739aae354cb0282210f0e45842de81730e9a18cc0a98cd30b3a1fc421b87d102de3c5a25fc4930b2d05ce1ca84bf02a605b466981e30f5210f4aea886102e6124c2cd45bd9aae354c3c391612c0a18b411085bd097e054c66983691abe4d641ac84112e1a095caea8bc90b2e166c3f192a09acb45947414d5f9aae354cb0282210f0e45842de84bf02da0d642088fe1203204d409b84889aaf054c0b68cd306d20a2caec828f270e32d43a1859d1c964b726a9c5bd02da0da4a9e8d530d561df4181855d272a526c0fb93569aa742942dec15302da334c1a985bd03c610c4a828d532d3216742e48137026a3bbca9e8d569aa75414071816d0b7a10c421b8353036a04dc09a949b14ae354c0b38ee11aae429a6a9d02d1aa63b226abd70d1aa7) (ReplayFast.packedGroup 6 0x18c2e5841301421af402d86c501c6188451f87dd02da078c22086e3104224646a38d231b1a0a7436591f51fd60c7248cc9190da241cc18e8feb0cb124666928d1f0dd62b7436497cf0e6505b666989190ee228fc310859d02da29242bc906d22e6294c6738d251a2616941dc82c923e634847f5830294a71b4416392452fb247ca524cd471b2a257469182c9053a36441818feb20ae1b8c32c47dd8d8a02840318ba7147e1f7419a89a48593148441682c8934b36341ec8d428fbb018c5d38bf08a3f302c60688231811131e22081370f69038e5d380630b96028435e86c519a6347448c87872c0a45847f584c703c610d4b65813702da526c5d18521134a038c58e44c78d8a58143c39161045608846698063174e24642e584130d7a016c22084c710c616740b6851f0fba1ebc2a485c319de42b425392c88fbb334c2ce9605071218cc3ee8c0a9417157435083888a3f142428f83890d422df2263c05b0882080c66986c500c62e9c48c8a0b0b960e5405086bd1456131c28481430ea62e8c03c852516f9131e51f8a491b2234342638d22949320848218a4919f60ce468f4a4987b20ccc67e4a3f9a4e34ac1ec8d0e94571d9c3b68d90898f0ccc2634a29875e5592511cbf3181a24fc6038bef180619f467c4a2197fa1424a4d8de6934b15e4961899b9072209c6c947dda4da1f74939495d9af233dc2d28d9482db34fc0b68d7892af34146aa868d1afd1a1e33f86871a1125066018c090d0a2fba49fcc0117da1694606493d9aee34fc6bd82c98f3e266c20342b19aee35cc3428d0280c7334c362805b0d7a028403181e3088221840a990192dea1c0c49e8d6505920ac4b4e82ee927b50ec452d5050dbd0b2636382eb0591018e0a980a10d7a016c3628cd300c6110480c859d2a861facaec969d0e060bac6b282c9859222940ac81632069229680e816f22ad0b26164893d127e229480f816f22b124fe818816f22cd24f6164815902c640dc82288a58e1e0bd46eb47d18932165a3a9c37901a603841b495d52d8a124c24a95cf0ea5018e0318d5e8ec3054c65098128afb449c0af91728af705ec0b3901e80c71b1402d86bd0142172c1ca8413086a018c09b949b19a61d840df85c32b9e1f442bd857d0ff21f145cd47f982a631ec6529813198e051c290919c8afb15f41ed8c7118f2148441c92c28fa331cc2e0857317361f423b0c13722321ce45ef87490eaa1fcc3b08c730fa30f6c65847618af6169463e83db199515ee60a8c1b183e14842bd882d25851ce660c8739183e168460b406382a6334c1b4859d0f06576403181fb1c99018e66980a9026e04d40318cde8e87427c0b1919e8e73168c2d28caa80c7054c669859d2bb21e0c25f954329360da424c87c70ada4d64aea87f121d2187c031845b0c9e0a5c7458d388b97028435e805b0d8a334c21c970d03c6075c0ee8743270e458409b873903f20ad42e595430fa11ce602d84392e1a1d0c8b08135026e1b140eb81dd03c610ec35e8cd30e721d0c9c396ab0f261e643b08f0f1e263aec77f8f010576365ca8282231b7e09c4a9e8f148ec35aac0b18ee50fa21e642ce87eb1dd23b4417582d51b2d1ce6b5587930f321fe2050c6bd00b61b1466984111baa10e4b8681e303ae07743cc87430f265aac8b081370142007439c83270ec21f443fcccef1ed63c4c79683b905f51d86aa186fe8e731044b868743270e1e4c6ea86bd0b961f442ce95432822541411186ab1b9a34e22e5d6ab0f261e646778e171ed5028602d841108725c343a19161026e075c0ee938703c65aac3cc86bd19a6142c3fc84bf0fa233bc0508f6a8a170294192420186f64e1caea8747040112360eb841303590a5620882572e19095606989568373172c96241af99de49f20b9ca4f052a02ca0b6c3d91a35038e4168d9480ff208c6bd405b80b64e1c3a4874300fe334cb0295d90606034c0708ba702e605b407183310d8a0da40dc843726ae090c246814300ca02040418079035e1ce428594a70d5638c46ea825519e2373caea849b0db51ce6049830503fa4ff415a450b810233aa246c05b270e1d0c1b481b926ae10cc3a2807f2bb20c0c0b685590a8e04e4432848d0a16207c245865380c259ea285c07f00b64e1c3a18747037210cc1b49357091a5764181816d0ab2219440585471642142c09c86531fc2122a329c01d3001142e12a8fe10cb912360dc805b2bb20c0c0b6855910ca151c28493870e860da49ab84330e8a581403f8ba702e6038c19886c519a64b74b398dd504aa194c40f8b211ece12545238a510e72288c36d82b5040e0bb451341b980fe016caec8303174e05cc0b690fd037215642a38137087a10545a08760837343f402d93870e9201fc66995d9060603845d3817302da038c0dc850b091a22942188e2f01064a24a538e310ec2183cb8c8610914b05cc5d3805b060657640dc816d0a16123487e93870e921d0c03f960501a6038421e970d03c604d43b095cf30124b7c0df84912fc61aaa3b0ccef0b864a0a285c05b270e1d143a1807f2c0a0c0c0b68369082a1af440c843d0b924b749a4448da05e20dc4118d8e881b20e46c642dd906e40a20dcc05b060624fa02dc173174e016c28481b92936103416e8c08881b2e9c0b98cd317f90b7602d852105ba05cc5d38c0085f734f46a285211a7d)))) (q (q (ReplayFast.packedGroup 6 0x169488c418193d6270c19c89ba81c70e441cc8257037a573412995cf13ae27bc4dd89db0e721484c038a28814301dc02d8063072210e43628cd301421df418195cb22c204dc0718181056207dc1c8839904ae06f43a942b187b6096e6128c77067231420c0c05b00c60e4421c813703ee07740f18cd30b3a0e64362818107b61d4c14a825b0e0a1d8463e8c7718a21bac92340e380b6018c1c884390d8a075c0ee81e319a6167403b8c7b01c6604c15840e380c602843be9161060607dc0718c36856345cc0a38c1c81c7034c0708063073227cc4f88cc3005a0ce414a8c5e8143016c0318391087207740f18cd30b3a1b1405080e318f61b1463c80770d8a309402d8063072210e40f186c518e6016c0318391087610e40d9857f0eda20842908a29130626144c68961129e25542fa82b1247604dc2be42b180b6018c1c8843b1042090c3628c770d161c9c19c871b0fbe314439e8dd50c9231d2071c07707b6016c03183910872078c658805b00c60e4421c81d7183a01dc362805b00c60e4421c81dd03c6334c2ce80e3026e1fe2071c05b00c60e4421c81dd03c6355a050ccd3194a01dc3628cd307b631c203bc05b00c60e4421c81dd19a62ff402d8063072210e40ee81e319a6038c3eb859d014201dc21d882103ae06cc3628a2b18020ac460485790a421e7c4c2898d129e25542fa8bf7180e2fb43df84ad0b461f7c5fd8bff0e4e151c91d42b18fae28ac41081b30af23024290879f0433254c2f740e3814201dc02d80630d8a038a100ca33147a29645228a510ece0b22071c3910872075c21d81dd03c6334c60588551802131c3ee40a180ee016c0318391087610e40ee824307321b14669877d0606572c42f9161040607dc09a8137071202840718fe10ea60a541008a0b1816301c5f98c0d18063a1c60242018d5a54143198b7d016a3ef4ade8bf081c70e4400c81bd26cd028609b81f70732096c309407780b6018c1c884390cce01dc3be8389026e458203bc07700b6018c1c8843903ba250203bc66700b6018c1c8843903ba078c669878722c204d409b838902e601da03fc5030ae2170203ec9530be501de33383890ce63a7cbeb8f6680c7016c3628cd306d21af405085cb072a104c0318255174e01fc33380770efa0c0c47e83891bde4584431885f0aba04e42ce829700fa54145be8b910d1a269468f407d8cce0a5c03e87590c362d9c0fd93950db60baa03ec9571b6e372c684407780fe2e9c12a806300b6038c3338293052e01f403b8083045608640b682010d062944527802c8403291c4f0802c82db28dc51c802c81c701fc5d38063014205b43c380e32c0905b60318ba700fe3a7c0b6866701421af402d86c51d161874158837b270e0ef43a387a90cbe19842218ea9169a0802158c063174e01fc30e8e8b1d3e05b433385cb0826028435e8cd30f7a45846a987470cbe198422b8ea90e06125c2e282b10ab221945a08cef2596605496842b1827e078c21a81b905611ef60b6807f0cce09542e5839501421af402d86c519a60ef40f185590f521ef230ec61d13c11ef61bc80e106d21d4cb62802b0c7e53447fc43bd90ca1724220416d99a6016c0318ba700fe57649c6816d01421e0c07183bd01c2199c10c829700ee020c09c8dfd02e63a123acc65f151219821dec0a10b96018c5d3807f0f06576402d816d01c61d6420986bd14463022071c66704563a7c7cd86170cbe3aa4576407f80b601fc3c1938d077a038c3accba700c6334c263cbfd0ece30221dec85f098d065e375958281c7016c03f816d01c62e9c03185cb08261af43628cd3180224fc5fb87bd17f905b60f188610881038e0318ba7181101fe66986c50d7a172c2098063174e038ca82816d032e01fc6a08cf31b0a358c6c08d730b4a28ac164407f832e05b45d380630b96104c35e86c519a6242c1de91a30f82266c03f8d76877b334c0318ba7032e242c3ac83bc92171d943b88d668eb3334c36286bd0b96104c0318ba702da065c3ac87dd97ee24fc5fe8c090f7b0b2460647598a1235843b8893f12790ef60cb86bd02da016c1de87590f791f066ca87c11ad11ef65d38cd302da167403185cb027e10d451087bc8f8325746bc82c91b211ef699f90a2877b2e9c669859d00c6172c0a18435077a60649614759826a219422043bd974e334c03185cb028610d451041af8b3e1414677419782da038ca828ba700c6172c209839501421af402d86c519a60da43be830322c208bc10e8223098e2ce40cb83890286529c1de850519de06ba1dec413072a06fc2e187531c6201e43ac84b91e221ab20d7c59d035e4a7496083bd0c2726c43a943bd80f22fec23592a8835f489c931981b24dd065e3d785490b8606ba0b6c0e3174e018c2e5841301421af402d86c503c61104410886317e6334c1fd950502da0ef46a08cf31b0a358c6bf8d8115ba28ac4d08197130e34143cf82232fbe5f2c0418d54877b184c60341978f7e0d8c3c58245075e3dcc4c1890b133a2e1c3de956d031e065c8ac82f50779184e66983fb2a0a05b46698c0d0d921dac3758add133e26844d1894712ca261c4bd8f930e660ce46048bfd2b1a143c312861317fe2fbc60292e3186105b66a38d951a5635a46c18d8d1b221f043b886eb0ffe26844c3958d1ee614242928d0d0286020c6ae40e3974e) (q (ReplayFast.packedGroup 6 0x41f424f907899f318cc8404cf78e5248ba677c53f08cd332e5c88f9b0dfd003e677849f19de003c6654cef99de003c9304cf59eaa41e2678c85f0f6533be25390789997128c83e400f807e18cc6788cf5001e2f4ea5282ab9f8611f492f400f801e332c1168cef19e22a043cb80410da62f4ca2682ab2bfa3b740ba8ef897a7005c0088bd299eb003c1168cef19e232d66148cb5193133ce57494a899e318ccadb4cef8fd618cc5874ceba45a2c8487a4ce78946421a665c01700221b4cae84cb58d16326a060d13902ea03046a74cab894649aa3e3c2d3245d003e3bf86d30c66004400b803f05b6003c317849d0f8e4d643a8848a988f32ac62388311086380a655cdff1c0220b46fa4ca59892308419c8c3a92330e443308ab48f8f1e643e38918994318fca15823c98fb0c0c0774c758c760b9431b4c7185ce317e35d86da929f1f0c3bb88510fe113264c2894f04ca262c4af88210d9219f43ef873d0992189c05e8c5e98d7164c9d24c5f84060dea49cc34104e60e1421747a588460d0447644b38f921fda092c3b1024a12ca265c10502021712259c7670f49048e25981231272132a61cc76310721e8a148c351052130c636c93788207040cba28140983f23f43048388983b0d4c21d4c1b83ba10e260cc353087122c61d5842f27465f8239dc2a9077d13ae2b5859881f30ec441680f91e52147445888b926e2263c275873b0f45305e7af8466982b1dec3d94c11804200440744bdfa98e02aa5d3c78f04920b52202c0f708092e8eaba938b024104a6094805a97331e5c12c839c97231bfc12c8702970f5084aaa4b7d9ca63a341e78e3c922f543448b4b67aca61984223802c96b31ad437f448d82021232038c049023a01c25abc7eb05ca510436f96270c6a52142679550969b0b3c15c905896430bcc17c9200963b0f546884afb8f325a3a576c6b52b622f249ac933a951328a499d4a75a9d62d5a533c24d0d89296617a939894a7181c4374a498902195c8cb4a4194825222523ccb1195e20ec6404a418c8e54d251fc19b2bc928f63cc879708bd28e6302856b15f528ce443954c94575b0c9ac975928ae166a514c56d093253c2513c7e10fce2f2218bc1fd062e4cc2431c2b910c5288e13480350fa9288623d92f6943f0e4414b45b98b723c1a505c245067225ba4bec2490dda25f24fac0dd06f5269621482cd068d1c3e75394630ebd022e02b848301150b4616882690e1d0a46126829093473a446ed499f9bb6066405894fa8ff31fe4948499b8c3a014a4aec4f908cd254e25191ba927f226c49ec8bd0299246625c90e89223125ca5594da92171c54138952c91c705c40d6489980c2196c231486385ea1a42099c2f502651fe644c809a8fbb238cadd47d5808e4a4444c93288e1f1c3ca9647d1879e31ba3e0c103027d1ef602b848126291ea623b84ae8ec30b94909475997de301c1a08bf88ea70104a07474390a2557239fc7670a1e244453387a28e6f218c3094727882a4452382c67300820c0a375c41d28011b1620e96548aab1dec2aa87b48d7b1dec29d87b489931cdc39f84c88d07215421d46738efa458230ec10f1b3d186e42f843a8c271dec2a687b4824703e4288812289db03e425980c309da3e8409145f58ef64d922f9c77304123b1c13b45efafba283c36f45e3858256922bec5d10af9172e18492e48b871b6c172863a8b7b163426d457f8cfa326a2bec473262515ee21b975e8ae32344105452d8ce227aa263c5fb03422e62229d47126025092206c0312d8d10262ad87b4877b00fcb2e43bb86d20dbc99c42eb85f2541a16ed7bd08cd0b5e63583c918f50b5620480f7170d0afe2ef85e323750ac66f48cc085570aac6858d5b0d1a362a155c2ab19fe1a2468442ab8d1e1a2c6ac42818a5a0afc16b905884b7096c6bb82dd1ae9096e12d8d91107a362a12dc8430819094e3ea8bc8849f038c614424b904630e2114c6df0c7908064118c4e837f1e1c31e41af8e0220620b9c415103501fe01f807e81c7567475540e188261044bd640b389364ff2050c56d017501fe13f85bc80ef3e2c838826f2091018e95a84a32161016e669805b00c60e4421c81e303ae077403b807f0142357cc0c86c500b6018c1c8843903c6075c0ee8077049a01fc050845306f6088c1148d5f1fd6334c2ce825501c2038c37080b281c7126c24a97e281c3289451397e28167196483682d521050286669859d0496093c05e80e101a604dc05080e30ec205cc01680b32b9a27b429089d482e7124cae785bf223200942218d6b02c635c2071c1732fc6573c51e8a1f14aa29145288a41145615e429080fb077502861818281071101fe031807704a2092c127805b072210e40ee81d703c610ec1cc86c519a657649c6885510be21e413f82810452034c09b807f02e63f84bf181af16b2080203fc391087204dc0eb81dd03c606fc2218b59182258a203bc05b00c60e4421c81dd03ae078c21d86c519a60da403b80a12bb24e3442a81f701c2034c09b807f01c6096c39c82532b9e01840df425ba2ea058c83740e3abe615ec53a917280ff0e4421c813703ae07740fb843b10be215441081e303660e640718181037e3d7c129825b00fe170a12dc25b026e14141eb874322320aacaa187eb056a0baa129c59f0a0a1ce20dfd5cd005a06fc4fa87d1136a) (ReplayFast.packedGroup 6 0xb348254675888648b4321921e8b8735844dd432b8ef218ea0b6c55d010903060b680c105b6111c6a98495004a1844195944f0db6170c79b8675176619ac5878bce8ceb19a43388b0f176d170e24a816d01820b6c19586db1aa618440128447289e110c32e8bc1175e3cdc33e8b0f17890cae24a8d5302da030419586df2bce184422290e90d2a5fb42e146118886111c32e8f3d1ea63d6432187111781170e0b68d5301820cacaf38611092a1b7c3f285c28c2300ac00b88fd162a08da2e1c4951aa605b4060832b0dbe1f2422184470cba36242e18d810cea18445ee8b230ce2396a308c82b0c222c6c1a8829d15a119d65e2882b1795184641586e7152e19d494345c39aa605b4060832b1b12125436f87c90886111c32e8bcf17822f5458b882f105a2cfc5d0829d159a10441a88a932ae219e46858a5714990a7614e86ed24010cae22184470cba0b8463a86d90ef2262457183530c220cac2e18a8d179e2f0433c8a928b874a1c8fe82ff21e10cae5668ad1106e2b4a060c16d1aa6125422195b111ca0cac7a88b7519961a542e18a2f13121d143c3878502e6105421e90810bfe07840f18d27090e03b407180c096eb05b4472832b1ea21254ad88447004a513c79b4ae3892a1b7c1a789888b8712542238bc90f86170c36f48e5892a2c3c3d987790db51d2e3a587b28657125419586410e024e5c47286ff078e2b8c33a8671152e2c6c1a688b715760f2c5a14ae38656190447284950dfe0f1c9cb8701179e2c5c33c8a93069a22dc55b83cb167d0cae6a9816d05b60cac3948ae305b6111c24a95b1004a468467a4ae39aa605b416d8d7306571254ad88d53088e110c5e78bc113f619846d98a9307222e445d9868f16be121c34a8995145e2624a10832b269d1a5624a8447004a46849cf455b8112038a204c44b24b105b66a98495092605b41ca87930f2a3d14ad88f590e2e2f545e787fd105a20bc7a78ba1167e2dd40ed843c82db05b483c816d092a354c204855b0db627ac2219077002e007c34a89890d421a8c0448f8d08de274a34ac717210a12541a787010d2a35ca2adc16d092a0b6c223802523420ed2204c2db092a505422286dd0dbe13143e48409156e2c5c1e895d915e9102624a86df088a1b7426287c91b0a1f0ca0a8717210a2d6434a82bf2efe412a0b6c495282a3d7416d8495088e00946c8816c857f125422286dd1b121f0c262416d82da0b6c24a9415088a1b6c31884c5057e10241c08ae31a7910266a984090f6a124c00b802909ae31f42ad859495c712542499797087926266bf8bd1179e20ec59f4611803e0d3c9a842bf9aa6262468682bf081335cc4f542bf8c22354c00b80290d420afc2a6840918f90afe5aa8ae30fb60afc5d44ae395c63f1a308c6111aa534366a9801f051e4df4308c6110f6a28be6db8ba5175220dc5d049899312061c1c08a55145e1f6c1b9913482db0b6c24a94151aa6005c222801f1b261b7c36d82e10c62131468c816d051e265c04287b5026a137c68681851c8e294652a8a4d106e2942686c4932ba634120b6c16d09463f0a0b6c16d1eaa110c05a801700525a8425191f922fa44c41dc837307022b6a571c44324c211bc92a416d9b2e05b468686a106062c245b283d515c534366db8f750fb62f446b88ba882db05b40be83811b4a2d543508d0d1b6f36dc5e8884317b136de41e8839179d2d565aa8b65107a2d7a6d2c4430c0a12244e9416d892600ac00b801f0052110c0b685990c0a12226cbc1632b69346624a86df05c2354c1e38d9702a605ec7ba84930886166468286051a3212245b48d9f816a3f047e2846b1f852da65b48b65104a2d7a6cbc3b3092a1b7c17082d91b2e24349a284a32b4a47e26cbcd53092a1b7c17083c71b060ecc16c83f106e63d54bbd8d53092605f4b2885992e2236566b88a4c9b270b6c2238495004a36468d08f549b1b36045ea882f179d362e5758835160136265618ab710562aea6c2c49500560b841594d819b0220cc4228bdc9b07360c419883f17c1360e5ea882917a136065a5882b168535fe6bf8b47106e2d0a6bfc845107e2f626bec845174935e66a98d7393de20dc4f94d719ae220dc41f8a5103c22d0a6b8ca5517b207844228b469adf579c3e190e89adb1424222844313de14bc28a89af1c62276a6b5c02b002e007c01495cc9ad31e144eb4d618cf227ba547c01f26a12a363338447151a2a3c340868b175e35845e24d658062148a546c4470ce219d43348a97151a35863bc8c749abf09443324d5b93ce1b9c4fb4d598946423a6abc7830479355625190469aa7339c9354d4f8f0e271a6a6cadf07aa2c126a3c58f01be153c26e4d4595422aa41e88ade95430f2c1e48aa09a871e5c1ca83990f2a0c943834d41938e0f244e54d3d939e27cc695c3e1138d236e12282d511b609ca694c00b0415349e24a95b1088e005c00f84432bc64e4c4fd8701069a579a692c667090e274a682c4930e8a3412690c4431a3f038cb144d1d8e5a1c6c9694d19803e005c01481352bd65202117c21d045e00b268bc0572e6934462e285c10a6e140a687cd4d07920f846a34d0d97522bac1ea8b109a1733e4a104d098bf64daa682c7550fca4fe2681c59501ce166267fc0ed2d6203a205fc62f0c6a18cc05f95f6945704dc26b817d145533f68b0878c99f7))) (q (ReplayFast.packedGroup 6 0xe1c12f80c108821a5600b801f0886578c68f45bd83ba021221fc411064d06be16d8495035e1b6c318843f04f61e4c0608bc9092a124cae59795087510fe24a81af0db618c4319827b0182354c2228a2f087e16f42628615872a10ea2decd53145e11049c381e30c2910fe13d838704be030400b801f071616f421f81e3010918566a98a2f002e00a42208ac901d234140da8d94835f18541c381af0d2a0cf44df469584f606bc1c380c1156e0cccb488acc8c2b09ec1c3825f0182354c24a84470056110c36c93530c2a3bbcae5843b2d22103c5478703056a199459086ad159a2b5c2ab8831158d1856060827b26a60e1c12f86d9088e110c35586150cca5a44a8b461584f60304534461180ca122215fd1d922f909ee30a89ce835f12540d782bf0db509d613d838304e90afe0608f311e66111c24a80250c2106be0608f331e6206bc9148615070e097c6a984950056111431984c523a61a5436c87c9056647b41608aa9057e110435086e715591a560608443243e185434a8a77168e354c222844313122cfc503883d104a2cec5998b4b08960a745974a7781820e1c12f81af24521b9c22046959aa618540d780c124521a5453b8b5f16d2572c6bc4a77818206bc9148d530d4235e45e78bd1104629a45ea4695964e1a844c44615870e097c0d780c11aa6108c34a8615245229dc53d86e714fe262441f86a116c91b9e9108443243e11bc2358fbd0dce488a53fc9890d422d7a53dc69516e929de06089f998ea354a4adc4a3244123964a990388c2b18541c346958182354c4fc86948dcf005c00f939c8d2b03046a98495088e00942148f330c2346843084615868227aa2decf312c8e3af229dcd8b0a7620d41e48b228a770f2458843878182354c34a8a7711ca0e1c2de87930eee185453d86e70a9a14ec2a882db179233ac3e18d8b12b618963128a8a92b71a744ad46e794f62a5c3738a850d4e1a745bd8b4f16ee21242258b710a822db253dc7770f260da45e487c314f62a744198a9294f737c457146e78f261ddc373869d15c647444fc8bc90f862d642149221245a1c5cb6c49f988523cc24adc3c9152e2c24589844b16191b9e00b802914f618945458da913f203bc0618429224518964248a928c2b239450985bd870e239453b8695035e354c24a8447088a110c2de861525e2107c36e86ab0d5255748e897e50b3e18941d58847108a2e8497d85b314de2e3c07d89ab16f61e042c696768c4b2c6c1e48af88c2b0e1c5698d8d1aa516f61c38ad31aa636344728695088a1e543e182db09890e1e4728ad30d2a03046a98495088a29fc1c38ae31552342c3ca87c30dba18cc2628f1f059a3cc21c3cad314fe239434a8d5308862cfc1c38d8116961a9c34e8831164e284c5ac8b3b16661b9c2a0925b08962cba1c3cad311ca29fcbf28adf0db22cdc3b98b3f14ee06bc3638d53088e110c3ca92f1083e1f0c59d8fb12aba1854372862512b6251c4b089850c920e0c1c385bd16861ddc16d8bc88b7b167c22288432aea2ccc28485b3165e26ac59587810b79239656986951aa623945e589889a1b488458ac4a320c92a5e2218429243d239656988e51aa529de5698d53162a29fc6868d5301822b4c58a8a7f152e1e4c53b8777152620cc19d8a9d1e62295a54bca7f1526211454b4d0d953220fc5494ceb8f26125422380250f924684ba14b158d2a1254223802b004a2c54b8282b519d61e4c3518bcb289e1f24ba14ceb962a125401582b515a6354c675911f1a17360459f4ceb95a62c546a98d8d092a00ac88f82b4999710847d84bcb892a2ebe35186da964333ac5d78b2105fe47b25d7d0d705ea437a58acbaf1aa6030434a8ad305ce19e45718b1515522aecaec882f15860f1c6a28aa4975f1a545d78633092a1b6c1e3836b1aa6247c3e4839517921ddc48c4baf8d2a2b4c5d78633092a1b74bf28bca98eb10a421591b2979735044e74bc58792271a5d7c63316eb125436d4b15892a1b7a569c0c115a610ea571c4950d461b72569c0c1092a111c015801f08860e4420884150826103c05582b52a2e19944f58d5b19d6270a568cd53123327ac4f7882b13ed23965498a7f107e2a6234ac6951aa606bc06092290852239459f872f24c923960d780c12452354c24a802b2d2210ec380840f250e0ad438c8e5b162d1a5632081af018248a46a988e508521a52472c44708864d4c3304695888e110c59d89fb14fd184683284a724490a762a085b309fd06be33388e50182354c4f5872b1e62199c30881af088e110c14e89891b021a5433a89fb1b662b4459b4675978a19f45d7429d8cce03046a989eb0e561c44916829d092a111c2218918853b030421d41af962a2b4c6a98ae3162a19040608495035e1cac338867516862ad421d41af9aa6199c3088ae3162a170c32080c117662f3c59f81af05b60a720d7cd53092a1b7c5e88227104650841498bd5072209340d74611892a56c4308429d8db22adcaf3877f092a110c5e486951bf65fb43e48ccb17aa2b3414e8b16962b199c4724ae38cce23945688ad38cd619a45e74ad1884603046a98ad10cce11145e78989176e1cac6c086d91e623ccc6b74ad18846199c6a984450f362114417898917662f5436c87950f86579c16d90e8951b1e5452bc7c317911bb690f91f7057a41da33cce6720ca) (q (ReplayFast.packedGroup 6 0x246441f884117410a06062812302a6005c01497a90c2603ac33940c593de031414086bd1aa50a060a38d531312051c0628b4284f70a74062c0c501820a0409181471aa6273c1b48783151a20bc1e68b22818b048c0a981471aa6005c0148443018a03c407487812b0e0d8c26b858d04f62cbc5998515105a3d1c7a48a5716950d8e0918153002e00a40788781028e03046a9844509b61fbc2a787c30c4a14a459940c5828e03041b18adf0fea354c0a38123070e2d2c4168b330b1a2cac06283e907a62aa458291d10f92007c88283c302b2298c055910f217a17ec6d6438787a6447c58243639aa61114423882f108a0d8c3c084e10b1a2e821b1c0c10fea048c0a98d530926165c1b1842b07be0f348878b0115b617ec578436386c6447c1e68adb018a2c2a1b1cb85018a2c0214ec123028e2d0c14e83df15f10a7609181471686030414083cd16350a063c18ae084f7211c4228ba08247048c28683631366051c6a9827b131221144238591174109ee091850d06c626cc6a9827b0b221c2c5d2427b8dce048e2868363136603046a981230b22253c204884910662eb2091c50d1aa61c8c6a9850d1b060a041c383631366030424a8493088e11143be949b0ce64eec9c48e190a1202f40be8d0318ea0a742ab96cd04f614ec11889f3107e2ecc5088b7b15262e3c5af876b075201a4091453b957e20fc55b4281870e14340608d53092a111c015844504be14ec6c187b91be21df447e938905160a023dccd530a1a097c29d87238f7227ca1c3c38706060e1c2868363136603046a989ef107627cc6a985910f06285c3124387828e354c1c38989070e14341b189b31aa616443858d7d17411c2e4248847179d18963128bad105e2e92312c847106a2f7229dc0c1129e26cc1b185910a1a354c24a862508122c3c34e86ff0e1510265ea883517410e1e1c3877713660d8c2c8850d0182354c20487570fe110263bb87931792253c3e4853a870f0e1c0608d5311b62bf42048a990412478454c820917a21c8c8ed44098a1a354c22384451b0610249c483c9163d24665d4884917a1236e2868d530f7320fc1f08af4870f14341b189b30182354c3dc84470b220e1cb5d8b9d108e2eda1c3c387173a20d44a78bbe8f73278c06083870dcf27bc6a9850d0d7b20ec4f94529905a2d2a286c147139d0d8e6a980c10fb20d8a14ec44508860a721b1c36313e5102606083871776005c014877b1702102450c852918fa030c89d862322721eb435391330a4e2d92204c77b1702111c221850d0f5a15742a489fb16ca2e5c5e3866d0811143622284431b9238c43dc869d172e2d945e3850d0896494a294ca19002e00a45c08c7d1f390e1e22387790c790d8e06087f485db111c31b863d0d46581a0a3cd53092629dc29481e10d7a10540a382ed0c0a17ecb88955d14a10bb60a38a770a5207840608d530fea1f6452a41478d7a105421d8a770a52076c35e911f03c60e1c33380c1092a00ac19886e7056a09ec4df89cb138626dc4d7835305da0d8c0a389bb04063c141d688da8dcf1af488f80c1092a00ac1a782b30dcd1af653b852903c2030424986bd0fea1814b888ad08d7b29dc29481e10052005c0f180c11aa61af43ec8bd114aa2f840da882b01d61cdc5ec46bd83c2124c2cd87371ae62f3c5ea882317a114a66a989190a521af45228a07145e2e845ea8593104e2f42522c5290d7a03046a987f50fb22f445d4883117c128be53b891903a6124c29486bd0b8207740be8673140e2e845378a1116f62bd45ea80c30b4a44da503c52914ee24640be86730d7a03046a98a8f0e1514a653b891903ba074c0d983870cce03046a98a2f0fea05f42c9938d148a29345d28aeb141229ac5b883a501ee14a45034a4d908627ba522cba114de28445e78b7b15ea03dc1d28521140f030c5d146bd94ee24640e980c11aa6124c4a78a070e165a045e885bf0fb21af42ca4a0794ee572c16d80c1129e105448c81dd03a60e1c6a98493140e1af42ca87d913e5281e3ca84930056007c01485bf02223edc1ce92dd25b1246653b80c11aa612542498017005224644f5870b2b6229fc52683690252520421d80eb2922436c5e48a07078e1f0c51785992f3215445aa87d9163e2ea425682be940f0e1c6a980c113d61c2c53f8a4d087600a448c8a770252005ca40828b092a00ac37f8703148a281c1a7823a949b354c06089eb0e16246453b8017005203a40788a8b0aaa1e043f887c3148b03046a98a7f152e10ea48cc493148a03043fa85970f021fc43e487c3271a24645268af507a62c5a48cc0c11aa61c2c5478918952f12543818fef069e09ec6234a8f892a1c0c6fd86ff14fe03046a9802b002e281c21d823d1fde0d3c1628ab110622b0a522cd53145e19cc5228a4d17a20fb457a4a45892616640da8a55107a2912140c2b3137e0a0491591ff057a420a545cd53002e00a407480f103c615545174a7794ee27aa542c02b002e1dfc6ab42c5858a47fc84182c323c129fe24a8a7b88225c8a53bc4410182354c3858a77062610f253bc4951f2e1c0a385ca770e461c2c9344a77a4ce1c5c9454a698d922aca2a7c017005203a42a780f08dcf09ec4df46d1836a26ca1c3c0c11aa627ac1c3871d0e4649921c3d2850e52499a13dd347201a3a020d7cbb30da22f42060c1af04f6) (ReplayFast.packedGroup 6 0x1cc21ffc4470886357a0dbc9f30182081c24a802b002e007c01489cf138627ac19d83ff036e132414e88570e02279cae686e92472175c92644c9938627ac19d80c110421254223844313de1d8c1d586b10e02094433086670d3e1a643d08979099106de10389cf13d60cec79880c10f2a111c00b8445003e167c40588070ebe146442b85b70b6617f44f789b713b6145413283ab036e03ec04389d31366351c34489ab13ad0ffe10389c3139e27ac19d8f3113e603043ca8447088a0ffc40588070ebe146430091b28a33273c4f5833b0182081c249802b002e007c014886f2b9a0a743bd89e70b2a275c3748579248d0ffe4e189cf13d60cec1ff80c1092a1a0c28c886f053a1c04358d42d050114660608821088a110c304885709fe27bc4ed8763075610bc48d89870f461e8428c8d248d07081c8d945158f2a007c0148443090e122428a94df010616dc2d981108a5f0bfc8f74515888621bc35384868a070e5c14b432b8a060cac5c4852f1725140e5048a150a2a2812086c493088a110c27f8503021a170228ec3a51bd62d1228bc44508860434283434f8ede1d8c57c432b8a3a145c5d242858652105c829423b8056005c00f8029139e57340e289ae84531254223832b0ef2089c36f8636835f06bc55f8a69156d06be0d786cf0d962eea103c2070662111c4f980c1104227ac11d866705160a1414782650a121ebc4f787630f3e262c4bd834f099208a436386cf0c7a26fc3c38353138e0f844e742298476081c19889f301820a1414782650f5e1424410866713de1d8c3cf898b12f60d3c264869913ce274c14589eb092a111c39a8733095a1b946ad86e913be270c2fe834d083e207c3a282288993199c4f580c11042111c22189e30d521b2433286e50e650d3e103823b051e27cc13285090182208433387af13de1d8c3cf898b12f6260c4b089eb06621a9434f89e313ce1b247c9873313861b946ad834d06a226fc43783d90bfa50b44e5423b9a42110c223820713f6279c4f58289047619c433489ef0656278a11dc2070886111c4fd89f313d6125411d834d137e1b7c36792848477279c4f5849513861c04be64207866226ec4f9820704760b564f789eb04f3374c3458983133a091c13c806504c9091e0608821088e110c1c28245048e18b44e189e713ee4ba4372956c85030f3c4e5423b866208ec12ec9eb04ba099622184891b3e274a12ec6671376005c00f806501121a8434d89e313ce1dac364825d0412271c101830284bb551413a423b802e007c2218d21090e0222103c25d040e09944f7416d802e007c0b6420793e609741038509018226ec198879b0ec627ac433868b0c5a08ea103c509137609944f782070d1627aa132c017003e34840b6c16d0111081e060882113760cc43b18f7313162384103834f1386091411dd31b00ca3482103c9bb0056005c22189bf040e477c4b7823b0486091c7cd89e684bb27cc060882113760cc422384430cce1ebc4f589ef1ba6260c4c5899d12f60974132886713ee2b744e1834f137e1b3c39986e525d2356a103c203040a081c4e3960513c5099606087af088e1114221885b139e0d741e792f113961aac9c487871a5509764f989bb018227ac3d789ef1ba61d8c3338509066200ac00b801f005257344328265135e0a044e9862d1dfa080c12e869713c608244e393870f12275c2bc84c884bb27cc06087af10de21944f787630a120cc44dd86670c5a3bf435889c3003e4d4413289af086610dc4f58dd313060ebc3c582db092a00ac4f3870104ba1ba47ab82d50d0626da358c203137612542238443069e4bc44df86df0d5608146a7863c8c5b111c2218245048e270c97889e6850327bc4dd833108d256241408245138509964f980c10f5e21bc21b802b0052005c00f95cd137627ac4f78dd3130a09944c193710ec618b435e89d3095a374c4c5897b0cce0cc435846bd8a12154c2a389d713b615e48628ee3136e02f4b8546b18182208436687348d071ebc4328795088e111422195ff0356158c80188070cca1d7c3c286aa8c5b005c00f937684f30ebc13c4625872e050a13cc27923ba374a195c44706550e1e2b683868c27125c57f43bb8776564a1c7c38f2ded048e20a812285db1de417645b985765aba2adc68b1415155620a86828a9f11d48f5454d87ca366212ac62d28c903fe07f82548a7717dcba845298eee33c2286c4b90b7113be20a969a88130b8cb9c4099806202621f4d6ed20bd0f9eb7696ea80cf000403343018582335203cc07906010e1e3aa84ee85971c4c16542df85be4eb21bac2cd06e90d8eb0e9392853b111c22197d48503111c00b801f08864bc4358855a849309244e142539ad607844d94147881e10ea091c49509260e5420782528183030409180c5818a05d40af9020818b44140b1900881830304062812302a6005c01483e6818303040a387f5018a1df409181530926005c01486731c3203acbd48596828f354c14e8d83053a051c6a98b4b168e209c1408b32853b051c6a98363053a2d1c1c38281166620f459f4387818a048c0a9801700520e1c1f3c0f10aaa03a21c3c14706c60a745a380c50246054c0608d53070e1f621b1c0c50eee0b6c546429d86c60a721c3c493088a16642cd877b0a9a137a1b1c3e702450a76091829d07be2bf214ecd530502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc4eb40f783a607740d9812302a606dc22289d704a626bc4db89eb16fe1e042c984db040e03dc4e38509017a0e8c09088b9131e091c410883118d61f0c4fb42478246354c5a2885f13dd081e222859309c100962238443004a19720dbc0c1036e097c09184470056005c222801f00522154430885f13d627dcae689ef0d160ebc3b3816d08160b244e189cb06d61f248e889bf040e289c3af877f0f062a144f1851b0d964782103c9f7005600a400b801f2b9a05b44f5849509262dacad8844708864ba4102cd5b1efd05b60b68290836f048c223802b002e007c01489bb036e13bc1ff89e713d6356c060882110c2217cae689ef1ada1d9c338879f130625844ce820513c61dfc10386a51f023e0c5138636840f048c0158029002e007c43095cd09de356c4e984ad24d108161ff89e7024613bc4fb801f12fa56044e1838506a21044bed880302da02920dbc9bb0982048c24a84930056005c222801f0052110c4f58a7f036e009437f829d0d3e27bc4e9827b0a4a2184ae684ad1e82497c97c855f0ad2132c53641b78246215406041af8f9214ba0c0c38b087105b62cf85a10a2e276a091c1b7088e11140d781810246030441082050a1205b44dd89f313d6273c69083a70cce1ebc433886f13de17f43d3898b12f60f3c4e59389285a1e1c37285150e6505b61028123018206dc00b801f011202140b68558840b081c102422983aa0c0c4374207835e0e240c081b704ba27ca102c181036e08120dfc231037d08164f982d51375048e10281af06d206dc1038447088610e41c98391024629fc02d87870efa199435585ec840b091c0d782630452081406042298302081c24a802b055e27cc11489bf0cb241ca102c821036e06bc102824704c6060410382ef137627cc69082651386080c33385090f5e091476689ee848f06bc0db82072d22104421c8205048d098e24a88a50db5091e4108181035e06dc2238443137627cc69082650cce14243d7860910ca27bc31692f11d9a1aac1019604840b005c00f8085025e016a0c0c1b7137627cc0608821035e06dc1408207092a124c00b801f13d6060419e8411137e10e4a8286db0a32278c102876b13960f6c3df89b304a62dfc5968c1b03c2275c4db8085135e16542bc83ad1fca1f7c7bc8263080a2662102c2a9152906be0d781b7137627ac19e89bf0502060420889c713e6081c24a801f07aa272c1c182a90e7602942858b91065106be33081af036e081c2d38279040626ec4f989eb13de271c1a78205048e26bc31e8d3d07aa306c20789ca848f06dc4dd89f31ba6260c4ce8247131625ec4df83af106e56244e9869713ce271c1b089f30cce081c223844507aa272c17486c70c621ccc9c48d5a85d35f4c17483c3055226dc5d389c284f3198433381af036e26ec4f989eb13de271c6b997ab04f2260c284899d048e3b3228ec7690a39198633081b705021a54103843908220602330c207245227ac33081af13dd19860db868b137518f64f989c707da26ca2acc55910dd17b60db8017003e0214690452f881e0f020d7c1af036e17b4060852f1a4117b63bc8017003e02240b686a126bd169e0db802b002e08f424a86db040e169c28a91d68b4f06dc28d41af836e005c24a86db040e3bb40d7451b9376271c10489e28a2b14644f942918b4a26da0d7c1b70056005c11e84950db6081c0d7851a804b125400b8025003e00a42218b9116ce1bfa140c9bb13d60d044e741b793e606dc1408291036e08a44f94291844e1462140c1b70d8e27cc10382ef045327ac36789be837f111c0df41b7892a0a0436d86df2a0a06dc24a82810dbe27cc06082910db608a4433851507070aa41e34281840e06dc1c1851b13e60a4414082e8852306dc126820707060a4c14880c1092a169c36d86a50822005c00f8087092610e460d8bb129121b422d3c2ef0a3726fc18ecb730a360c721c1c9f30706089c11589bf07d6271a1c1c9f30706169a2dbc7930f2a219a2d3c9cf07c2271c11183e5137d0e0e24a86db040e0e0c915928b2bbe499a1c1c1b70822080c4f980c1049a081c223844313c60e0c330829d25e20a3443282650c1210e21c1c76b13d61b9406084950056005c00f80290dfe279c42c885b0cd24b844f795cd12c6251c6b68383130a30e2297c7af04c90a064e782a9050114561408d4c8993132428a8bce8a33278c36489ea8a2b13245e0866b1765132633a86690ce22eda1ecc5a7223106de24a81b70e060ffc10389f313ee270c4f589e70182209456e89a112ca261c7c989e30452219c43289ef0ec619c43d094ff0762271c4d783690f0e078c091843884531a8c11441b7836e1054060880f07b2215c4f984c9139d0f663ca81b70716111c2228415018220243af880d13e614644e141b793e603040db885b10b20f62255c4ab05f20bd486c44ab8a5e43821ecc0c110421e5400f802b002e00a44e189eb2b9a27bc6b687630a2a0ffc1ec89e70b3e201c37486710f3e260c4c6896112aa3e4c4f184ab0182208422384451ec617b43af85791ad114563b189eb0182208424a844708861b9438082510cc2199c34f86990f3e274c4f1898b095a1b244bd873087b31d8c0608821088e207ca16874513960ffc4f386e90ce21e7c4c1898b12c225ec7c989e307b226fc11394210c7a1a9436389d3095a) (ReplayFast.packedGroup 6 0x4f6a1e9c28f2a110ba600b86b526760ba451495490e8e193430f92c705cd0f0e80c931887633a44a24415185e605421d6d6392c661f8c5748596853f11ac2e78ccd28dd05461dc81992926226c45e932f053e05421d5c381060627d426a856887531ad407943a78852213218cc01726de07e418c87210dd6266a152c2f305760ee4b909428853f002c14f414982920a921d1c7d307890e161b98c68870716e41dc923e86d712f487443618d765faa1a8c6b52c2e56c432682e8869f0b04a7a432b8b46564218ec2c12c590bbe2b5940485db10a41a542e9802e1ad40488a89289d0b563a4857485931f84a1e42b58ad209742b342af8256016a14ec2f504d20ae43ee42918dfa37da140c2550d860b9a13dc6bb056909e612886991f3509ce00b899284cb1ca4b5b4263833216c44a48951117a228c0a88007289109763c2903e84a70dccb2282128493488c91284c3224503462cf819119d1032e06880030195091ea97950284770f541e98c0a843331dc60383d318d108261159604840f1a743d941bf95024bbc74541b788de4c920cbccb70d0a3302091c1ad17bd048615a96530e0104360ba912c81f30244049832881ef03c42a980e88183128c83d407d88de3e32015c49f24ed00a6104851c804b201c262401f849a1c0200bc0c1002e01f40918495088e1114410885d10a6048400f86410dfe00941d5802b06d21e0c01480f713d627dc6ad840301f2289c3af87bb0f921ffc4e589a10796261c4df810d037d03e679c8f832bb20a2c4a182310d5503de32084470cce170c264822b0c7500a60158121024601f4014402b802e048c42989f7004a007c410802b138e03dc4d089870a5a53fa07bc1210806009400f8641002e048c429882113d6356c4e586710ffe53fc39e898307ba25844df864923a20922015cbc50241009600b812310ba27ba00fc017024621744f789eb003e279c3cb8025005604840918821088e11144e389bb29fe262c1ee8d4111c226fc1b587c923a21d7c4e1877f0a36156a015c0250242005c0918853092a0ffc381802b138e0f744df402b8242048c8e88d4080530a04bf28246804b005c091885302421e5c3c18447088a0da43af87c904ba1eec4108443004a260c4ce89f7032e1ffcbe889c2804b048c3cb8783088e11141b4875f0fc604841d588210f421e9c3b385091b8e275a00fc0170246214c333802513cd005e03e89cf0056005c00f80292b9a03e407b8123040e164c4eb8447088a354c3f487e3036e271c1cf83c913960daca4793890ebe26dc4fb87990f26276c39f89ee840f26cc1298d53036e0f7c4e342058f325a320dbc12301ee1f8c3f4807d088e11141b4875f0f321e4c9c681b704760cac102859309ae07bc78d42058f261e6419584bf0ac605f478d41b78926558c53c416d8f861ddca1340f780fa048c223844501ee273c0db87930eee094c6a982db0ebe289c3e489cb0792271c9c3820506be05b40dfc1bf13c5081614582891a4105b62228123036e1ddc1298d530f26111c19882db10a227dc03e89cf13d61d7c3dd84030f92272c1e489c7270e080c0158029002e007cae6816d1002269c43f89a111be26ec1ae83a70d024bcc2178273136e08ec12186c4836f00ac0148017003e573403e89cf0662048c4f788471aa606dc4e383690f0608120dbc07d139e27bc1d588471ada048c5a2898f10fe4bcc1e489b7291e272a07bc07d139e048c10c807d04a6354cb768207036603dc0db8a2704c6048c4e589eb0f92523c2598c31136e1ddc4f18401116227ba131c123139627ac8e8833b138506de1b589ca81ef01f41298d532dda048c1e481b701ee289c1b489c681ef048c3fb87c313d6094c09180f704320bbc10183c9040e06cc0158017003e00a4ae689f702da271c20395632fca06fc4d089a7135e26ec4f188df10fe0ea43408938843301f41298d532dda048c1238f31144e098c3c184b30431098e123807d04a6354cb7681231e62289c10381b30056005c55082630eee0bb4259823f04f22a92131c24700fa354cb7681231e622a84513802b002e21b4546877f047e098c13c8ab71566099420088b084f30f7418e8af50d962bba132caa5291e2972131caf907ba2aea12ec40307fa2c8a129c0f913bd091e4df833f13d508664df83cb1395081e0c180f6840b2a3443641b782461e0c4e3412180fa273a086c7650cd61e8207cc07d139e21244f540f796b601f409181eb291e272c4e783cd136501f610281b7024600ac00b801f0052275c09081b3040e334c9c68555135e02f44fb80f70c3610ec4f7882110c20ec44f595cd02da35b407c89db021a14e44e98689095a01f43d340f7840a048c103855513ee06dc4eb8cd3024203dc4d98493088a110c1c984131a22079c4db85070b1a0f644ed420781ee26cc4e3820704a6103c1e989ca840f00ac0148017003e048c0db89d701ee1e0409082070b1a57342bb89c70366208442a885f13ee35b40b68219048d094e102843a840f005c222802909c22b9426d4121824606dc4eb878101ee26cc1028447088a1104090820703021d7a103c3950871081600b80f7036e048c24a8493088e00ac222801f0052030442a8861086e0b6c4eb95cd13ee26cc4f5878102da04843af87972b622dac10241218fc6406207bc0f7024604842c981828243)) (q (ReplayFast.packedGroup 6 0x4214840871b00de41ec23584a1210606dc1438f8d291a41fc27385cf095e1db449a892d210e25d44389399034a0bc430d428788d601243b3829f09ca177483f41b788d61c6c2248ff51bf24cac17c90111142171c2f288f925b6421c33c83470ff61fac211886a80df421438d8ed91daa1814250908300de3e3424281b72c1a5fd48048287165250bc1d58384836f421438d8ed51fea4cac17c889b11424cbc47c95bb20b2024c33489a5210d01be302871b08de01240378269036e1d9c511829d111613947fa905911f2177435d907f0baa421c3d787eb28ee21bc15b94728edb181c3f58ca70ed74bfc27f856d0b290c6e18d8769833e5eb23b3c1b72816564239ec4a321021cf41da8ff51daa099c151473d89464204251873d0e6641ec83284a121061d9483f851501260a9681082a520b11d9623587539e6a408239ec4a30e66013476a90650942420c33a90870e5e1cf42ea907f0e7f27a428a473d8c0a32b239dc04b2612248404d934105e2062438093d927051cd635a8bd684f707c413d473389460ed2398c71724591c8ea5985d719c51c2e2ea84ae8dfb228417997b28dd71bac44d46fb8e5a36ea375c8d32c591b9e036913c8d7f0a6435f46cd8bae1b340aa46d18e5e3c32367c643045d1b3649990d28d9700ec02583008d9300eca9946c59f5a578a35fc48b18510ec602583b08d7b5d64b6446b183160ee40ac814c8d471fac7908a408d3f3bac52090dc8d330b04b8a46978b2624d22d8c72d1865163e31c90ca8af304d4b5495e08a6315cc205444b8e36419217bc7170e3648ba174c4212a2d072e2b986bf0815033600280cc809b535c1da804d0396128484095fd05d20bdc1c0d07f201e3fd217bc46b21063fd435a83a92036421c81088c703160564ba941cba9ae0ed402684a12bfa0bdc84090832bfa3fd41c0907b0cea421c83f85eb03225cb444f88cd0856072c1cdc15920410e0683d85152bfa19d42fb90870bd6277217bd08105d3420c133c6b506a256c4174404d894201320c9c56b04e60d3c82c404da1060ed4842804d29ae57f482590810b62064c83242538bd6421a0c9ced900960d3c82c818fa22e191c13940fd8e2e32b2026c3b529ae1a5c026908501fa41940368ff481fb11ac38d964d125a21c4061d07f2cae4082026d4d7076a1a5c82590831fea0ed484294d72bfa01b4832871b009a11bc83d908101fa41fc7c685d700a2030c26b84d52012063c3018ca306e638a20c7d087085a4024220838102d60dcc697858f1c3d030e83f8ed90e3657f4061868320fe421c3fe842d201211041b98e551c3a5c1c40b40fd898211bc83f8ed91f1a014407e8683210d03f621687fd0bae11bc7c68ed70e3619e4061900902d60dcc09288f1118e24344d480fc824b21c445785a908961bba07ec3f107f2064c809884f2c86073c3b682f704ce14c2061c5d726fa408412f964f11ee404a026c3b5210a01b483294d7009a421483d90810186175c83f40c38e3657f4257892f126201d44698887036e030c26b84d520123e3424280fd0c42094a07ed0090cc2421c63a84410735030e7c684851cd90136036906520f6420438d84c100da0ed4a6b95fd20fe3b642eb84af126a24c449b8945110e233c0db8f8d00a2121402686470c62554484387fd2cd610b43eb884f0b36054cb2181cf031e049405e80c3070215e2026c71b29ae41fc2eb84af1262221c0db8f8d090a24dc4678935128a23e47698ed7076a57f43308699210e19e463a844120121ff4b3581932026213c72880fd009a1dac17b82671205198630186608d331c6ca6b8699213e175cb2790268d334df412f90128d2f412c34b8ff5210612fc34c869da10a01b4832469988d6421438d964d125e4cbcadd90588d2f41ec7fa95fd0122420c84086958bee15ac5b5840b0c3b187c012861c8d131ad4a1d46758fd6180c79086748d07510432395508ceb51047c3862b0c8e201457495508cd70ee463745b18e3616c2334c7eb0c0600943d78f2110de198443284152d2e1332330c7eb1e42510232cc4272c7d19362eb88ba8c93109c215922e8c7b20a4662439b87020dcc70d41a987360e540d496aa8c6f00ec180462da34e4e62037c06f0e363b0a30fc7ed236118761c39484804b17dc3f58fd10f5e3c8443284cf004a510230dc1892f59094e01d82cd04a51836235964c8bfb1e3c3c8844c84a705ac12945ed802654622e1c4930b7356c499b840a8b634cac17c85a79142165e47c90ba8b2723e480945798882386a1fec2e10dbd08be02583fc802f005c117455f802e51522adc017122d040e00b81028ab3005cae84553802e4ffa296c0170dd5147600b861c8a37005c3e04519802e575228bc0172675145600b978889b7005c3a944cd802e53c203cc01700f108d600b82348997005c8af44c9802e51b2262c0170df512fe00b84cc8967005c828449d802e2f0a24ac0171669124e00b87c4888f005caad4445802e5452221c017266910be00b92f48817005c24e4407802e4b52016c01700590c7e405860c8243005c35a805126760c7cb6094030241100e025952888031214bfb43ff87fe0cbc1cb805b0f190ffe00b8289007e024c0fc8bbd2baa0b7a1fec2ff279104ce15d813280ff0a2404082e523e218cca9d835900fe4c5a1efc01700a21d4c9b743d98582) (q (ReplayFast.packedGroup 6 0x9da299c92d1242388483d4531876a0134a6b82292c36013c04895fd0d2a41fcafe804d0c6619842379065210e1c6c2ea8e9b126a0e9e4a2897520ca421c3fe85d5074e296482c43a785c61aec37087d7074d113635c853088071adcb384229809e535c11495b685ef05f4a444229876a030c842871320fe4a7c3fd84c681874214024846f2bfa013432187130ea641ec76c929f27921ff4178908726de2d5c82c854f20c9013e04b86c72bfa1124a6b804d018633e41da8f8d291a02040289081051a47c4b6a8485281211a40898505061208a484282f704ee013c8324277895e173c83d404f809a080c49a892d126225d449089250806139c14f85cf0a6614d46158ca9089a013c3b883af0c8a189c46e82768807428c52c905c8613181c35181d11715030e333844929ae01347c6808101861a4c65e86432109030e01f918d0cba18fc6e18747047a472c8b0404d8946412c02680c3246e220c984830926220bc4236892108a219042508f4d09464214b0a908287031ca4786430987020c2402680c3246e11b4441892108a2190425084a32106585c7fa43a98e521c2a1c0c0c300ca0134333829904de128c236844909161bec8324309809a030c7a6896c8187127c0614253a0fe0ea484342299fea523483f40c389463e3489784a3018608a483e8253009a0c243948509012e128c026846d0892421c1d4838120fe535c2e784e70ed90c261298449009a199c284804b094611b414f848720fe2d7428a42538946013412987132109094e025829f0946013423690850c8608bc3c84229894641f489780c30452094c18494d7009a1ca438984a3210a112402686672bfa19ac251846d210e41641d4907f2e5a226c45e967920410c26251907d09460134114871301861ca489795fd08da199c129804b0892421476c907b210e19acb45944107525e7482c90090c4241fc15b86eb0ef9094e026872d162908a6061912f0946168411494d720fa012c026846d0e46128c83d907f0bee14541d48253173d08a620184a320fa27a4251851520fe128c83d86052d1632b480485d506e6421c63487eb27c20c2421b82288807013402584a308da419413584030b32535c39181b720f91666251906520fa01341358403094616640dbd07f036e4162201c2b908051666026826b094641ec2cc9059169a100a2ccc04d0096128c2368599210e175425787871259166630287eb0d12010cb2885990c4240240a983752042336446845a1809a030c89784a308da42143219413045e24a4495890712ea228c49886ef268212bc2d28796818744bc2d080c301021e6a061c4a3009a1e7c251804d08da1e9ca6b85e7095e24b4438879b0f721ad4048907d088e030a3dcc4a320ca013423685e7095e24bc997804d094642143a995bb0f2d1e9e3cd8509089252345c594e10a12128c026846d0cce1124243944520fd1e861dc8aa28f37128c7fa45a189461dfc251804d0b421e6c3cfc72d20c91e6e251804d1fea4194028964904d64d441789059169a21ca2d0c4a3009a1684349c7130e5a41d22d0d12f094601342d094d7210a419432188630d261e5e83e8791a0b212fc83f4693809a09ac23685d70d2e12ba2d0d12f094642147fa948d20fe128c832907b009a190c13584a308da41f4302968b2eea402433c83730b4223e44ba887706961bbc3c8869308461fec843879b0fd621a22d0c26b0c8611b44948935290e4f2c86980090b42082c37788af11a11e4641085d50ffa1bd46628cad05e234ccbd6478b971a0bbc0c484e52f4a4d023bfc0811fe91d4e23685cf199a4732335c6b506160b8488b93312abe5e743bf965303fe03f2184c6092b410a7602896c08327180ca8940fd81260c2ca6085c32fd101360268ffa81e70c2417093e8809b0134bc0406f8162057c067404d81fa03cc251804d00de0a740c9912f0cd60ed2386c49f215119ae2378065089217ec335870d20f6122484290870a2a17945a9470d87524212335c2db004a421476c908717b614549ad92dd01e9064e14e80fd01e6128c89783b50092064a14ec06f09460134335829d1fe919ae07e80f308de0194037844909460134335875320f6122483e85db1932324c38b8601210d19ae07e80f308de019422484a3009a01bc3a9870d1fea122426384bf223e416433590208ea70b6ca9b8ff48e1b019484184890e1a326207ec733094641fc07e80f3094601343c5846f0ea641ea3c5d0212d164024062899e8f1301243c3d3090efb5124810432ba612248419593408ef315bc20540fd894603f41da476f9056327a14ec2db0edd03f6897806f09460b6c7fa80fd06a2421207ec4a3009a01bc079907f0892019423786e5053a012407e908720f61c5c14f40fd8c0a03f4843429d8fd610dcaa3829d0c0e21ac170942d20b24084244866a8edf3b64a29908481e7128c079904a8ecf5034a0840fd8baa03f2079c06f09460fd4251908109460ed4037844909460134250876708d61dbc7fa90831bf241643bc85fb069e421435a851501e627742f290868ef311ac7fa875320fd1dbe16d90831db2063a3b3cf8d132e41ea39ec17d07763422334d77106122eaa1c2c37302ea032a14ec4370fd6181c9f69531276a21ba143c6052edd06de049851480df2c54251806e834b1f84433406f8e7a1124026904b076a) (ReplayFast.packedGroup 6 0x72e0e585b88e0b5b94a2446fd809a498237dc04b009a52cc9a191928dd7013491046e19182227c9a146d1859e0af48e746cd9eaa11aa313c04d23b647e401c82cf0c4d1afe0269264849f013412746ad81c61afa34ec6fd293d1a4e05c85748c9b1f0c42987f28c8b214caae462784d6012ca4f82f31136227446989072a4a541c33f959e8c1b1c0455a832485ab124c16a87f285db1cac17642b185621a2c65f424f8a6a0a64224848b049d17b63249689236916866198c2f0cfa30d225ec02d097a02ea29ac5351f85048609082e68a9f0aec16691ce8a6b537491a826f23a914c68fc82bb244101dea6e807689d30e3414b971a88d7013483c4451809a43b2212d065169a412a1d3c3911f362ad20a7c003029d0e1e35c8ae884ef07ac0f78a6706b504962679485081501f609a931f011a135c243404f85ca0a2401f94952bc5013625184a1009e01f40268449074e1d8484140c388d641ea027c07d024a030c025804f036641ec8328b4908d6404203ec4a104ee0e1c03e81250186012c21283b52bfa01341d3828b1db2420c7c68633282a1144a20854e84ef12841c3807d0186049413b804b076a013cafe804d210618cc3309065210e17ac8084387894201341da8387074e561484143a7a10608a4adb81250186012c1da804f0c861c4c11787230f210e1e0618097084a0ed402781b32bfa013484182770c6647c43308329088219245908c5284ef08a48408125018657148324125884a4212061cff509420e1c212804f03660134841908520fe01b4832871b0186049413b907b1f1a18348f889350a624162092c04d0c66109484290650e36013c2eb83b52bfa198484383a70ffa24d4257846f1f1a04948f888f1053f599482c40c3884a421402781b300da419438d85d7076a57f40268229210212bc06189351f1a25d4274829f20121b34810438789423fd41c383b50b3e10942bb804f0366420c8428b4920f61a743cb846b0e3612bc49a853191f25992236c4d929b50e1e21283b52bfa3fd42fb856b0122420c30f8b6b081652141c384cf1fa1109615183b5009a109467c930d0d1211b4832872f210d11b61da804f036601342128cf9261a14d2227c441190d10961da804d084a1ca422782e52f3a421a227c79f084b11b4333842500960ed402795fd009a1124391844f261a26543f2907f0c5e1ad428a95b100422d748748cf3090d113e027846d084a012c391907f009e06cc212846d076a1e2c28a864913fd109635a83b5009e01342128cf9261a1a242d086db089e3fcc3978ffe889f33e498681b30d121ad422086492bfa024428b85150ab2162c22785310bae352a2d0c04d076a109467c930d009e06cc29ac68908821924643453182b240b4765946a889f3b94a3590ac884b0ed4afe804d084a4c344ca86350c5e1f942f64425876a57f402684250e5a1ca47f98ed1245e145c8608688884b01341da804f0e7e3fd483f9065204251443269058854b05fc4d8429f9db20f7c82c404f8942013a129c6b52b620d8a027c29f04a6013ca6b804d084a0ed4152908300ca094c16d804f0892013435a82e52f3a50549868995210e420424586350c5e1f943948b5d0b7241fc3c4892d07510a9602694d7009e0a94129442588de0a968418ed906c63e3214fc04d29ae013c129829f04a60b6c02794d71ffa3ba4a29429f85ca042c7fa4253a0ca128484182a508d60a7c1da804f0eca113c2988252854b57f4152846f076a013c35a829f009a41ec2129309125a14d4319943b210e1b6c74d81650baa191229ac46f08920194840848b0e5a3262152c29f076a013ca6b804d1db241ec7c68599045242043968425261224b425782a5210e175483f851517b64d6c05780f4854b0ed414f804f009a5e7417182a4884b1094026429f89420ed402790830a6a012483286270b423fd4048851520fe0a7c39695b68b43420c1da804f0c4e3fd42d0865d8122191628a907e8c4f1ad4afe804d25fa18cc36d87e50fda17b65768ff48b4314d41da90832bfa013ca6b907b1fea181428b856f0ada42040328449091611bc026872d1db243a434490870baa39ea29ac5351f19166609d803f0c660a3424290410bda53143d696a122c114d6a6b95fd009e3b64a458ff48a671814b2884d70fd61fb43d985628a6324b4368444fa9ae0134984892126224d04a14844f05e20624272936f27064182212d4290a624c4218cc03f01260c62027c2a3210a013c02684250c660ed429a806508de012429982e50516505488b93ed1fea153e02686332a7a57f42249059210e0bfc38b822f25b619043fe86ad20fe18742444533809e10941da804d0c663fd429981f905c64dbc82986bb0dc2105c3f697db272914d602685352b0a3e3229ac04d1fea3e348f88533854a4192228c04d05165e34237863326de52bc178870526221aac44e8641120e1142212c04f29ae1094adb804908de013432187131fea4f24117853185e2112e9b79058884b4204212804d089211b4321844b05ca121c7c6803f07e6325a212c04d0a620b942128cf91f222c0c09d96f8884b14c402682e508923e3401f83f3084914c6840844ba0ca11b4ae28ff4845311b4840404fa10a0ed4026844929ae08a4b0d804f08de019429882770912112c2bb907f0f2e131c88f96a7204109de23785330896)))) (q (q (ReplayFast.packedGroup 6 0x13e03d80fd21b6013c02682a5113622f48dd917d02aa498a18ac07b0d6a5052186c2c723f1013e03d86b5282a01ec02684490d9a013c3b6917d1f86498c6679130809f0d8c09d804f0f3214ca152d3410242013437d91c484f31764a6640fd809a45f407e86cc8247223c185408fa60e023a07ec1230d6a03f422380910ad609cc03d95b1009a09e482d8ff707720a948ae903b031624fc9a142a588921cf4bf78bdb09120c3454a8b0684f31ad422380910ad609cc03d95b1009a058cb1582790616223c15290ec8617025401c91da854b01349849343237509e6224873d2fde05f4244830d146d048e35a80fd088e02442b58273009a09e40b18123054909e6826900b20b61b2c7fb4123888e024402681632c56048c04a888f0e761142091c039006e447207ec04d01fa4574185846b089201ec16d866b009a1ad4b15827906a20c54b0b80810a2e56c4a8b911f0762162c36d83a71f360e5c0914351a1a2435487c90d9007239f4b3c430b809a03f48ae807b05b60c2c1a8849d212a3fdc82d903b0dc259e224ec04d2c5643b413cc04d04f10ec624580e3057e34ea185cb830616127413940fd809a01ec22482db01fa19ac1d8917d0c6205f4b458451009a18dc84a90970b32424231bc04b009a058cb15800323ca4ac490592a3007207cc23880952a4e301a318c04d0c623fdc86a90bf21b2058cb15803901620ee4b0780948c6301340258637009601340b1962b00061bf48f2914500720c021d8c091062a585c053957d2a2e3e6c34484b281fb01ec16d804d06a243b48be807b009a112435a846b07620adcb1593332abe5e74318862b01f90ec6026816304f3498c001c3b119b2000ca1b40fda98203f4185981d04f20d5a31bd04d201618dc82d462783f20b8cb2c428782ce4092127c80510c901ee03d846a82ab59e48fc41218322280203dc15508a201ec3758155050e189c090824f0d5916662388704849f01348f8824e8243055402690ed089201ec3858121050e189c01f813b0b321cfc0be96a10d7a14ca39fc627050e1bac026873f05a65fb437e473fa80e05768be815d22611bf6905916d1b3a4482313c155009a43b438586eb0242055414386270dfa1ab6026925f22fa1ab4931870580961c1237ec04d24c6497c87684e700960b6c92f92631e8a0b4c37e913102fa290493585d122fa43b49318eaf289257042d546fda2fa1b467578ef6893b56cc24e46758e4e1c0a313c1210e160a1c0aa86eb009a5a2c88d82d324c643b48988175012a223c66c917c893b024c35a849d0e02191ca73428782aa1bac385804d097e093e876917d23f2058ca034155824201ec38580512afa145c5c5948d26a215bc0cd81550996093c5cc881b16b1055603d870b0dd604840aa85170ada52342248b8b0336141c14385b9809a112492f848724c649942389444850f1d6c13341558a2e15b4a4684491716066c28381892c92013409d8155050e132c299948b1e4a3bec78582bd1ded0a1e026968b0da245f477b913082ab04ec30286b5050e1214bfa8587175e159a090c07b0e161bac09085b9040601348dd90ed0cea498c02594b3113622f48be8f4505b6055c0aa94070e7e44c22dcc04d23761bf43138121009a43b402585b9032252cc44f894b2bda497a37ec1210dd61c2c0268675a1da12fc3b0462782421bac385804d0d6a0b6c8dd91db21da00e4167804b0dfa19d493286270126111c3a9816f26151bf68dd926b085a1bf49318753113e2334b6e917c8dfb27fc22341218dd601ec385804d0d6a024422381210996514412791bb24c645f48fc926b0bb222ea090c6eb009a112403d81210e151ab623892648b730134931412185b646ec8ed917d04ce00e4167815724ca0254135889711f25564090926a849f145c2b786890c5e18d4576412182425e720d6ca912cf101ee375804d1f8606b4101844904d21ab402481ad04d2093c1678203094e1bf402686b500f60b6c8dd82670cea43b4935842d2a3e47e404984470ea6498c44f81910bb22334b17424f809a3f0c127807a88eb11cc23a92a480f706b425386fd009a112435a807b24be0c342448764849f06b425386fd009a16e40d68203049d1db624582048b7309a416782030d6a0b6c33a968b24d610a4898837302ea5ebc44b88d9122a08341fc8621286906b602681ad1f85081630296512f2204dc26b87eb2a4506b610284a70dfa013422485b9035904f6281813c835b1ad48dd80e324ca122c8be827113a230a42238a1f0a0606b4bf892628b7316e416d91db1e8a46ec999946b05c643b43b0d1f9065705bca034205840a0cac25386fd009a112435a8489061a497c898937b0ec10cae10284a70dfa013422486b509120c3492f832b24ca40543b2c883124238843b0d26313a2111a195d1db1e8a0b6c0be85b928d6290499990ed24d60b8c21491f918fe0bccb488c54840b129c37e804d089218141028761094e1bf402684490d6a038c93291db2262122c80a8885110622443b290ed19262744195844724c51d96a2891f9057a05d4bd747618b720b6c8ed8f4522624ccca3582e321da05d4a0391f8840b181426b96512f2205f409b82050fd60da449d876111fa122c2b44761a8b6476a03dc269009201ec5a84753a37652cc931473fa3b60c648fc470b894e1bf22dcc63323b5) (q (ReplayFast.packedGroup 6 0x4ec2360d30d0015192e02091070259164e00582e50b2504b61ce8f5f188a11840888053025a12422a6d151202e05e485541e98c9607a42a68e2507a238ea35ec47b1f991ac673296028cd708ac371465d9ebe10ba32bc00b05ca436c5f8859317ea0fac1e88c0b123e2fda2ccc3130b31192e211978703d116ce2b184908b63310c63283eb07a2327448f8c6e8b33545c20a83568b270c4ca8b841506b50ba635a95b109660c4c17444b3abfe3d7c23040f781ee12421e0d12502be45c2179c0470ff1054615d815085db1f4c1e041b7884e175c0db42dd88d225a4a52415b9f2a3eac7dd8faf05e61784213815a84cf0f1c52d83c082c30174677979280cf236445480668247439c8bb924322520584924407780ba59a4bc9400b80ee476c03b804f24a201dc83c82ed0d6a194455a8b5900ee002c7aa82dd04ce048c04986571e6209a475f412382460b9cbce84b284cf0bb47aa826705ba0b6435a8651156a2d649de859301261d6c32b42dd8ca22d6488f86b5156a01dcb7182db0cae0afc4e442678ca2024402e826729f2145416e459385ce18341268c20880b30f461f83c918810bb603b82ed20f10d16aca834485db0b6c20282ed00ee0b640058fc322fa43b40b1830b111e336c66c82f10b66498a291ca3311250bb603b82d9007210140058fc324ca45f413793e324425e6c44b88f905da49acbce86c105cd101667a807780ee5e02136c19102de09e2131c4290baa06de5bc834a80ef01dc005932082470b6417389bc80ef166425187332bfa1ad403b8667277a099c3288b59156a1fec32b8093003228747c7846708d2139443d81b7024641fc7fa902120b20ee413141b781260bc401a804f0d6a1b9430689e5136a2724121824d0f1e192c4dc896704d209b420285231fe501de251859300ee06dc2518035210209bc7fa97c1204101de00584a327c601dc84082990b6241920dbc4a3036e164e23d9080836f19742518733001657f47fa908120fe06dc137859303e60b04310931c8cbb128c32e87328caf1ad4ad8840b0966191c34445b38b26145400c80210ad61ad4ad895170e02204432b83b10fda187c3c284910b2a16cc23045938a2a008c00c80210d6a56c436d87ed0fca5e841d8c75f19e613e4141c49108c1048e35a95b1277a1944189838f061d010e6568837195d002e33585930762010c0488515024655e4141808122fa498c91091db24ca055c0c68039059e09ac04a8897111e23e446c93052ab2052c935800b27d61a22335c28320f118c63e6886482470ec4021828323763d040914593850633d21d8c3b105075e0425182828a23238c052428380860244141851507690a0e2cc957921020a0c021859920fe175c810808120ca0144396826b0a22120423084e52c76164c4a6451184d61cb483d84770d2e5932141c599008657f481c8123ac46522a021c1230086144445341238246144487641238c62048c25f80430a2245f483c91f92eee0a0c18541238a22476c28890ed0a2245f483c926305b2336409146318a2233d2021c511008646ea2c4c48108c114462518ff5094618c439985892a0214442cf902120f606dc0c58159077224f444d88c9013a5d4c1788735210d1626399851120960e6c810907f0316175c66c88c71db609e483290872f3a0adc170947520b114462518043207101ee03d839c87cf015c51643b1809e4942141c88f260a1ac2021c6312af20ec4141858900860b6c1f342838c6216241d895790506010e02191db20f249948be926b244219e401c81630e5610a4135910d01290a0e1d886310b1255e416d82830d7a1444335907922fa44c4bbb86d08b130ec467a43e78902015c23084f1149213dc1f38a3d0c0a1ad49f38aaf1d9e0c3c2188fa520d10ec62518ff50c621cccabc83b100861624a80968b0946420433c908720fe0314825902120ca336413588f105d916263188733076255e42c44043af3a0b9c02182728b13128c2c44637a2fe0ee48fd45898cf2412c840902120f64194135858920fe06dc28a8bdb097e18da2c4c72d08ee06642e7952121a60bcc49a905911f209cc1768043210d0ec639995fd0c62015c35a95b1076204ec3028481149202342308aaf234258c427b84f1297e513c1f3858926050ec631895fd0e661af414184a307610e0623b8380876341ec1d8907e8d7b015c35a851517b6008400880230d7a04bc0ce941a8d7b56c47679737061e602a288c6890c0e1fac21b87b710dd0ec681085cf03321442141c6b52b62015c01e813502fa439414194810042009c05b83b08a23408482590092eea03141b980b1029622fc45e88a91292033c06385110b551ab63968cf687cf28f444c860916720b241f3466b85c253045788fee8c6f0b9c54a87a0862b0dcc0ba83148c63013c9288599809e5582299d3b3211114b60c281b513611386251908a893b0c4c218835a813f228c04f446b8c021ad45eb880b16b2096475a832488a347e48be912b22610ec609a803d0776079429682e9287d0e9ebb380ce872f1e742738e7486a3124c5cd43159a52033a152c4b509c1055601180fda2c208f203dc03d2e65013e0269079009e013403d80fd05b61b3498689950c5e18d43f28aed21d9013e026807b01fa0b9486d86b5009e1b34223899526c647e415f9600809f03f402783150d59) (ReplayFast.packedGroup 6 0x34e4a08f3680d3036c35a853d001603a41bc810b00d203ec069815b0db503ee00580e90d6a036c29e8379021601a450f8ab501f6116c22e81bb03ca334c09b935f1d1622d46478c291922326c64c8c7f0a1e0d0491e41bb87261ad4ad882950be503ee00580fb2666005c4f089b913d21a0469c415b83ce0794430864d07d903ee4d88c0718062fbc00b868117e20cf491440698216036c50f86b50a7a2ad400580e906f20da4ad88ea7009e01a405c80d320321d7c5f18c0718062fbc5f688130d021c0c2088bf90eb206ec8db40699b82080c36390190c4e26c46038c0317de2fb4340821d002e116c22e8bfb17fe03ec3148bfd19a62f8c0348fdb1f7e056c7f1421da032300c60386810dc60f0c9b1833d1a0e45dc0c590e681b703a41b4800b0d6a56c410e84b101b63d7c872421d8486002c074837906d21ad4ad8810b1d4e0bcc10e80b701720e743af865311322e444028491087614fc0f7421d821603a41b4800b04861ad4ad882f31ebe01040758765043a00b417489b0843b0da400582450d6a56c4179802303f207dc10e864b064a1b8ca8b92fb0aaa07ba174c041005a27844f689e90cfa34e2122c6b52b62002c12280b7073a0c8432d8700848b024402091071652192a121c6b5021603a41b480db003f140c00f829681b7002c07483690d6a56c408582030d8e1b9412280b701b60e7480c8bfd0486196c6018c050ee25d344b1424588720da47af8041025a008c10e864b0dc60f0ca47901917ee050e1e58bf8825b2d8401640e98d6a002c085812d01d214f40a186c101d21ad4005810b025a0e2c0a180572b620c641f3824505d2020c8ae8c0718062fec189c67f24c90ba600580410d6a03b467f8dc722ba1e04133823b97ea08ec5fb41438082287c0a140e98216002c35a95b101d20ba41898503025a0104753978f05e6304493f80ed0c4e067401380b9152a08fc2c9835b0f02124c3af43138d6a56c400580412cba08f4179968481d301041bb827f2e7e0c4c1ce874f06de04e4074431380ae010418943778082597411e802703ee52e407442e9825a002c1bb810b08720ba21bbc041028737b411e80272de603dc3b28e8b24c904b635a800b021604b429e814306ee1b0609a81e50cd710d4b4885f3882a545a1f6d6910e050dde1c88041052e37b411e80272de603a407b813708c2529437e8bfb193a0fb46324143825a0e441c9800b021601040a1805707ce09141bb86e3047e009cb7980e90dfa020cad143778016042c09683930722050c02b83e7048a010410b901906ee020c23085f3136200b22f9c6b515ee20543818411082e55021bbc3e70d6a002c02080ed19fe1e0436d42758a7a2054366424580ca002c02080bd040608f404296f32dd240644a08bef17ea300c1d0877306ee17cc480824511c22fcc13a84110eb114f6210841d0e05050e02082971bda08f401396f301d203dc0a182538a7a1182096c00b2bfa1ad4ad8804104a604b411f425384a6002cafe86b52b620104179927f01da006c01380b7047a02bc2c981e503de3a4c230865d8a9612422c9d5b1183a2ce400fd2f9003d127624e86fb215512760bd816323490e7e3c0937e86b7343c6978d35079e34b2129c00b2bfa1ad4ad8804104a630641748057015e0c4e05b8c450256584c08842e9801602f408582030d8e4064143cc0717ea300c5fc8773073e0ddc480895f25c2301432d829684a757f435a95b10016010411e812d804e07dc020812d2c260e72085c00b05ca042c14382530b320c4c335428780161e1c0854179850e424c0bc900a850f05ec0ba914284a7042c00585930e661ad4ad882db05ca1b2c7af82530d8208ac11a81c306be54c40f0852917361f0c543926a84a70b6c35a95b10016042c7af859305e61b2c02082530e66436c75380eb152a1d940ce86c1046a0a0c0e18a4b14621f843e188811f690676b8182872125042e2c9800b05ca12742c982e9033a061400582e50216436c1ad891f0cba1abc45b8437273e545a1adc1b506b51976172891f0e7610dc357435b85ca436c54a870a833b0ba4005859304a60b9408586b52b620b6c86d86e32a9255fc11c891f030a5d3c3578437116e545c0ce955c85d3002c2c9825305ca1ccc35a95b105b63a9c02086cb0e0a0ba431a82f301de0d6cba7865d1ebe070c3b282830efa1f843e181d5150e195e7aa909a86b7010407782db046e0d7c1ac801d03a61e12179c5c90dfd0ba62c9800b05ca1ad4ad882530e0a0b6c365810b0e661b8cabf823904be09f4ba793a11e061e043be81d305d20d6c23482f120f23f0c876803105e5164e0c186570b26002c3c3c2e5271a51e4371430d861a41e232bc593024e195a2c9c5930016010439986b52b620b6c17290db0d961b043c3915d152a3d7c11a81c3146228941e58a35087a21544778b9102591e1e399915d0cad0a0e874825d09a20a0a3c2c30f0efb044427b961e8ecb453cb1082828ec3242452547539ebe11a4ad394a48e7f5324230473b801e4e442498023046d1c2e6cd8d23163a344a382c04105b61b2c07480f70dff22649d0419d89fa067423085bf0bfe124237ec7812c3d1bee0b3903286270c4ca8b880d12391bae6ba8d77105635ea370cd3f1a360f2c6a546d18a5a072a366c6ff08ae1712365c01b004e02dcba7839d061e))) (q (ReplayFast.packedGroup 6 0x2c35a81ef03ca14f4aa792fb17221c0c0de815b0c163f4c3138a1a82b7042c0148105024617fc16a94be8247110409381870eb22fbc6018c0717f21a0432491b6820b048c0ad8029001600fc13f808300ae1184082813b2a9e1f9c9c6935f030a1ad43f0800b007e06ec13384dd036a2ff46048bfb17ee149431b4105820a049c0c3813f17f655ac6018c07180212b4189427f8246015c005803f02b61ad4ad8802902160ef4044848102f204bc13f8b3900b6597a13fc029030a002c091803f021600a402b80890902553c3f3935f04c306d43ac8941245107660da83c706b505e6093818702f21d647d4813e82f3137409ec24917f9048e08586b50246007e14b8a1f071a007a091c00b021600a40ad813d0d6a048c0eb84351b82553c9c6885504722e4438182e30649048e01481850016042c014815b027a3a9c35a954f0fce048c0f5853d02f20b6c368826082f31ad43f0815b0052042c09e95b11fa6145c2ba875d2f89048e0ec88530c0221746e08703036a0bc40cb8759024504f609381871806431c09e8c0717de1d6434084b082b71ad4ad880290216002caa787e702f200fc02b808504fe4e340dd8287048a06140ad849d14362154a8b449d8fce1ad40ad81ef1436214ca8b42878d6a553c3f0800b02f200fc014938d0376099c0858127030e550442a850f087105e6aa786b50052042c24e8287030a05e2143c85517220a5a0bcc10b093a287c28185112a9e1ad4ad880290016080c36381ef10a6182442e8b912e1a1374248828702ee15fca5281788aff32642bf8c94850f377c143449d80520614288954f0b4207bc294849c8b431444aa780290c122174268c4d1032e05da288d54f0052042c00586b5024e061c16d8be30a22164e50f801e8a23301c60189b10fce3a9c35a8bef0d02164c3ac8339067a4e3442a8fa917e62fc46f68b9108220b8c19281cb0a21164e7df91b7023244a229fce391c460f54730450f88221c0a259c899096513462488bfb116a1a1c4ab44b1a46a127c921449d805206d44a095b68843137412492291ac6359c3428d0087b7108471f8e1307b6389a1e3c3c714b62a5222ec849106239a2222d26b0d7a4a22210cd5d1a760f5469840db9d6a07b421086b10e0e116c22e85130ad2036c95343afa45e0ebc61b8cbb18f61a148d443af8ec611141d787a31306258424e8c831322321224ec337079e3142222cc25079e309a203cc79198e0f3c6444405936a27b44ea89ad13fa55a21f6c1e728fa07ba125cc37049630d21e4c4670a7e118a1e1c1b900550a5691787c705290e8e2b99666873f17542ef900086f31ccc32b436f9936208c64f4323893a08ea14ac2bb20c509d63cc8750843b588c6a14069ae12580a014c00b0d6a00a402b821d21ca12c403441a5967a0f245794069ab6e00a402b821d00d2042c14a866b026a1ad4005836f2b620e2c18c853d064606942358275074633741bbc6ad24421cac32b41a5ab6e087435a82950a7a00a409a810b0cd607b402b90e500160f9cad8838b1d4e182c4068703082e06949af8777048506960d280b906ee101c1a0437793c227a433e89ec834b0694a1e886686df015c5d88182852b00a402b800b00d21ad4020829501ba12c40424295801600a4020810b0d6a06ec10e829506db0104ad8824500ae43945d883e704fe183422b8053015e1d3cb7842958016010435a95b10052087412281bb00d22a5409a80570216074c87283e704fe18346e280ef1cba0a541a0c40505af0b5c1e88de085af31841ee8c6c852b2b042224245ab52522a015c02b1c563912015c02b07c20f5471b402b9c2a0f3c70f402980d21ad4085802b0a7a287c01480dd030619ac0f68c1f01d3065cadb40df990e32244158c8c814f06cc4108bb5092222d46098c9b17ca55a46474029821600ac35a853d143e0e440058069008206ec6f6823d004e0874335802901d203bc0ef813726be37243bb97c2805300a406f81ed0cba118429b8dc70dfa099c14a4029832e02f407781df026e172445a8c9318ca326464d8c95191e30a42908843005100ae005810b01f601a435a95b1014e00ac1bc80dd1ebe060c31386db01b303640eacb910a161c0a06cc5550c9a07b2015c00b021603ec35a95b100820874179824500560a5c0748de480571ad4005810b008203ec12281bb00d20874ad882f3014e075406c8dc1064a545c015846b05ad0a560f08242805700ac1ce424583ee007c11e402b80be00aa0cbc5a1032e1a2c3408cb880573704281941709223a2c45a802b18264654958819921f50756005821d021603ec35a95b105e60912053c00b021603ec03486b52b620a541bc80e701ba3d7c0c1862703aa029c1a0865308c20c84192849111fa545c402816d16c61c3a1a0d5ff1ed216ec5c843218b661182053c0a7277d0a56005810b01f61ad4ad8821d05e60a5207dc38d01f50ba65c883250e050b5e4088c6b0db50a5603482950016042c10e81d3008206ec54a86b5003e002c02081bb0d6a56c4753823d03ee12cc5948491064a1344a8b839f04850a56005810b0d6a091600f8de48487318c16b83cf07c2318211fc86f100a50f210ec18300d106ee0fc82e3047d03ee14b836c81d30a5c6f6876481b75294069cc7f0fa23272034c00b01d21ad403484b12be20e2406987330339) (q (ReplayFast.packedGroup 6 0x20cc659410381de33144138cc281df210c4188cc8814f32b4657868b185902267af873e80f30cf419a8c228087010c658401f803e002c31a80a7007e0414077805704ea042c35a810322c229ec21c843b027a077409781e300f20b6c0574079807e542c31a810500ae022403c81b5025901e602b827500f204443c6413d8016015c21c803f2a1609d431a9161009e021410d82db015e06140da852d09ba019428e8bf518122f8c5fe8e1717fe0e942764103803e002c31a80a7007e0414077810b020604f2082c057020a4d7c2a48588820b015c042808709024ed2081c18502f204bc005803f2a16015c0c182270436020c0828461020612ec05d4183801618d48b0803f0d6a060c5de823a83071ad417186d903b105e60058057007e542c13a86b5010a089c10d82db030a00fc0f281050a7a154c057413d81de002c053803f003e042c093818702f24eac0c1813d044e086c082851a827b13743ac813c8307015c01f84810112089c5fc81db17e105e60c3812700ae002c01f8065009e0214043822b044e120426e8105085e04245fc8bf517c62ff470b8bff19a213b2088c21f0db2093c088412d89ba1d845278a3b14861484938411180ae09d401f93f1005a0daca5f410589ba06d45128a351476292c19f824881df029c02b800b007e007c0778105055e08ac0424105814e03bc005801f02160f9c02b8275007e18d435a8a7b087204d412290e519fe089c596836d055a0c62077c0a700ae002c01f801f0c6a03bc1158221010a43941bf80ff025903be00580a700ae03bc35a801f020a060c872821b022250440a1d36306810446053805701de002c00f955f020b089c872818281ef2a9c1f08abc81df002c00f80a7007e18d407783e719fe04d407b955f2722124c6e3802101e103de35a82e30db20f1c0bc40ef8016029c01f801f0c6a1ad41f38cff26be04d407786d904b503be437831f10cd0376048805d097a145a06cc3ef1aa1029e07b80a70309035e27d8110814f042c07b80a70d6a29ec60d8105003e002c02084e90b26072cbf681af01b208dc00e802301dd004e06b8012814f050c08280f70d6a002c05e80410466037406b80e72abe5fb41e380a7046b27244e683cb1379029e0858105001613a435a95b101ee3a9c00f863503065f14bf6822b046a441c2af85c300be3d7c30682d50a7a116c5da935f014e2f4c65a4233820a002c35a97ed078e0d020eac9cd137a0cfc4f441cb820a557a0a1c18501ed03be00580410d6a56c431a8ea70abe170c2498693050603ba082c0f70d6a002c00f863502163a9c171821f046208cc36c82db030606141e3810503a629ec6e081bd297e072c0a18a7b2b6200b4883805f064a2ce433a41bd939227141ea89f08287006c34987cd03a90406643863d198503de35a95b10016007c31a810b1d4e040407b82db0a5a050c8b0859314f6004c129800f0a52157c2e1873b2fda124c11b910710aa2184874801d0e0612dc25c850b091a0c82009c0132c95050e07b800b003e18d48b0826681ef040435a95b1003e042c005804109d203dc0a18a7b1ebe036457383c7046a4dbc05b872081b31ad453d8439025256c4be28f5f0c6a414caaf8555037a03620a1c0f70202094cab3814304fe0f8c1eb8c6c84ff30fc1e68c4082872fdc0a18bf084a70404aaf40f78202042c005804109d21ad4ad8801f1d4e164c11b8027003a5bcc07b927f0506094c6e342678016040435a825bafda08ee1e386ae83b70f745fa41018d6a002c00f82e304621b641e38101036a08ea080c00b1d4e007c31a86b505b608cc118822705c6042c080810526a61ecc12d94bf0396076c33a805d08220c9212dc021137226c44f680f7277234e20edc1010016007c31a81050f66042c9a982310db23a9c35a82db05c60f1c12d94bf039619d439384110a16076c1918b41033a34e41cf83771d4638a41ea8e4084c308c4121425b888205e680c835a82031ad400582e31d4e007c31a95b105b60f1c36c823304620404082843505e603b467f8c110c1252fc7af82830eca18c2082c00b003e08c436c86b505c60f1c1214101a03208ea074c8231d4900a6358829504c1007e00f8057001600fc082802902161ad40748673271a4584371874505c6088c0808267010a065c0c381df03ba3acc0b6ca47080e210c41c8cc2820319cc02b803f04460214044819722c212040bb8eb30f0610840bc825b03c61d62074c6b50dba007c0828029021603a40b68185020105b6220866b18390406005803f03761ad40da83c7180e2fe40808845107e5d5c604816d181504062a6954081d3002c00f803f00ae041404484811b9203a206fc0df020221144198cc8820333044178cc4803f040435a810b003d098662096e71899075e6618cc11076321a0adc8471072322a091cc7319020f3c6584101820a00a4085812302b60404ae481d703c619ac85c4101805206140ad810b00520414091810103d64ea40cb81770eb22fe46038f19181104060ad810b0052041416d86b5020237241304101820209fa0adc029030a00a4082815b1b9213420adc15b0052041400582030a12553c9c68529032e05dc5f18bf5181226c4aba8493130a4e9447f877517f909fead8853d073a12cc2a3865282b700a40c2815a837b2e4450d870282b7042c01481050246) (ReplayFast.packedGroup 6 0xa43f584bf26c61f943f680210ad6015c13a8ea70ebe13e4a67858d09a616fc03488b301a501a635a80170022015c13a801f00521f943f6800b1d4e1d7c27c856b0a2a0084a67858d030e16fc329803f260e58440424029803e005c28a8091005201a45c682ef03821cd2034c01f002e14540058995005227c40089501088237244e689ed107617b43248d548053007c0058995002e145404884bf14c200a423581d1171900a65ed800b132a10ec050401785b600a400b86b500d229ec21c40698052004402b8275001600fc00f8ea700d21a24bce8635044e4d642de948880d300a400b821c8053005c00f8089012600a43f5936300d24e144e689c9136a19245b78121177101a6008801f0052002c044809326c6005c35a80690dba035c2c8858d0af2034a06bd36b01a74e345604069803e1fac0058011007e542c6e4809326c6008c02b86d9017e08ac0bc823510f900a604480930016007c35a80290d125e741e382608053022424c86b500d200a436d40bb939a27c41f089c480d3005c0344029801618d40448093002e004400f86b501761ec40148231078e29c49178a0323523ed439681a48053002c31a87b10046005c0088057017e08ac0f48093223e00a205fc03f21ca51ea05dc09300ae00fc302813b03aa555c8a78a730456089c14a80f7153d0226008805704ea002c00f8ea70d6a468474b80638ade15b487486da802f004402b8275001600fc00f8ea70d6a0b9404082892c3a0d8c986899500c60d5c0d586350fca46843af802100460c3ca3d812b01ad004616d80bb003e004428a8089003209d4010800b1d4e1ad400b8ae707460ec431a868908822f6c21d40bb803e004416d801727a6007c00884bf0a2a022416d80170142273400c85ed0176187c16e849113a102ee00f80110a2a002c16d8017003209d401084bf1d4e1ad41d883a310220efc29d80dc814314545ed8a95139227341e789f0802f007c0088515003209d4010800b1d4e1fb400b4089803e004428a801904ea00840058ea7261a265416d8635002f1f941d84011803e002c008801700c60604005801f002e3a9c35a80890d125e743f595b114f602fc31a823126b22a540de40898016007c00880170882018e35a82e514f65e7421e401785b6007c0058ea70d6a005c344979d0fd616dc05f86350462087a00bc0170022007c0058ea70d6a076c03191a101264e149b189b5139a27243248b6f22b606648664063803e1ad403186da80d352fc9c289f1139a26d4324915b141a058c1f083cf136227144e4817f11fa3ee4073911f017a1012031c00b03b63a9c31a9359297e27c44e683e107ca271411889bc802f007c0058ea70d6a436c172930d132a0b6cad883c723420d7c4de822b05ad004600f800b03ae1a249868011002e0e2c21d40178022002c0eb933305c6007c35a81db261a1a2475380170fca46840b9809114f60ba2008c00b03ae007c0ed930d0d1202241c58a1f0022005c3f680a0802f075caa74011803e002c0eb930d0112287c1c5839326660b8c35a81db0d123a9c37285090c0a00443a487450fda13541e296512c62165405d849901f619cc00b80db03a203f4069845908b6018c20f8123080e056c1d7406380d21ce403140fd82da111207dc00b03ae4ccc00f930d01120e2c50f80110fda0b8c3a283c50485022600581d72666007c98686890d6a02241b4838d2bfa3b7407d874b052e1b6c7b0815d01fa162c4a040898016075c999801f0d6a4c343448089044603f488a813c81fb002c1718a95158252fa044c0890016075c99982e3003e2a540ed930d0d1202843f684910206034a06ec4911b922ae422289d08143002c00f8ea726b21ec4a5f89ed1372273479389e88113002c0eb9333003e4c3434486b50c0a02841118503044a085cbc880dd036204f404481ed2aba4454b2d40a1803e18140eb800b26660b8c54a81db00221fb426a96510b2a3d7c24c8243002e028407f810703d9004600581db1d4e4d64a5f8011004628ac07e41d7803e002c753863503b2076c0eb82e50db20b6c9ac84e3297d075e00f979d03b2075c10ec66b0875075e0ec800b003e1ad4218899503ae0b6c7af87e52aba12448748b9108c213ec1ce41d9801618d400f8ea70d6a076417282e304621b6416d821d043f0f1c9ac81bd837a52fa0ecc00b0c6a007c753979d03b20e4c1ca838b26b21ecca5f82730032087c24884610a021d5425a83c50466287c4dc89ed13a21a3c45a4233801616644ca822b046608d62c886ae8467124428b8cdf02162c1c55583cb1649087e00f839500163a9c31a838b26b252fc011801103ae28ac50f947a83b307640edc6b52b61076600f82db001618d47539359297e09cc54a823483af002c31a8ea70d6a265416d87e523424d648748ae9004251a20eac05709024e6a0e5c1cb21de46fc0c5918283970484867818d219104be097805b0f1a4c1a074cea101d23a8a0c3c53d102a17120c1c1d7030620fc4228cc68307322441b8c8a82f307549174089913228f4044413d943e140c14b92f9049a1c1a088c1110b9a177c919407980f23292096cc0b181220dc6034111a4821754918407980f230cc1998c5c820711a444c81108087040c021411188d21d4c04482ab1169042ea52913121da41e47e19263199e45f2082cc81195a))))) (q (q (q (ReplayFast.packedGroup 6 0x60417a82f916fe1a7a014c01f044600a2069c00b002e18cc04186db2fba1adc35c84971faa0b8c7ef80d30c2a14bc07d8ae901b202cc6618cc51046209c66087371959036691680d90e2e488206cccc3198a0604411949b1981034e08080b302021cc491040bba4d21c642558c5c81671cbc38c926881073d5467d4063a442010e026921e803f23b400f87a501fd00861948b2106ce303a00fcc87066e317200bc01f014e002c041968101ea010c010861500b603ec60a801700c602cc36d81a5025a244406240b3807e089c36a95e30032102a031c083003e03d430a805b01f630549a9800b0086198c09080a700425a0437186df0d722ba409e80d30b721bb202dc49700c5010e04180f500165a0400f80a70176036402180171aa5010e9a98057007e542c21d8393008602140ee81e300b61674650936108cd010e11382170db602cc5e69692802f4d4cafc93550086092c3028491002e22d4347868d1642383206cd353001657e405386e32c4e1b7c317942b0d7259f407d813d08ce015c9aa80d900f248ba07dc59503c2166a07ac00b0106007c05382e508621b8c31a87b301ea051c8c680fb01c603dc05f40fb85ca00fc1448eb900fa51ea07ac01f05ca1b7c35c80832c4e1b8c31784310386002c07a812f092203ec30285951eb62ba2097c43100ae4f0c13a812e81f7002c17280830dc618d43d980a70dbe59f4b4080d881eb28f47af817b02cd03660d280d8814f1aec17186de8107354c0c1801f0f26029c04186db0d721adc6e4860515d25862041c7930c5e18d411386d5269a4d6407a840a805359f4121401f810600a407d8187003e002cb40804d004206940ce851e830f002c47e843b081e007c026922124ca060438a872b257d060663b8cc307aa31a207dc00b00525a0404182e50dc618d43d980fa828f121c245813b05124f0c1ac8257065d0446144818081f7008400582e50dc6463407d828904960ac405f40fb81c6122c00b4029810603ec0c382e505c606fc01440dd8e5e1ab438b924e81b700fc6f695e28053007c47e800b065201341219265083600a40108dc901ba036c2ab8dc31642316a014c0e3091600a207dc083014e061a074c2852fb502fe35f9258814f06fc3714083814e044402b803f01060b94a8581b90c1610ec1c9840f017e088c63340bf807e021402d8c668107044401f80570016029c05d86e304ea18d4a8597b50c1602fc14495f50412020c07d846715ee587c88140bf8dc600fc0059681017e021411081dd025e103c07483228223002c05380bb02220adc17182e526aa06ac0a3819683575a0421181ab245e4aec9699101243a3fa438d80470d3906ae0d28d390a3d051e053800b2d0202ec08882e526aa4d4ca1583790496069428f82b11a71044600580a701761b8c0888a3d028e08247ad84912d0203bc0f081e30a9603b40da851e828f0e5421d874d0732002c1ac832f2ae6414a074cb41033a446469c85d50e5203a2088c6e30c5e029c005811126aa070c218817a8223002c05380bb2d0204449a995f900f248bc0d2814701b10446371862f0016029c2188f5f022212440b3c4632b160d62088c0a708623d7c371862f001602ecb4083592b160f2407783788177372447e87b30e8e18d437182e502224d4c9aa865f1bda06aa053c1b105c602ec01f80a70446542c30583c3152a10640f581ed026a0612053c00b022200fc03282e505c60ca40d981d50372182c5238c59190230b4053852a822304446e487b309021d1c9739196822300fc0ea8dc8817706c417280bb044604440c1928924d61ab40de8cc28223002c1728a1f103a0b8c6e4829704a201841e48166817706c4172800b05c60ca405d81110306065c91792bb25a6440438d82f918b9044617282e3001623f46f6811102ce205c3a287b282cf23f406e88fd0486111401484910aba0efc0f640dd81ba0412088c60b0a82155c23040dd82ce037408840bb83620b9400582e306521b543178231037e060c05d8243245e23b40eb83910cbe07020ebc2ed081507061589288837f18d43d941bd990e0f8463441b18dc618d41bc87b3030506ae233854508c506960f08042830f060c010c021009a49aa0c0c12f276d05ee10d92e72e9e08b428e8c1681df05ec0778cc1105a33120bdccb3195e20ac656417999321dbc64d41738cce06fa0b6c4cb07bd059e41e845c80bf017ca0b415b88de11d209ec79904b904ae0289408809f11cc02741238f065f9a090c62f0805041e23f8a3880e310dc529404f806601c2005c04f00165e12081c1df011902d605a8fc081ff0ce462940fd909220c464640fb8882020c1f640f79932326c3388c9681cf04ec2b340dd885202847308af1104e398a00fc021003e487c21480dd0fb6322c658844103c2302c0bd816720450376270929281b723f430593a90aae531206bc03f0d89034e625820118990286214853e81131e543e6875f097212dc2b2406989460572014cc9d18ca0f8463f40219ab24a6a00fc39f0a65005e1b78c9c80231474283400b8016004400b82db0ca22d643e186b5156a56c43198ea7003e4fcc1c7880b2c821aaca4d87771bda25743af401f8d6a194455a8b592b6218cc9de8ea72aba19143a188552d5a08fcb2084fb182d005e00886b513b2002a008c2db003e005c28a80110016) (q (ReplayFast.packedGroup 6 0x269205dc017162902e641095fd001e5e0200bc0bb20f202ec005808310420b6c00780d7104241fc8428ed90baa1c5c3fe80bf01b20a3c05c80dd026a05f41dd90e527ba0d7c0f28257083a005a06ed00901b70dcc1bd8e3481b341fc84287fd0e2e3fd44108f8d008e0d3c82c82e10bde331205fd07f210a1ff44109081017e3a94302907b0f3a372475b40d78176208416d800f2095034ea4e83848177002c04184a310420b6c00791db24c643b49348f4505b21ff405d80d3132e497c2e880b901ae11a424192512b32248c99793db031e47e206bc28f23b65bbc1bd913106e605d471681031a6d034e41082db001e128c876800b23b60b6493192690ffa3f0c22991f905c217bc62740bba4c6002c93487fd23b6208405f80f51c0202ec17091f8817f5f7440b8a0f2f6d02ee17f9471234e1bca05cd681158a4f72059c717284500866ed801fab825cba00bc2e1065d003e00b800b001e007c01f802120a60b8c9b784172fb6048c5de40219aa6007c01f800f0016005c50780b9016604d401087e502fa5d6405d90e929e615e42c683ec8177185406f4021803e02cc00b80b9001e002c01f8a0f017602fc01080ef0c16542c9e380d700c6088c0808c49009a1bb2010c0b901a6182c0b2802081a7002c50780ee8043008406997f305aa102a069c1351e0655fc2a58bb08167005c00f80b9007e002c06987ed01b2036c14686ab2a7a529c05986d701ba513c0fd96a281bb0a3401f815481b7005c069801f0172003c0058a0f01764e340d7800b01de1644031821881b3005c007800b0c661b649b18063271a312463483d118ed034e00b801f0172002c50780d3003e005c05f80d9051a02e401f800f001604eca858063017606bc9c6821903c22a0c21d837d07265eea06cc0b9007e002c06c86ab294e4e34b5c823c81b302e401f800b141e035c0dc860b01b24e346f6823d010a18fc0ee8dcd02ee1baa06bc03f02ca542c1a880da817f005c00f80b90016283c05f80d38c1603ba05fc01702ca008205dc017003e02e40058a0f01bd02e6587828d2fea284a059ccfd0dba1adc33240799cb25e8c8618847106a3ada031c0dd01e900a62b482a501cd00862499390803f5fb46a98083003e01040be80170fda003c0058a0f0042018c0d780290c2a521405989e90432156409483ec80c74db450980de8043020c00f8041002e1fb43f2800f004201e40148615290a1d7c12a806280f3005c041801f0016283c9b680df293601e2010c04102fa1fb43f2800b141e008429480290c2a4d5407f90e9032e34e2010d36d0f62037a00fc00f00160ca400f922f24d64a3c38d8c5d05ea128c831401f803e18cc00b8083001e002c507802101724e340d7861501763bbc077859101fe02fc10c872f0e32057484c40bf8782086438b810d20e902ee0d786d70016059405d80630166102c2c5821881770a04a2740b9802e002c50780df0ce601e60058017141e037c041936319ba03f408286051425008600f8633002e020c3f6800f0016283c03c938d0c2a53cc01080ef0b22031407f4021847210ec2098a130d4e081c30280b9004202ec02686ed19c901e606f86730285007e00b8083001e002c1948a0f00f21b6405f922f24d6347400f8529035e4d5463b81972351007e00f97e5143e247c66e40bf8016283c097852926aa03bc0cb8605116a12440bc4079817e48bc14a8079189230ec9aa833b188102fe3f680bf0f66037c9c69355047102fe3f2800b26c602fc29493530c2a4d54a15810b00f22a0491440bf81be23f41a040bb865202ea05cc4f108bd00a60be97590172134c09480f0801f0b9400b800f0c660a2cbc6953d010653cca9d938d02fa01040949758801f0b9400b800b01061f943f68029001e1ecc36e86b7017e10c406b8445251204847ad92e701ee12442458f5f01a502fe17286dd0d6e1fb43d987e5001643ac94480bf1eb64b9ca798dfd0922122c57484f101a6006caa9400f802e020c369800f01264da4205400f802e003c04180290fca0b9400580fb0a52044422292891eb6042c65a95f501ed042e874862f0922122c3028ae9289a13c40ee856281f7005c9b182e52a7208241a04029afda005c04187ed05ca002c50781470a52042c36e80d709361adc014812d25ce03bc07d860524ca12442bf412d8a520484932402985ca1b7435b849b01ae14a43f6800b005205cc97380ef025a18140b341738dba1adc24d87ed001608e4a2e9395271a005431f96a1025a059e2488c988217005c0a385290862020c172800b141e003c088817b02ce21e407786050b1a16440f1849101da042c2d8416782e649940b38cb482e70b94005846901de0d64302817311690446218828902225cf41ac417b8a52002c014817b1932059e0b3849082f752940b3c60501dd051e00b800b141e04be58780de81f711a40718dfd147a117c07d88b4825b11a407194a508be28f407dc4f1099102fe875823928ba03ec9c6939500825a8424892b3017d035e144812f01ad048611c8dcd0f065d52088c4310221040607781e1033a03fe6048c071056303207dc3572b16373207ad2650e2249a206cc1b90c165e8a069c2752c16119a014c7290e2e4a1a00bc0171fbe034c917863301061b6c35c84971faa0b8c0058329005214bc07d928f01b21c6c93540d998ba) (ReplayFast.packedGroup 6 0x1fac0878e7b018a121c6ba8dc10242074c0598b8710d5040e83d84770b9e3fd486982f9125a4c24a49902081c341e4008c4a30021014e02884832c465a92014c71b0e5a4a1a008d221259e000c01480110106014c16d926b1e8a290430387eb02a645f4070913101620b4c01b8f4505b6476c05983730c8e165426080cf1156225418540e1861204aa029c051012200f409a960d21ee05f4bac849509061a9427f95351eca28fc0f2805301c2537a008d263259e000c01480fb00a2002c041926524be49ac38a86070fd6043c898917d020600446e081210312476c05993fb0c42230c46c83748023497c932848724a2190c273801129c239ca081d26508d211c4928956f0242040a087c6070fd63c840288091007a04d4b0690f702fa4dac24a8487291254d40f384350a1a57d460b4029a59e49ac9108029010643b407d926305f2181c3f58f2105b645f4520815305a63bca014c00b010649a487692630fd656dc01480a722fa05448fc40298e2a0be48ed917d059e09ac0cc95208007354c001848100ae4b3c005810f01be04cc5d8802882671ebc09d860915f61fac4328129103e1d5ca6f808c821f000c967814120ca120400581330fd60814087908520fe40247fa80c52bb64082099c3b5026505069678003094604ce91090790016498c24082d301061fac102810f226245f46ce90ec821f1204ab78a9b02075e4c97780b28007000c043c4a30245004605582f12d7e3a746d585a50b461bd49e2948680074b3c935813b0016182404187eb1e42594400187af090a00447b792110252219405984b50982207c310862b0a0e1d5c7b88141021e5cc42008153010e0adc12f802f22fa44c408191da8007182404187eb2ca23c84005922105b649a4931925124ca0314a2086430e2a000c8c68d8700a20554234813323f25fb418d942123b6207c135975f028637420aad1311536476c1d583731c6500a6304813b0f5e121490880290e8a1e040a3c1292eb5050e21a81d30156093419397ed0525000e910907924a245f487682d3000504c608c81308283180c1d64131823e44ca097c5d32c9d022e146808a80230a3401f813b0f5e454c2429373003a0042096d3092a0500462b480110acd04a6437841510c9004625a80108247013483b41219b82066c01f8b192d290446437829110d9043613885232f5d042e7e78fdb02b64a52044c05d1d125e4c8a7853726c2185c04482b482070dcc05883a7041904063548d5f0d6503fe08d91411fad03d6241930e81bf11fc09884f71edd0226249853710ca1f2c044840a81b30e4c0a040b398e21b8a033c03500cd0286050926301b2028605981010142002c910842d24d21c6441087fd2d05035e272864108c902ce08080a11042005c041800b24d21ff421580df0c1e03fc07a80d7012202cc66240d7a1da064406b40ff9e8a002c93482db0206024403680ff24a1037e050810110421764041800b24d21ff421580df01ea040c04880b31965040e83c816f21da09b408188c91f862244ac291db05b20c2a081c1912a1e52f413c41018142005c8dd40ff80ba11fc23084f70a8213c426681710a8502cebee88170f9a102a050c01701420cc439794d7085a02ca06ec9730b51036e488840a8167208422740a18166128c00b8821001642143fe80db2366028422086491cc634cc6d1818d22dd036e005801709464214059882101b60284036860f0ffa175483b80bf02c212bc32084690dde3a244b884e524ad036e00580170946421405987fd0baa20847fa9039032210ac06f80d781ae5a046998da281af36bc4598e628167128c0058717210902862ea8cac802f005c93180d9002f02cc83c800b104203f43fe80170e3202cc041842901ae45f48fc81632fda02848ed8d8f02fa036c89840a1a85a5a0440b8a0f0141035e19882f501ae2b14731935306620a6c17a843f1c1d02863a293870141005e0599221016641e4059800b0216005c334808101fe03f43fe882123f23f0c186810105ca476c06e92510afa040c92f410b816633d2082c19f25c903fe05980fd0ffa005c410800b244203d433480812c3647e48ed8cf520f20c3406e80ff020702047e191db006a5a2c898806722f903fe9288fc30afa497a06ed56f1b8245f415f82f1158a06241df816308a205f46a440bf8e2e17543fe85ac816702fc07e87171042002c059942d2fba5a0450785ef0db6541405040b3816603f205fc0ff162a002c00b80fd0baa1c5c08184a30cd2080c4108083017e0374a1697dd2d02283c562835d0db655bc352907708de2df206ed05904061ff406e968b204241ec1dc857d1c9e41dc1df8dc08207040c07fc4a301fa1c5c3fe80171042002c1fa8f8b01fe3312081c4a32096128c832801700ca03f438b85d50ffa208400582e52c36020c2f78ea50c0a1244a528e8e820317bc70040ff903a2b143b440fd801649a405cc00b12d9019e1b982c106020ee40af93cd1186019c45f40178172005c93140d79c1e5a04704401781fa005c38c87fd0172208416d90ed001e0be48ed80d70de5005e05c8017244103f605c80fb801649a207bc32918b903be17c804725b5039e17f862d07b102e605c80d9894641fa05dc835104e0fe205cc00b12da02e405d84a301b23fd206fcea52d02395a06cc2f90e2e4e6406bc97711f6))) (q (ReplayFast.packedGroup 6 0x1fac52f8a4118ba0b8c15483ab0301052e0059085008e4ca424f907d113a221c35d95af2022412c2ea82e3029505ce25f808282e343fc39995fd0f361aec049962304e6191c361944e820b10a4ad640df81be04120b3cff529ee41ea088c71b12d90186214810e803b1aec00e8061056652849984105ac4619543d78b3928620444082416585c6414c9b781bb062e105cb8641618582244a0a4c3b9031624f444d94b50012001c0a4415f9fbe1fac00741438fd6050a0a0c6bb0ad605f4af994ab14c2134c3f2876680ef131c03b85dc827b173c6da41258ad6049429d975d09ae050203bc56b0122102c35b844d097e002cab784f9083e521440c94a3064e3f4412c877b027a1aac03b415589b64dba0a8c7eb27da180c36f96271e42165430c83868283332ca72408981122c52099c0910ad6582426284c68113022499040cf816200ec1b9815f15aa22fc45480cf0a4e031a04dc5d72b350226251808900160a8a044c49f05b6026c251907d1db242140aa903900da3fb483b90830112420423d8713026641fc2eb84af125e02fc46990870fd6050c82c81410cc22d5c310869920950506840847b20724214389907f0bae12bc498888720f6124408f924b19ae28840a28041209504ce76c80910ad601dc226840b0d6e1be45e692e5026617dc2798ae91fa2184a099d08108f640e483d8b490922189408f8fa6811342140aa8fed210601b483b8ed9012204cc0509087028211fc341866109aa02220a0c155207241ec8428fed210604cc05090870fd63f7c825803520fe40842eb818d02b20502099d0391fda420c03690771db202442b594f7081641ec23c811f02661c5c84387eb1fa25474236817e826701b483b94f7169240e47f6908302a24164257892f126e4cbc4678133210e10ac1cd81ce82671fac2fc8fdf09d63a8c8258153026505568428ed902aa420438984a12106058483f81652042589483b876d009248548048923006602c400681f12ee2416417e86c9210e2d5c8254165a10a0554840871302c241fc83d962520ee4a7c2be87fb210e181c21b957682c33f4c26390770ff64a7a0aac2a32c36055483d95372a8e057600b908682ab11e43349059209640848b588e7120e055483f801702b7173c015d0870fd600aa0aacfd30bba59fc83b409b893e0b6c251809a824b17dca5b410985ca1fac21b93ed10de18d49af40db8c0e290421b96ec813741f47fa8ed9210a011c04d903901b6420423d87130e4641fc2b58109094209942579083210e2d247e8861f13d20492084c92d261253b481040dba072013483b80470942420c0a89059284a22749848887125a036c83d810929b20d3c825410988fe3b6452f908714ea028206dc47929d2510c01a908720961fac7ef409b809a41dc7fa8047210a3b6415180db20f61814084908108f61c4c0aa90090066056c825812116ae026c8439309125a0ea4bdc907e82b74214389847b009a41dc023826f267a25fc441888703124c24498853b01365094257907f05e241642ea82e12fb2421ca16857a82ab181426b820502fa5944bc8893b026e550c0c988fd2d16158c8d0944d08ae59c2084ced92a8e041c08440db88f2036c840815502a605f48109009016200cc08e89a321c61e420aac04702aa5da4825812105ca026cbb29309210e24b41c041559106221c9848931284a0e0482c908705c25d9206dc47901b6402408e81510066438c82c4151897e0b8435d80a1029751dc84340db9db205f452090870142179438b856b0bf657cc5cf80da81a70464069402b886e181c435886f285a0c0c01541438d760ff20a0c11f0392232446588bd110e052c00394e882670b042f193f5079e4f5a095c2e12fb1048617882ff089504260509086815f057c1c14085807e02bc042410382be03ee0cc80b12e5e52640a5404386e605d4063401f803e524a001c0fb00864b3c0058003002e5234a8080830bf612fc91087310652128c83a8ff320d6415c2f296bc81f7010c967800b0006005ca46950101f61cbc04185fb097e0ca45908e0b0bca030207dc04300ae4b3c001801704ea5234005882101f61c6404185fb0ad612fc19484ab08522b2c704844d08161adc30984f9020600fc9f8844321d205f40ee94f302124b5c042410385ce153c6eb40fb81f64b3a021c1030086040c910410f85a600dc0ba934a8207021c00192cf002e52348768003259e10a407d871924a20be499588a111f20d1c169907881ef1e743118eac80a72c8407b40038206339c0018b150205000e00186010206043cafe800b291a04cca8080530256050484280291fea048417c907d0ad612fc778905906522a5481083b91c0d0506399856b05ed014e02b82750c02014a099c103009a41dc095c4a3020504862bb84dd201241ec26185db1d29043e08190ff0942040e081922080a7120c68b8053232d040e83c90670006020c935948d0ad652240be84bf05a6002c898917d23f20afc590803701c325ac447979a80a713f427c864f0caa2ce416483e8802315dc041400380224194081801100064b3c00580e12bfa020c8438ed9210a41fc83d8a410c0e1fac38d85cf02a605f480490210162043c029907709ce1dac74c410fabae3fd2081c01120ca004400192cf001603840149087210a41fc83d90810b9e11dc08180830c0e) (q (ReplayFast.packedGroup 6 0x1c4c04d40878946021a045c4bf00a500ae251912f00020b940098289002a06cc01f8123005656148f88fdf2f1a120c045907d2ac641042f0958f1b523bbc1ab918f20321b82015c013225e005409180571db200040908289036657f401580872a021204af8907f2976175c0c88113013a228444f8975119a07249cc812716ae421a043d12f210200ac00a8001024206cc047892d261202740c59020802b128c0098023002a535c24f912f0002004c144800b00fe00fc3de95e3225e0004009828905ca3eb467c96fd08d20114afe81211db241f483b93c10c0a504c834892b0312027a00ac49f00260054011c0032071005604380010026048c02b903920f641f484395eb002a1794011907e810f004c0918057002600049e1912f05ca0a2404b800b06b20d7c21983fe8047402481080c501f50056897800105ca004c14480572bd603d4840907b007e17ec2b584bf28f6042482c80231b92421c810840b0bca1e741dc967d1c850006251802f0106128c000871b20ca412c00087170e2600548408087210d00062518001005f44bc00590848003128c0178001002a06cc04b904b20ca0be405c8427059a072cadf40b980260134a808427059a56fc0c5917a8137004c0919501090202e2017c7330946000400a80132096048c0178483013602e2061c60f1b4100a60d985e7005102e6832807720fd026e0098057090644bc0008097001612fc59084630c820226212814a805f00bc044922924fa0be42d39502811300bc0d99065011e091c83f402f805e025c897800b097e0ca459081b3011211043248e08811317e462c402f836644bc2f38029244649c425f802f23f5000600080b9225d0006251912f002a004c82580010246120c02b8733010e421c05084bf08c6416432082ff0582052a043c013225e048c24180571db257f4077814320fe058482c4001800202241da40018026021c84385eb2102048c02b9501090241fc0c887fd0186099404d8949129a25444698975128a228c37794b30cf619b433b80090002084410783eb1095030e49a892d12ea21c406b4089a25e021c84390810366002c04780890c1e034483f4089925e4cbc89784bf07b24162043d081076a004c89781230366050c82c8089011e5404043907f056e244a047cb490f5241ea044d12f0286416417f8935125a25d498486f3295a1fec0c48191172a41fa043d12f2bfa054200ac4a30029005e21b95312dda09da00ac0172072004c0018015132e00aa00ac083002a44bc05080130006002c83f815b20f500ae897800b210a1c4c8404015810644bc00980030016412c76c90850e7a1c4c38b9775201242048438373002a3f4482c84c120420f64456806e802f023c81c8083002600ac89780870006120c00b96ef132e412c83f907b2012421c81085cf0c0e033c73d402ba25e002c8428087002600ac1f380c3011100ae83f907b0b9e030c82c8013225e000c83f904b0016039c01540c3a25e004c001814302b9021e041912f0016004c00195fd20963b6483b908520fe021c4cb818f20f6030c82c95992e960f62043c013225e000c0059085210208a4a0986431252249c117887712964164043908720421754b97408f824604f481c801300ae120c23186550c8209d4afe8003051e023c21881a306ba0d7c1788307083e0adcb68811702221a44120414ba25e002c82590590d22421209ec1232072020c009912f0006015c13a84bf0e7a0226897800b210a412c840905920125dd481082c105fe1a440f9837301125b4c3378570822344bc005870c803700f409a817d21ca006ca404015a25e004c001828f2bfa0b84a238361060e0c1400a941c81df118c827846081bf09ac34b40d78dde035c2d740c1809a496205fc1f716064eac3c640a58fd6181c2ca408987b2235418e408785c2445ca98862104be0b2a03bc5d70026540c0c882f91142227c4ba894b0de25bec2d5402f84d600ba009c4a1002501ce1dc88c48027004c04340338df2102a017c1f3057258d2009c013264100a693785d72379004e87f8089066200a4009800b12da1c6c0294029802657f487f800b12da00bc01980290112128c840827109460bd481082bb2da65f22017c00b12da00cc0058089066200bc01480732d6a57a423f8625094641ec81c811f17d501ce17a800b00ee598c23f864100e63a2427284a320fe421c2ea95c280ef01dc23c80c080ef128c83d907f0b9e12bc05f9087093e41f43038cac80e7182406f402f8016017404b8089066253dc01780a52d6657a42338625094616d40b3903916922fa2017d62301120cc4017403380160444044402f80ee020a014c4a320b10076074947a802743fc077813d01120cc404b80470016024c01484a3210a420499482f908f609c448588a1113a288c80887d5056e23e4443904b0b8e00bc019801d069201cc0fc936f01d200b48048423038a044c00981ef207104f607784a31fea1ccc0b9907f01124204138847b001600a419897ed027a19e40db9038827b05cc83f8089210209c423d800b00520cc4bf682990cf2412c13190870fd6181c0a58491027a41ea0a5c05d2ca240241b988f5068903be044817121fe57f400581730946421483f871b05f2127c83e814b08d211e483d817701de1ff4afd908682ef3b6435d85c70baa175c843903928ee) (ReplayFast.packedGroup 6 0x36008800c801f0b4cbd7400d801e06cc04b801300324b3c006802b02e6028c16d93a7006201540108d0d01b656dc0af978302fa290407d801f1aa5057e006814182e6011666780fa804306cc04b93a7001a05cc967801900aa0b6c28482e502be0644022978302fa5d946a985d1004203ea02ac2f105fe01369b78028801f06cc04b8019259e003416d800305ca0a24a98800e801b0034009804d274e4f9444d8891274e00c4bcd80fa809b0b6c0d9809700260064006805501463434967808305ca18ccaa485fb009a5362006c1b3012e003209ac4a51d8901a616c806880af208402b401bab2e006a07bd597031d03460b1966e818f181c351408585c645a203fc59f014101d60fe949680d300dc18a40578dca034202ac4a70a1212440c893a700560154bc1817d01f612a476284bf14c206e49b181631a750156022802385e20bfc014936f211900360098019001a1b94001807f2119003600984a70026006416d8509000656dc051802b051200bc006805705be00a42548ec505ca008ca988dc91aa629840dc879d26c60b1c6f1400d800600ac0179783006e17ec14480a302ee05e4adb803f0b3e142437284872f0a578c9e8808d009611c4321808500aa03ec0ba83fb0346044c16f89231252198c058802900ea00344ba8e791b72369c17f8069018e07d437b883103260e840ca895881b709c423e87d480d311c43674045823a359200dc6bb05c24cc4a4b94188033020c0098953003601a4009817d0032024c02391ad12b60b4416782691d8a0b6c05182eb14821c646a94019803601a400982db003246b4229908d02fa036c07b801d8142354a00cc17d0032036c05193a71aa61cf40504019a35a05f49d3803d051e04d4af090e52eb2136400c804501460eec00e81e50b0206242058f890391006e03485090026006c032819109220b6c0da814112a506d60dd945e828314240328191235a114c84680f719c200c4137897f036a03ea07bc0a300520b840a0401b8026254c034801b0127000c9d3401b802646b49d3817d0a121b9409a9761012603dc00d817d026a5d84098c0a11955006e0be81352ec217ec684873d0036298427783531eb60b6462340f799c218e46a98ec50e2203da049c8fd27aa03b2034c06903a646b4bc193a7023a04c46864089812650cc04441d3802601a40e8c00312a5072e170836083930b149038028820700e46ec40438072010a034d1ad0026423403480fb2f0607240a184bf1aa6040c0b941c981f60b6401481b9247e4f6a0e2c4a90319070ebbb808905fe59820e0c427059a0d0a0dfc4270685052e2088438826300d4023826928cd02de07d80b7005103fe09880ff029506465e988b482b30644a8194bd2bb905260c580fa81d30be499594ef0e11033608d80cc816f05640a4408588e2504a03dd717060e0c1403d407780ae00fc598905326de0b8c05b841701d201dc042410ba8262994a7e404f809e3882081c5d10205013e495888d009d0006000810a81ff000407f41bd800214c20ddc0010a6906e600082be836f00049ba41b580023aba0d8c0011f6906be00092bc8357000495c41a5800242620cfc0012075067600090248337000484d41978002451a0c9c0010be1063600092b6830f00048f3418380024a5a0c0c001255d05ee0008fd882f3000479f417780023d0a0b9c00124c505c600090ec82cf000492f4161800244820aec0012289056e000914a829700047cf413d8002402a093c0012299048e000911082430004934411780024ab2088c001257d042600091c881f700048be40ef80024662073c0012321037e000919a81bb000491a40d780024ac2067c001238d031600092048187000490640c18002483a05fc001253102e6000913e813f00047ee409d8002475204dc00123d1024e0008fb2811f00048d540898002473a043c001223901f6000904c809b50542368cde803f174400f402f805e0a2403e402f80ae57aa015c00124c100a600091f880470a2417293c303ba074405f930706aa107cb68401d82fa00aa00ac03f26de07e4171801c802741e4000c4a3005e128c0418013013a0cc4001871b002a008c2428001225e57f40058ff520723b640488695009a41fc83b85d71a2e5e4c27284f10c82133433090870ffa0372011c3b50046021c009809301020054832871b009a41dc24197930c82026c00a801320ca013483b8d171db241fc0148003225e57f435d82730ada191c28684270a024084a1d8acf031a030a043c023225e004c0498081002a12fc83290590e360bd4026907709065e4c32080888047004c049808100450056251802f0946005404e808f0126535c026871b0662004c84090772a02120483f97930c82021c04dd05905ea0226b1b808912ee23ec04d40878bae0cc4043904b0cf209ac8108427069623dcb27409d8026024c0409064812700047fa408f8002004c3bf8002810f5fb489740158946024c00a8331010e004c001871b2102023c49a88f901371c6c89797ed053d024e00a8331010e004c001871b2096420406f808e810f008c0094015802a2c5203bc09303f214645de402b87764daa00ac01301021e6c000c4a3225e002c84284a30026000400a80f50245005600a84a301350056043802b002a004c91480c10e365404240807724f9026e043802b002a)))) (q (q (ReplayFast.packedGroup 6 0x349d3800f0042129c07a800d00363434022802b11362244bf7805711c9003e01080f5211a01d4372800d0036003c0928f54801f0c44006800f01c63384245803100ea1b940858f4d2292190c12f8c97005246b4b5f9716801f129c7ba908d004203d416d800d003659d403a80970bee135cbf794d502a606a400a941501ee003c2298028801b039c0908f550032008407a83e7027200341e980232b6e5e1407d88e5211a190c9a180db02ae062c44d82e10d7629f445e8469029a5bfc9f74019804203d41f38139001a0f4c16d8289011a11a4adb97850146042c00c80288047265c017968a801b01d407a800d00065e0c68688e507ce0be4bc2931111362244011804782ae03ea011c09701ce01d417c80f907ce5e1409c803d280e00a401291ad278e56dcae280e908d23b149fb8022804b00e49044023a6de07e4142802d04ae0cb200dd3a7214203ec6ed889b1122009400d90a1274e03ec6ed889b1122008c018979b0139006e85093a701f6376c44f88cd11364cbc7aa802301ea006c0068047010e5a2c25481c3011e061c0a1826d0135011e85093a701f6376c44d8891004b0b640b197ae8047008c85093a7211a4dbc82982f107664cb444d88bd01f606640b1814c804703ec85093a71bb6066444d88bd01a200a2010c00d2f05006e00d80e700424a048c48ddb11362244254816325165ebc35d82b705b21b7cbdf91e28043006c0739281240246246ed8199113622f4068401b81ce3f2a00ac61f290900360068037003601d400a82cf0042254c0b48095111e4c249958310804300344a9801b002a0b3c03a802301ea003401b8169012a223c98493a72a02008200ac025002a46b2012c01b001a254c0b480252f0a501c014402582d201d400d802301ea003401b93a70052540415e930b0041005600d84a90662008c07380bd012e4e9c00a8ec480432394a8181728037039c090801b001a254a00dd08d05b6003401b80bd1a1a00948d680472f0a012c00d802900421aec1708169112e223c46c891526124c441789459025607c41d982d906e6084ca8883f6808f00948d68023274e05a407a950102e6011c4478cd901f5011e0068037017a0082012c023274e0a2401f8055014605a407a8037004a5e14988889b1122243c253809500560b1c5ab80291aa610ac204402580464e9c0b480f5006e02f4a8082df02e600a4a8d82c72615008e0118025111e4c24022c07527ca3432012c023001a239402b8d0c804701d401191ad08a600a400688e5023200dc05e84a91d8a0b840108047111e224c9848887265a4ebc0354023817a008cadb97472119008e00688e500ea008c08c8047006e4cb46b288a1113a25d4443806b0d1a19ec378401b85fe4c9ca38400faeee0222006c00d076e4234253801b001e017c16d80a300565e1408381408037017c022805f0036224c44e932d00ea015408191ac803703ec4548075001e039c02f8047006e02c443a81f1013211a416d80a3005605cc30280250c3a354c03091ad08a60dcc0218103005201bc089888f0982158498484f527ca006c686406180ea003c02a941500c2343204cc03700be011c058887506ca07c44838075001e039c2fe80a3005605cc05d82db0c3a026205dc453144600a40e58d0c8133199c04c91ad2f365054686400f801e0bc402f8037211a01d417c82ff2b6e3434014805528b246b40f8826f02060b641b980e4801f12a4007905480eb039c090400f81fa003c2538ce10056017c99688a112ea226c44881752f5e0b1c6868029097e050c0b9976d1aa5003e02f80fd27ca226c4488175001d018638c806080bf4e9c846800b024203d409d8003211a002c051815900ea5e1424095012dfe4fdcbbc82e10d76006c159805f285a0284a4796cf1aa501d605e908d01ea05648d682d906e6000c4cb95b7001611243218075282611a49f3837b1b863774170834d00520bfc7024075ab6e190c22482d906e605d4846800b124624a4997890f12ea0f647aa80290c0a050c17086bb1aa601d438886630dde02ec6f941598146000c09d82db05ca4f0c9e090ea82ab05cc014963d01f505268d6978504d2012410a4123823a048a082c719020904fe1a1820b05e209ea02cc04102aa01640b2412d8952045e0058ec481eb059c006c00d01cf002c96740b7af0a4decbc1408b800605ea03bc4a7022d014e27f85052eb100360068120803f12a40d7400d801a23947f68ec500a65e0c08d801f1a1a0be405b93a7001a1b9404b801302d201dc01580e72b6e1c540ac808b02e5039e0b480371a1a039cbc2932b280e226c014889123e2399c04a40e781ea46b406d82cf097e02540b9812d111d01de28485770986137462b8be72e920cb41c9813e80a74b3c07380b7003e1b9404b93a705b6028c009814902be56dc38a97c72f0a01dc029415fa3e203d4014832b2f09052601e82f9235a00e4167816f02920254adb88970e2a165a0a4c2cf00720be4213816f012a225c44788f926120d0c995825f294e5e1207cc0f91381039e00f8d0c816f004c00688e5003e34349f2889b1122015e16980d4803f004402b80290026007c16380b680af004c02b8f7481b746b401481492985015e96784bf02860034284860f003e05cc02b8d5280f7129c0734021836e36f200fc013001a254a00cc28900f5) (q (ReplayFast.packedGroup 6 0x182421b96ed001e54c409b827d1fe100a6006800700524b3cb0d91ac80533fb40038009002600a48c380a101be551c03d40298406001c009802922263d54b4597828053004c7f69055001a19a40144015801a004c04093a7035a005201dc009014100e600c881f0f961de201bc0190d2a028201ac0ff024500be0048006803302440064015858e0352004c00d005e00240488035002a006201ac4c7010500be16d8025005e3f4cac381a10c025aac7f3402f8c020684aa58082801304cc0044021813e005c0018108803320640d3802080070064001402d811600640bd4027aaaa207c010c41f01510066040800c802f06cc003c013002e001c1638028800f005c00391ad05a6008200bc017274e00c4472801902d25ebc4498025098222a406480fa8043003401092ce80335e0c00391ad11ca005c9d380e70242003400c8d0d00da3fb4bc28ec500ba507c01482c701aa223c982802705e202ac0c480d101f5009eb6980fa8033239400b93a70062001c8d682d300ae225c47c908d0d8e009c01680190085005e073800711ca005cbc1800d235a028c030816f001a020468682d3024200a40dc957b11d223ac4608897012a053c07d401791ca00340408d0d000e46b401f80e7024200942608169006e42343638027084e0b4c0878095002e1c5444b88931aa656dc47588a923e218cc14680292e3a0a840668166801300bc015400780263d5400680071a1a02049d38035004a1304472801305b205bc06a8897112622544758887119a0024bc184d702ce1d04bc280390b960624ba98d5302864b3a01cc0290372178a004c2d901a60352003c0072f0600944728083059a004c0b78039012a2254466888f260a225c47c84270662080c00684d709a613640b380fb025e05cc004803b039e047c9d397ad05e242ec02184bf053a6044762403b8ad6004c0b7833101460b6c2e385e90b82354c88f880710161d7c0228029097e3e240ff871e8013004c09781730ad6028c16d818901a2156c0144007859a239401284c1007605ac00393a70012044c08d81670026025444b889311b222a4034825f04d65424adb4009800e4e9c1b9816b019622a4465800d00a2109c3e781c6800f0dcc0b5803b059a09a408c80070196082c4558009111201aa003c11911ae2364455888b2efa001c10a4025800a004a00bc7250e32045c0904005807a005c0128d0d000a4e9c018804380520af407d81b901c100f600b8029004a343417a8074802f4b3c00b80fa8033028c16d800d04d209c48d680192b6d005e041800b024200946868005274e003400b95b7081a1c54138978500ba00946868005274e00c400682d32f36225c47c8344802f009400b88e502c6343400293a70062028c16d82d32f36225c447889311f2236498288a9007a05f4bc180b1279a0ecc82991ad04d2010c1b9813f023a10a40b386831aa500f60128d0d05a6005c472800b024200149d3952b00b2354c08291ac802f00946868047002d00969678005274e00c400680fb0cd206e40b18029058e025444b888f11d64c14ba0401785a600149d38031001a5ebc44b888f112623e449088871fda045c0908025005a46b400b842705e20d2cab787150e321ba4bc281492b6e354c0248741120a044c22a816708d20452016c1bf004f045c09080271d8900967f6811702423b1400293a72f5e225c47c8269235a109c0128347004f0bc417a804c804b3fb47628005274e09a48d682712b6e18cc08b81212f5e224c443889711d60cc401880a305b61c646a980270dc60b8c0149323001200940b386831ea9009e3f58082804b4e9c00685090e8240f405a8469032201747c796b4800b039c041800d0102000c47280fb001a014404880810006009c0bf803d092a012c2138063259e00140a980a3002605cc0b682d3235a00e40128897111e225446c9305119a532c09796872dba02b40b381131aa600b4341805f04d656da031c005097e4b3a002c0050051017e0f894e31e11009e013801280b30b8c5f840278096009c006808100060014472812100525e0c2138059235a017cc0787151d8a47c4adb405f821e0bc49b792ce80b3009cbc183730106012c00680810006239421382d3004e06dcbc18037012a225c48a83f90fae2254466859d0b8e19640b386030bee354c0b996dd01f5009e009800d0102000c47280fb02ae012c002802901460164056802700a2024401e8495039a109c253802b00be03b4089910b00c646b40128895119a186c0e340638026028c030800c80bf003400980a306e2017c8d6806182da423202fc00d0102000c472842700260b4c0ab8203004a225c4478915260a0fe41f894cb0fae0ecc0b996f5097e1c7a02cc03d01d6020c0788113001a0144048802d092a073402580050102000c47280a3002600a407d910b03f2055c8d68025112a5764466859d1e4602aa025c00d01023432002c00d01023434090804b002632ac17a8013057a1c6402a842d068e23cc448932f2646001480240558026003404081d08097020c9678fd100260034040800312a60a6c0aa8120808b46b4a1c8120805f002c09a402380c6002c011818d0e4a0372011c72b0e3a48aa006c00d02e10086a0f8d0c803744ec05c800b0dcd00663198058802f09a40e040158ae61f2c205400f8c12061400b400d8026) (ReplayFast.packedGroup 5 0x11242848041001205f40298489004a4b3c00e860709a61364284817d29121fac2b78085078a0f6c4c080130a25009e004802720fd004e1b48389018e1ed2002c08300b23fb4762800902e60b6c0be8003274e002c06381210026354c002857d00bb135c0b34059807a000c9d391ad04d2112424580e3003e56dc02c800b0242103400940598b1e3b12013c00921410036013800c800300040a54057800206f2028c0010125006600c8446809f000405940238002008a026c00113f1012e00087c680935e4c00640479d120032022c0012d6a0032021c019099100feab7800c807b000468640338032102a017c001088100a6028800c803f000414c401ba6a20032007c05d001900060178001003a4b3a000c00d0036001c96780010016003c04182db0102031c21b8607014a05f4b9d82a709be1d54aaa881f01b207b200dc019000e4b3c000808305b6125c2b6801b0db60284266879300e23d6a00dc00d259e003c04186690ade0f140b9816700261fac2c185870b16284c03f80df0362058c17d4001801a00040078081002b12440144001802a46b40068081001e05cc967800b0106059c9d38001000e0484adb978502fa3cec2be81132ec2354a000c00d02e603ec967800b001e020c0b38081274e00040cb81ab24b202c40248e210afa248c94486c90286030a000c00d02e64b3c007800b02ce02049d3826f000202fc027815a800300340b980fb259e003c04181670d8e004c04093a70002006c05c8e211e7615f44958113024e050cbb0816102a60b0c0394001801a0204007848f000203ec0b992cf0016020c0b393a7023a3cec88980c52372050ca1692eb24b900560b98015003e00340078081092200a40b380b7274d00c69bd97848053003400c8e892f2655bc6e0850d0065005600692cf05ca507c0b980832c3618cc9f680a101be042400a9202803f56dc0068041259e0b94005800f0102199c248924b07e6001c00692cf0016199c007924b02ce02049d3847d02e6020c0be801f00a65d9405f81111b920e5a00fc00d259e002c333800f2496059c04093a708fa05cc041817d00a65d946e48e7122f24972007c013025a0034003800f05b65892007c013005201dc0068081274e00a405f804901de001c00f800f0406004c018968b02b605d4058806701e60302014c0130622003404093a70052003c7a695b6803f00a400981c5001a007c0078081274e3fb47a68182803f007c009400fa59e04848d6800d0026129c0148007001202049d3803d24ea495400790f305fa060201ec00d05ca001c00482db01024e9c0a8978502e656dc17e8d52801f0034172800705b6))) (q (ReplayFast.packedGroup 4 0xbc0008009002601fc83f8041005a035c1698006802b002c00a87eb0fca006450980008033059c56c8019002700840cd804b0025006601e8429004601e472b8e5f102e17a43ce8009019d00563f58015001a028400ac5910fd6002400c84bf005e013436b805700c233b468a4013a512066c00a800782ea0162000c00b00021fac00980070c0e04a401c8864802700043f5800300125daa000c00b000200740048019097e00bc02686b700ae011462086d502010036098819a8003002c000800d00120072006c04d005e00f4643800d034a1c640cd400d809a00bc0018ced02fe2fe2000c00300c6181c301816700a60174009805f19da2f8c03186030bf2181c2c280330d721fac005800d10ce000401f801b0c2200a2031c7eb0006002c0948865007200240bf84ea80c3002402fc017033d01760328144803f019400f402980524e9a01bc00b006d0166086803c802714240094055881a00f2016c0090059014e028800680472084011404980065e0a020c00302b900d6001813c802b000c093400f801e119a009c00300ca00d2001c007259e000c00480a105b6354c041817d018d000e0018082800b003c024853908cd000e00b800500065e12002c0130a120012009c0550029000e00380830006001602e80248007001400193a708e6) (q (ReplayFast.packedGroup 3 0x1246a9802500a61ebc2fa8167008e00c2002d5b7000e000c01e800b000a069401a819f0e2a06740579059014e317ca3f807d04d60dcc6d8801f00a1001603f800b2b6e167c003800900260054790875b003250840a387ab0c76185c01280050242014c02a9784803318bc31a80190eaa010a00cc05b2dbd00562cf801c802701fc36d96190d721adc26784d50eb61d7c3308f5a8013002c00381670026002400a87450c6a051cbd894d2802b002c001801526be051a00ac7550ade5e2a004c00b009e50843db8146800f1fac6a9800700120b6c01b4009804600f42148c870fd600ec01740078fd600f40b380151dde) (ReplayFast.packedGroup 1 0x8802b259e005c000802711c90006000859f01422394303800c8003001c002800100060024350869b2c3215442fa800f0c22014a004c07f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39762 : (runProg 6 (evenMask 217) (s39762,get4 s39762 0) p39762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h70 h72 h77 h92 h94 h98 h103 h104 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3234,(R (R Z6901 u70 70) u77 77),(R u1 Z3 1)⟩,⟨Z878,Z4086,(R (R Z7595 u34 34) u98 98),Z878⟩,⟨(R u27 Z1559 27),(R (R Z4761 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,(R Z5505 u120 120),Z2471,Z2471⟩⟩,⟨⟨Z183,Z3341,(R (R (R Z6997 u34 34) u70 70) u98 98),Z183⟩,⟨Z1019,Z4274,(R (R Z7761 u34 34) u98 98),Z1019⟩,⟨Z1853,(R (R Z4852 u8 8) u72 72),Z1853,Z1853⟩,⟨Z2660,Z5774,Z2660,Z2660⟩⟩,⟨⟨(R u91 Z544 91),Z3568,Z7169,(R u91 Z544 91)⟩,⟨Z1167,Z4468,Z1167,Z1167⟩,⟨Z2219,Z5079,Z2219,Z2219⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6248 u77 77),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z3854,(R (R (R Z7356 u34 34) u77 77) u98 98),(R (R Z719 u70 70) u77 77)⟩,⟨(R Z1357 u92 92),Z4616,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2356,Z5180,Z2356,Z2356⟩,⟨(R u121 Z2978 121),Z6694,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3264,(R (R (R (R Z6922 u34 34) u70 70) u77 77) u98 98),(R u65 Z28 65)⟩,⟨Z918,Z4126,(R (R (R Z7644 u34 34) u98 98) u104 104),Z918⟩,⟨(R u91 Z1598 91),(R (R Z4784 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,Z5602,Z2541,Z2541⟩⟩,⟨⟨Z343,Z3388,(R Z7018 u70 70),Z343⟩,⟨(R (R Z1065 u5 5) u53 53),Z4320,(R Z7797 u104 104),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z4869 u8 8) u72 72),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2687,(R Z5847 u120 120),Z2687,Z2687⟩⟩,⟨⟨Z588,Z3642,(R Z7219 u104 104),Z588⟩,⟨Z1193,Z4510,Z1193,Z1193⟩,⟨Z2235,Z5099,Z2235,Z2235⟩,⟨Z2872,Z6366,Z2872,Z2872⟩⟩,⟨⟨Z759,Z3883,(R Z7383 u77 77),Z759⟩,⟨(R u27 Z1396 27),(R Z4660 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,Z5261,Z2388,Z2388⟩,⟨Z3074,Z6758,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3280,(R Z6942 u70 70),(R u65 Z69 65)⟩,⟨Z935,Z4160,Z7673,Z935⟩,⟨(R (R Z1658 u92 92) u94 94),(R (R Z4802 u8 8) u72 72),(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,⟨Z2594,(R Z5689 u120 120),Z2594,Z2594⟩⟩,⟨⟨Z472,Z3446,Z7047,Z472⟩,⟨(R u30 Z1100 30),Z4366,Z7818,(R u30 Z1100 30)⟩,⟨Z2117,(R (R (R Z4898 u8 8) u72 72) u120 120),Z2117,Z2117⟩,⟨(R u101 Z2742 101),Z6012,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R Z615 u92 92),Z3722,(R Z7265 u104 104),(R Z615 u92 92)⟩,⟨Z1219,Z4542,Z1219,Z1219⟩,⟨Z2255,Z5132,Z2255,Z2255⟩,⟨(R u57 Z2929 57),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z789,(R (R Z3994 u8 8) u72 72),(R (R Z7449 u34 34) u98 98),Z789⟩,⟨(R Z1495 u94 94),(R Z4696 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2432 u103 103),Z5383,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u57 Z3118 57),(R (R Z6839 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3306,(R Z6966 u70 70),(R u65 Z130 65)⟩,⟨Z990,Z4210,(R (R (R Z7742 u34 34) u98 98) u104 104),Z990⟩,⟨(R Z1813 u103 103),(R (R Z4826 u8 8) u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2644,(R Z5748 u120 120),Z2644,Z2644⟩⟩,⟨⟨Z499,Z3512,(R Z7110 u104 104),Z499⟩,⟨Z1125,Z4430,Z1125,Z1125⟩,⟨(R Z2168 u98 98),Z5029,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z2804 u102 102),(R Z6080 u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z678,Z3784,(R Z7302 u77 77),Z678⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4578,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2271,Z5158,Z2271,Z2271⟩,⟨Z2946,(R Z6614 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z819,(R (R Z4026 u8 8) u72 72),(R (R Z7528 u34 34) u98 98),Z819⟩,⟨(R u30 Z1513 30),Z4732,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2450,Z5443,Z2450,Z2450⟩,⟨Z3186,Z6869,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3241,(R (R (R Z6907 u34 34) u70 70) u98 98),(R u1 Z10 1)⟩,⟨Z898,Z4096,(R Z7605 u104 104),Z898⟩,⟨(R u27 Z1570 27),(R (R Z4765 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2480,(R Z5538 u120 120),Z2480,Z2480⟩⟩,⟨⟨(R Z190 u72 72),Z3355,(R (R Z7001 u70 70) u104 104),(R Z190 u72 72)⟩,⟨Z1027,Z4286,(R (R Z7765 u34 34) u98 98),Z1027⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z4856 u8 8) u72 72),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2664,Z5780,Z2664,Z2664⟩⟩,⟨⟨(R u91 Z554 91),Z3579,(R Z7182 u77 77),(R u91 Z554 91)⟩,⟨Z1177,Z4476,Z1177,Z1177⟩,⟨Z2223,(R Z5084 u120 120),Z2223,Z2223⟩,⟨Z2860,(R (R Z6262 u77 77) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z724,Z3861,(R (R (R Z7360 u34 34) u77 77) u98 98),Z724⟩,⟨(R u27 Z1377 27),Z4624,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,Z5184,Z2362,Z2362⟩,⟨(R u121 Z2982 121),(R (R Z6715 u70 70) u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3268,(R (R Z6926 u70 70) u77 77),(R u65 Z32 65)⟩,⟨Z923,Z4134,(R (R Z7648 u34 34) u98 98),Z923⟩,⟨(R u30 Z1621 30),(R (R Z4789 u8 8) u72 72),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2567 u34 34),(R Z5634 u120 120),(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3415,(R Z7025 u70 70),(R (R Z350 u72 72) u103 103)⟩,⟨Z1070,Z4328,(R Z7803 u104 104),Z1070⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z4877 u8 8) u72 72),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R Z2694 u120 120),(R Z5853 u120 120),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z592,Z3649,Z7234,Z592⟩,⟨Z1197,Z4518,Z1197,Z1197⟩,⟨Z2239,Z5112,Z2239,Z2239⟩,⟨Z2876,Z6423,Z2876,Z2876⟩⟩,⟨⟨(R Z771 u77 77),Z3887,(R Z7394 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1400 27),Z4668,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z5273 u120 120),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3089,(R Z6773 u77 77),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3284,(R Z6947 u70 70),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),Z4172,Z7678,(R u27 Z954 27)⟩,⟨Z1765,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1765,Z1765⟩,⟨Z2616,(R Z5694 u120 120),Z2616,Z2616⟩⟩,⟨⟨Z481,Z3470,(R (R (R Z7058 u34 34) u77 77) u98 98),Z481⟩,⟨(R u30 Z1104 30),Z4402,Z7833,(R u30 Z1104 30)⟩,⟨Z2140,(R (R Z4902 u8 8) u72 72),Z2140,Z2140⟩,⟨Z2764,(R (R Z6038 u70 70) u77 77),Z2764,Z2764⟩⟩,⟨⟨(R Z639 u5 5),Z3752,(R Z7269 u104 104),(R Z639 u5 5)⟩,⟨(R Z1226 u8 8),Z4550,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2259,Z5137,Z2259,Z2259⟩,⟨(R u121 Z2933 121),(R (R Z6544 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4002 u8 8) u72 72),(R Z7467 u104 104),(R Z799 u8 8)⟩,⟨(R u30 Z1501 30),Z4706,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2436,Z5400,Z2436,Z2436⟩,⟨(R u121 Z3138 121),(R (R Z6844 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z161,Z3313,(R (R Z6974 u70 70) u104 104),Z161⟩,⟨Z1001,Z4226,(R (R (R Z7746 u34 34) u98 98) u104 104),Z1001⟩,⟨Z1818,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1818,Z1818⟩,⟨Z2648,Z5752,Z2648,Z2648⟩⟩,⟨⟨Z506,Z3522,Z7115,Z506⟩,⟨(R Z1143 u94 94),Z4442,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2188,Z5060,Z2188,Z2188⟩,⟨Z2813,(R Z6092 u70 70),Z2813,Z2813⟩⟩,⟨⟨Z682,Z3799,(R Z7306 u77 77),Z682⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4588,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2275,Z5163,Z2275,Z2275⟩,⟨(R u57 Z2950 57),Z6633,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z826,(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z7545 u104 104),Z826⟩,⟨(R u30 Z1517 30),(R (R Z4744 u8 8) u72 72),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2454,Z5467,Z2454,Z2454⟩,⟨Z3196,Z6880,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3251,(R Z6913 u70 70),(R u65 Z20 65)⟩,⟨Z907,(R Z4108 u120 120),(R Z7611 u104 104),Z907⟩,⟨(R u91 Z1584 91),(R (R Z4771 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2487 u104 104),Z5587,(R Z2487 u104 104),(R Z2487 u104 104)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3373,(R (R Z7009 u70 70) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1036 u92 92),(R Z4298 u120 120),(R Z7769 u104 104),(R Z1036 u92 92)⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z4860 u8 8) u72 72),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2670,Z5789,Z2670,Z2670⟩⟩,⟨⟨Z560,Z3601,(R Z7194 u104 104),Z560⟩,⟨Z1182,Z4488,Z1182,Z1182⟩,⟨Z2227,Z5089,Z2227,Z2227⟩,⟨Z2864,(R Z6274 u77 77),Z2864,Z2864⟩⟩,⟨⟨Z733,Z3866,(R (R Z7371 u77 77) u104 104),Z733⟩,⟨(R u91 Z1387 91),Z4638,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,Z5190,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6727 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3272,(R (R Z6930 u70 70) u77 77),(R u1 Z36 1)⟩,⟨Z927,Z4142,(R Z7661 u104 104),Z927⟩,⟨Z1640,(R (R Z4794 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2578,Z5641,Z2578,Z2578⟩⟩,⟨⟨(R u1 Z411 1),Z3432,(R Z7030 u70 70),(R u1 Z411 1)⟩,⟨Z1092,Z4344,(R Z7808 u104 104),Z1092⟩,⟨Z2064,(R (R Z4887 u8 8) u72 72),Z2064,Z2064⟩,⟨(R Z2698 u120 120),Z5860,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z598,Z3691,(R (R (R Z7249 u34 34) u98 98) u104 104),Z598⟩,⟨Z1201,Z4526,Z1201,Z1201⟩,⟨Z2243,Z5117,Z2243,Z2243⟩,⟨Z2880,(R (R Z6454 u34 34) u98 98),Z2880,Z2880⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z3978 u8 8) u72 72),Z7422,(R Z776 u77 77)⟩,⟨(R u27 Z1404 27),(R Z4678 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2408 u39 39) u45 45),(R Z5348 u120 120),(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3099,(R (R Z6796 u34 34) u98 98),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3291,(R Z6954 u70 70),(R u65 Z115 65)⟩,⟨(R u91 Z971 91),Z4180,(R (R (R Z7733 u34 34) u98 98) u104 104),(R u91 Z971 91)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z4814 u8 8) u72 72),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2626,Z5711,Z2626,Z2626⟩⟩,⟨⟨Z485,Z3488,(R Z7074 u104 104),Z485⟩,⟨Z1108,Z4412,Z7847,Z1108⟩,⟨Z2147,Z4988,Z2147,Z2147⟩,⟨Z2771,(R Z6056 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3757,Z7282,(R (R Z644 u5 5) u45 45)⟩,⟨Z1232,Z4558,Z1232,Z1232⟩,⟨Z2263,Z5149,Z2263,Z2263⟩,⟨(R u121 Z2938 121),(R (R Z6554 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z804,(R (R Z4010 u8 8) u72 72),Z7494,Z804⟩,⟨(R u30 Z1505 30),(R Z4716 u120 120),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2441,(R Z5408 u120 120),Z2441,Z2441⟩,⟨(R u121 Z3149 121),Z6849,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨Z165,Z3319,(R Z6978 u70 70),Z165⟩,⟨Z1008,Z4242,(R (R Z7750 u34 34) u98 98),Z1008⟩,⟨Z1826,(R (R Z4840 u8 8) u72 72),Z1826,Z1826⟩,⟨Z2652,Z5763,Z2652,Z2652⟩⟩,⟨⟨Z510,Z3545,(R (R Z7133 u34 34) u98 98),Z510⟩,⟨Z1148,Z4450,Z1148,Z1148⟩,⟨Z2198,Z5066,Z2198,Z2198⟩,⟨(R (R Z2829 u39 39) u53 53),Z6143,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z686,Z3822,(R (R Z7335 u77 77) u104 104),Z686⟩,⟨Z1307,Z4596,Z1307,Z1307⟩,⟨(R u101 Z2313 101),Z5171,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2954 57),Z6645,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z830,(R (R Z4042 u8 8) u72 72),Z7571,Z830⟩,⟨(R u30 Z1521 30),(R (R Z4753 u8 8) u72 72),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2459,Z5487,Z2459,Z2459⟩,⟨(R Z3206 u94 94),(R Z6887 u70 70),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3259,(R (R Z6917 u70 70) u77 77),(R u65 Z24 65)⟩,⟨Z911,Z4116,Z7623,Z911⟩,⟨(R u91 Z1591 91),(R (R Z4777 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),Z5596,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3382,(R (R Z7014 u70 70) u104 104),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1041 u92 92),Z4308,(R Z7774 u104 104),(R Z1041 u92 92)⟩,⟨(R u101 Z1902 101),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2677,(R Z5819 u120 120),Z2677,Z2677⟩⟩,⟨⟨Z576,Z3614,Z7200,Z576⟩,⟨Z1187,Z4502,Z1187,Z1187⟩,⟨Z2231,Z5093,Z2231,Z2231⟩,⟨Z2868,Z6321,Z2868,Z2868⟩⟩,⟨⟨Z739,Z3879,(R (R Z7375 u77 77) u104 104),Z739⟩,⟨(R u91 Z1391 91),Z4646,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2379 u102 102),Z5215,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6749,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3276,(R (R (R Z6936 u34 34) u70 70) u98 98),(R u1 Z41 1)⟩,⟨Z931,Z4152,(R Z7665 u104 104),Z931⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z4798 u8 8) u72 72),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2590 u98 98),(R Z5659 u120 120),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u65 Z441 65),Z3439,(R Z7037 u77 77),(R u65 Z441 65)⟩,⟨Z1096,Z4358,(R Z7813 u104 104),Z1096⟩,⟨(R u121 Z2102 121),(R (R Z4891 u8 8) u72 72),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2734 101),(R Z5871 u120 120),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z606,Z3708,(R (R Z7253 u34 34) u98 98),Z606⟩,⟨Z1208,Z4534,Z1208,Z1208⟩,⟨Z2251,Z5127,Z2251,Z2251⟩,⟨(R u57 Z2916 57),Z6488,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z781,(R (R Z3986 u8 8) u72 72),(R (R Z7444 u34 34) u98 98),Z781⟩,⟨(R u30 Z1455 30),Z4686,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2421,Z5377,Z2421,Z2421⟩,⟨(R Z3103 u92 92),Z6811,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3297,(R (R (R Z6961 u34 34) u70 70) u98 98),(R u65 Z125 65)⟩,⟨(R u91 Z980 91),Z4188,(R (R Z7737 u34 34) u98 98),(R u91 Z980 91)⟩,⟨Z1800,(R (R Z4819 u8 8) u72 72),Z1800,Z1800⟩,⟨Z2633,Z5735,Z2633,Z2633⟩⟩,⟨⟨Z492,Z3495,(R Z7099 u104 104),Z492⟩,⟨(R u30 Z1112 30),Z4422,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2162,Z5018,Z2162,Z2162⟩,⟨Z2797,(R (R (R Z6064 u34 34) u70 70) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u30 Z674 30),Z3764,(R Z7295 u77 77),(R u30 Z674 30)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4568,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2267,(R Z5153 u120 120),Z2267,Z2267⟩,⟨(R u121 Z2942 121),(R (R Z6564 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z810,(R (R Z4018 u8 8) u72 72),(R (R Z7522 u34 34) u98 98),Z810⟩,⟨(R u30 Z1509 30),Z4724,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2445,Z5431,Z2445,Z2445⟩,⟨(R u30 Z3173 30),(R Z6858 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨Z176,Z3331,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u104 104),Z176⟩,⟨Z1014,Z4262,(R (R Z7756 u34 34) u98 98),Z1014⟩,⟨Z1836,(R (R Z4846 u8 8) u72 72),Z1836,Z1836⟩,⟨Z2656,Z5769,Z2656,Z2656⟩⟩,⟨⟨(R u27 Z522 27),Z3550,(R Z7147 u104 104),(R u27 Z522 27)⟩,⟨Z1158,Z4460,Z1158,Z1158⟩,⟨Z2207,Z5072,Z2207,Z2207⟩,⟨Z2845,(R Z6202 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u30 Z690 30),Z3828,(R Z7340 u77 77),(R u30 Z690 30)⟩,⟨Z1353,(R Z4606 u120 120),Z1353,Z1353⟩,⟨Z2341,Z5176,Z2341,Z2341⟩,⟨(R u121 Z2974 121),Z6663,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z862 65),Z4060,(R (R (R Z7589 u34 34) u98 98) u104 104),(R u65 Z862 65)⟩,⟨(R u30 Z1526 30),(R (R Z4757 u8 8) u72 72),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2464,Z5494,Z2464,Z2464⟩,⟨(R Z3210 u94 94),(R Z6895 u70 70),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3236,(R Z6902 u70 70),(R u1 Z5 1)⟩,⟨Z883,Z4090,(R (R Z7596 u34 34) u98 98),Z883⟩,⟨(R u27 Z1560 27),(R (R Z4762 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2473,Z5507,Z2473,Z2473⟩⟩,⟨⟨Z187,Z3351,(R (R (R Z6998 u34 34) u70 70) u98 98),Z187⟩,⟨Z1021,Z4278,(R (R Z7762 u34 34) u98 98),Z1021⟩,⟨Z1854,(R (R Z4853 u8 8) u72 72),Z1854,Z1854⟩,⟨Z2661,(R Z5775 u120 120),Z2661,Z2661⟩⟩,⟨⟨(R u91 Z546 91),Z3572,(R Z7173 u77 77),(R u91 Z546 91)⟩,⟨Z1170,Z4470,Z1170,Z1170⟩,⟨Z2220,Z5081,Z2220,Z2220⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R (R Z6254 u34 34) u77 77) u98 98),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z3858,(R (R (R Z7357 u34 34) u77 77) u98 98),(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨(R u27 Z1364 27),Z4618,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2358,Z5181,Z2358,Z2358⟩,⟨(R u121 Z2979 121),Z6696,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3265,(R (R Z6923 u70 70) u77 77),(R u65 Z29 65)⟩,⟨Z920,Z4128,(R (R Z7645 u34 34) u98 98),Z920⟩,⟨Z1606,(R (R Z4785 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2554,(R Z5604 u120 120),Z2554,Z2554⟩⟩,⟨⟨(R Z347 u72 72),Z3390,(R Z7021 u70 70),(R Z347 u72 72)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4322,(R Z7798 u104 104),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2688,(R Z5848 u120 120),Z2688,Z2688⟩⟩,⟨⟨Z589,Z3644,(R (R Z7228 u34 34) u98 98),Z589⟩,⟨Z1194,Z4512,Z1194,Z1194⟩,⟨Z2236,Z5100,Z2236,Z2236⟩,⟨Z2873,Z6414,Z2873,Z2873⟩⟩,⟨⟨Z760,Z3884,(R Z7385 u77 77),Z760⟩,⟨(R u27 Z1397 27),Z4662,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2389,(R Z5264 u120 120),Z2389,Z2389⟩,⟨Z3075,Z6759,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3281,(R Z6943 u70 70),(R (R Z87 u70 70) u98 98)⟩,⟨Z936,Z4162,Z7674,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4803 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2600,Z5690,Z2600,Z2600⟩⟩,⟨⟨Z475,Z3447,Z7051,Z475⟩,⟨Z1101,Z4368,Z7822,Z1101⟩,⟨Z2130,(R (R (R Z4899 u8 8) u72 72) u120 120),Z2130,Z2130⟩,⟨(R u101 Z2745 101),(R Z6030 u70 70),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R Z616 u92 92),Z3724,(R Z7266 u104 104),(R Z616 u92 92)⟩,⟨(R Z1222 u8 8),Z4544,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2256,(R Z5134 u120 120),Z2256,Z2256⟩,⟨(R u121 Z2930 121),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z793,(R (R Z3996 u8 8) u72 72),Z7457,Z793⟩,⟨(R (R Z1496 u77 77) u94 94),Z4698,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R Z2433 u103 103),Z5387,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3132 121),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨Z139,Z3309,(R Z6970 u70 70),Z139⟩,⟨Z995,Z4212,(R (R (R Z7743 u34 34) u98 98) u104 104),Z995⟩,⟨(R Z1814 u103 103),(R (R Z4827 u8 8) u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2645,(R Z5749 u120 120),Z2645,Z2645⟩⟩,⟨⟨Z500,Z3517,Z7111,Z500⟩,⟨Z1128,Z4432,Z1128,Z1128⟩,⟨(R Z2169 u98 98),Z5033,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6082 u70 70),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u30 Z679 30),Z3786,(R Z7303 u77 77),(R u30 Z679 30)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4582,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2272,Z5159,Z2272,Z2272⟩,⟨(R u57 Z2947 57),(R Z6622 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z822,(R (R Z4028 u8 8) u72 72),(R (R Z7529 u34 34) u98 98),Z822⟩,⟨(R u30 Z1514 30),(R (R Z4733 u8 8) u72 72),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2451,Z5451,Z2451,Z2451⟩,⟨Z3187,Z6870,Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R (R Z6909 u70 70) u104 104),(R u1 Z15 1)⟩,⟨Z904,Z4098,(R Z7607 u104 104),Z904⟩,⟨(R u27 Z1571 27),(R (R Z4766 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2482 u104 104),(R Z5568 u120 120),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z191,Z3357,(R Z7003 u70 70),Z191⟩,⟨Z1028,Z4288,(R (R Z7766 u34 34) u98 98),Z1028⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z4857 u8 8) u72 72),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2665,(R Z5783 u120 120),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z555 91),Z3589,(R Z7183 u77 77),(R u91 Z555 91)⟩,⟨Z1178,Z4480,Z1178,Z1178⟩,⟨Z2224,Z5085,Z2224,Z2224⟩,⟨Z2861,(R (R Z6264 u77 77) u104 104),Z2861,Z2861⟩⟩,⟨⟨Z726,Z3862,(R Z7364 u77 77),Z726⟩,⟨(R u91 Z1383 91),Z4626,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2365,(R Z5187 u120 120),Z2365,Z2365⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6719 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3269,(R (R Z6927 u70 70) u77 77),(R u65 Z33 65)⟩,⟨Z924,Z4136,(R (R Z7649 u34 34) u98 98),Z924⟩,⟨(R u30 Z1622 30),(R (R Z4791 u8 8) u72 72),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2568,Z5636,Z2568,Z2568⟩⟩,⟨⟨(R Z352 u103 103),Z3417,(R Z7026 u70 70),(R Z352 u103 103)⟩,⟨Z1073,Z4330,(R Z7804 u104 104),Z1073⟩,⟨(R u38 Z2025 38),(R (R Z4882 u8 8) u72 72),(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨(R Z2695 u120 120),Z5854,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z593,Z3651,Z7235,Z593⟩,⟨Z1198,Z4520,Z1198,Z1198⟩,⟨Z2240,Z5113,Z2240,Z2240⟩,⟨Z2877,Z6424,Z2877,Z2877⟩⟩,⟨⟨(R Z772 u77 77),Z3891,(R Z7403 u104 104),(R Z772 u77 77)⟩,⟨(R u27 Z1401 27),Z4670,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z5303 u120 120),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3090,(R Z6775 u77 77),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3285,(R (R (R Z6949 u34 34) u70 70) u98 98),(R u1 Z101 1)⟩,⟨(R u91 Z964 91),(R Z4174 u120 120),Z7679,(R u91 Z964 91)⟩,⟨Z1773,(R (R Z4810 u8 8) u72 72),Z1773,Z1773⟩,⟨Z2619,Z5695,Z2619,Z2619⟩⟩,⟨⟨Z482,Z3471,(R (R Z7060 u77 77) u104 104),Z482⟩,⟨Z1105,(R Z4406 u120 120),Z7836,Z1105⟩,⟨(R Z2141 u34 34),(R (R Z4903 u8 8) u72 72),(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2766,(R (R Z6040 u70 70) u77 77),Z2766,Z2766⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3754,(R Z7270 u104 104),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1227 u8 8),Z4552,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2260,Z5141,Z2260,Z2260⟩,⟨(R u121 Z2934 121),(R (R Z6548 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4004 u8 8) u72 72),Z7475,(R Z801 u8 8)⟩,⟨(R u30 Z1502 30),Z4708,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2437,Z5403,Z2437,Z2437⟩,⟨(R u121 Z3142 121),(R (R Z6846 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3314 u120 120),(R Z6975 u70 70),(R Z162 u8 8)⟩,⟨Z1002,Z4228,(R (R (R Z7747 u34 34) u98 98) u104 104),Z1002⟩,⟨Z1823,(R (R Z4836 u8 8) u72 72),Z1823,Z1823⟩,⟨Z2649,Z5754,Z2649,Z2649⟩⟩,⟨⟨Z507,Z3524,(R (R Z7128 u34 34) u98 98),Z507⟩,⟨(R (R Z1145 u70 70) u94 94),Z4444,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2193,Z5061,Z2193,Z2193⟩,⟨Z2815,Z6120,Z2815,Z2815⟩⟩,⟨⟨(R u30 Z683 30),Z3818,(R (R Z7312 u77 77) u104 104),(R u30 Z683 30)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4590,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z5165,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2951 57),Z6636,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4036 u8 8) u72 72) u120 120),Z7553,(R Z827 u72 72)⟩,⟨(R u30 Z1518 30),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2455,(R Z5469 u120 120),Z2455,Z2455⟩,⟨Z3198,(R Z6884 u70 70),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3252,(R Z6914 u70 70),(R u65 Z21 65)⟩,⟨Z908,Z4110,Z7614,Z908⟩,⟨(R u91 Z1585 91),(R (R Z4774 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2488,Z5588,Z2488,Z2488⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3375,(R (R Z7010 u70 70) u104 104),(R u101 (R u65 Z239 65) 101)⟩,⟨(R Z1037 u92 92),(R Z4300 u120 120),(R Z7770 u104 104),(R Z1037 u92 92)⟩,⟨(R u101 Z1898 101),(R (R Z4861 u8 8) u72 72),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2672,Z5793,Z2672,Z2672⟩⟩,⟨⟨Z565,Z3602,Z7196,Z565⟩,⟨Z1183,Z4496,Z1183,Z1183⟩,⟨Z2228,Z5090,Z2228,Z2228⟩,⟨Z2865,(R Z6276 u77 77),Z2865,Z2865⟩⟩,⟨⟨Z734,Z3868,(R (R Z7372 u77 77) u104 104),Z734⟩,⟨(R u91 Z1388 91),Z4640,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,Z5191,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6731,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3273,(R (R Z6931 u70 70) u77 77),(R u1 Z37 1)⟩,⟨Z928,Z4144,(R Z7662 u104 104),Z928⟩,⟨Z1641,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1641,Z1641⟩,⟨Z2580,(R Z5643 u120 120),Z2580,Z2580⟩⟩,⟨⟨(R u1 Z417 1),Z3433,(R Z7031 u70 70),(R u1 Z417 1)⟩,⟨Z1093,Z4348,(R Z7809 u104 104),Z1093⟩,⟨(R u57 Z2067 57),(R (R Z4888 u8 8) u72 72),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2699 u120 120),(R Z5863 u120 120),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z600,Z3692,(R (R Z7250 u34 34) u98 98),Z600⟩,⟨Z1202,Z4528,Z1202,Z1202⟩,⟨Z2245,(R Z5123 u120 120),Z2245,Z2245⟩,⟨Z2881,(R (R Z6456 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨Z777,(R (R Z3980 u8 8) u72 72),(R (R Z7424 u34 34) u98 98),Z777⟩,⟨Z1447,(R Z4680 u120 120),Z1447,Z1447⟩,⟨Z2414,Z5361,Z2414,Z2414⟩,⟨(R Z3100 u92 92),(R Z6798 u104 104),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3293,(R Z6955 u70 70),(R u65 Z116 65)⟩,⟨(R u91 Z973 91),Z4182,(R (R Z7734 u34 34) u98 98),(R u91 Z973 91)⟩,⟨(R Z1789 u33 33),(R (R Z4815 u8 8) u72 72),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2627,(R Z5713 u120 120),Z2627,Z2627⟩⟩,⟨⟨Z488,Z3489,(R (R Z7085 u34 34) u98 98),Z488⟩,⟨(R u30 Z1109 30),Z4416,Z7851,(R u30 Z1109 30)⟩,⟨Z2150,Z5013,Z2150,Z2150⟩,⟨Z2784,(R (R (R Z6061 u34 34) u70 70) u98 98),Z2784,Z2784⟩⟩,⟨⟨Z671,Z3760,Z7285,Z671⟩,⟨Z1238,Z4562,Z1238,Z1238⟩,⟨Z2264,Z5150,Z2264,Z2264⟩,⟨(R u121 Z2939 121),(R (R Z6556 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z806,(R (R Z4012 u8 8) u72 72),(R (R Z7502 u34 34) u98 98),Z806⟩,⟨(R u30 Z1506 30),(R Z4718 u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2442,Z5409,Z2442,Z2442⟩,⟨(R u121 Z3150 121),Z6851,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3320,(R Z6979 u70 70),(R Z166 u8 8)⟩,⟨Z1011,Z4246,(R (R Z7751 u34 34) u98 98),Z1011⟩,⟨Z1827,(R (R Z4842 u8 8) u72 72),Z1827,Z1827⟩,⟨Z2653,(R Z5764 u120 120),Z2653,Z2653⟩⟩,⟨⟨Z511,Z3546,(R (R Z7134 u34 34) u98 98),Z511⟩,⟨Z1151,(R Z4454 u120 120),Z1151,Z1151⟩,⟨Z2201,Z5067,Z2201,Z2201⟩,⟨(R (R Z2830 u39 39) u53 53),Z6144,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u30 Z687 30),Z3823,(R Z7337 u77 77),(R u30 Z687 30)⟩,⟨(R u30 Z1324 30),Z4598,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2316 101),Z5172,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2955 57),Z6649,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4044 u8 8) u72 72),Z7572,(R u1 Z836 1)⟩,⟨(R u30 Z1523 30),(R (R Z4754 u8 8) u72 72),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2460,Z5489,Z2460,Z2460⟩,⟨(R Z3207 u94 94),(R Z6889 u70 70),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3260,(R (R Z6918 u70 70) u77 77),(R u65 Z25 65)⟩,⟨Z913,Z4118,Z7624,Z913⟩,⟨(R u91 Z1592 91),(R (R Z4781 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),Z5598,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3384,(R (R Z7015 u70 70) u104 104),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1042,Z4310,(R Z7775 u104 104),Z1042⟩,⟨(R u101 Z1903 101),(R (R Z4865 u8 8) u72 72),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2681,Z5820,Z2681,Z2681⟩⟩,⟨⟨Z578,Z3616,(R (R Z7205 u34 34) u98 98),Z578⟩,⟨Z1188,Z4504,Z1188,Z1188⟩,⟨Z2232,Z5095,Z2232,Z2232⟩,⟨Z2869,Z6324,Z2869,Z2869⟩⟩,⟨⟨Z755,Z3880,(R (R Z7376 u77 77) u104 104),Z755⟩,⟨(R u91 Z1392 91),Z4650,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2380 u102 102),Z5221,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3052,Z6750,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3277,(R (R Z6938 u70 70) u104 104),(R u1 Z43 1)⟩,⟨Z932,Z4154,Z7667,Z932⟩,⟨(R (R Z1654 u92 92) u94 94),(R (R Z4799 u8 8) u72 72),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R Z2591 u98 98),Z5661,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z455 u77 77),Z3441,Z7038,(R Z455 u77 77)⟩,⟨(R u30 Z1097 30),Z4360,(R Z7814 u104 104),(R u30 Z1097 30)⟩,⟨(R u121 Z2106 121),(R (R Z4892 u8 8) u72 72),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 Z2736 101),(R Z5968 u77 77),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z609,Z3716,(R (R Z7254 u34 34) u98 98),Z609⟩,⟨Z1210,Z4536,Z1210,Z1210⟩,⟨Z2252,Z5128,Z2252,Z2252⟩,⟨(R u57 Z2917 57),(R (R Z6534 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z783,(R (R Z3988 u8 8) u72 72),(R (R (R Z7445 u34 34) u98 98) u104 104),Z783⟩,⟨(R u30 Z1457 30),Z4688,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2427,(R Z5378 u120 120),Z2427,Z2427⟩,⟨Z3105,Z6814,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3300,(R (R Z6963 u70 70) u104 104),(R u65 Z126 65)⟩,⟨(R u91 Z982 91),Z4190,(R (R Z7739 u34 34) u98 98),(R u91 Z982 91)⟩,⟨Z1801,(R (R Z4821 u8 8) u72 72),Z1801,Z1801⟩,⟨Z2639,Z5736,Z2639,Z2639⟩⟩,⟨⟨Z495,Z3508,Z7100,Z495⟩,⟨Z1114,Z4424,Z1114,Z1114⟩,⟨(R Z2164 u98 98),Z5021,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6066 u70 70),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z675,Z3775,(R (R (R Z7297 u34 34) u77 77) u98 98),Z675⟩,⟨(R (R Z1251 u72 72) u120 120),Z4572,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2268,Z5154,Z2268,Z2268⟩,⟨(R u121 Z2943 121),(R (R Z6568 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z813,(R (R Z4020 u8 8) u72 72),(R (R (R Z7523 u34 34) u98 98) u104 104),Z813⟩,⟨(R u30 Z1510 30),Z4726,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2446,Z5432,Z2446,Z2446⟩,⟨(R u30 Z3174 30),(R Z6859 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨Z177,Z3335,(R (R (R Z6994 u34 34) u70 70) u98 98),Z177⟩,⟨Z1015,Z4264,(R (R Z7758 u34 34) u98 98),Z1015⟩,⟨Z1837,(R (R Z4847 u8 8) u72 72),Z1837,Z1837⟩,⟨Z2657,(R Z5770 u120 120),Z2657,Z2657⟩⟩,⟨⟨(R u27 Z531 27),Z3551,(R Z7148 u104 104),(R u27 Z531 27)⟩,⟨Z1160,Z4462,Z1160,Z1160⟩,⟨Z2211,Z5073,Z2211,Z2211⟩,⟨Z2847,(R Z6204 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u30 Z691 30),Z3829,(R (R (R Z7353 u34 34) u77 77) u98 98),(R u30 Z691 30)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4608 u120 120),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2342,Z5177,Z2342,Z2342⟩,⟨(R u121 Z2975 121),Z6664,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4070,(R (R Z7590 u34 34) u98 98),(R u65 Z866 65)⟩,⟨Z1553,(R (R Z4758 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2465,Z5496,Z2465,Z2465⟩,⟨Z3211,(R Z6897 u70 70),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3239,(R Z6903 u70 70),(R u1 Z6 1)⟩,⟨Z894,Z4092,(R Z7597 u104 104),Z894⟩,⟨(R u27 Z1565 27),(R (R Z4763 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2474,Z5516,Z2474,Z2474⟩⟩,⟨⟨(R Z188 u72 72),Z3352,(R (R (R Z6999 u34 34) u70 70) u98 98),(R Z188 u72 72)⟩,⟨Z1022,Z4280,(R (R Z7763 u34 34) u98 98),Z1022⟩,⟨Z1864,(R (R Z4854 u8 8) u72 72),Z1864,Z1864⟩,⟨Z2662,Z5776,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z548 91),Z3574,(R (R (R Z7178 u34 34) u77 77) u98 98),(R u91 Z548 91)⟩,⟨Z1175,Z4472,Z1175,Z1175⟩,⟨Z2221,Z5082,Z2221,Z2221⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R (R Z6255 u34 34) u77 77) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z3859,(R (R (R Z7358 u34 34) u77 77) u98 98),(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨(R u27 Z1371 27),Z4620,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2359,Z5182,Z2359,Z2359⟩,⟨(R u121 Z2980 121),Z6700,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3266,(R (R (R Z6924 u70 70) u77 77) u104 104),(R u65 Z30 65)⟩,⟨Z921,Z4130,(R (R Z7646 u34 34) u98 98),Z921⟩,⟨Z1614,(R (R Z4787 u8 8) u72 72),Z1614,Z1614⟩,⟨(R Z2562 u34 34),Z5606,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3412,(R Z7022 u70 70),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4324,(R Z7799 u104 104),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z4874 u8 8) u72 72),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2689,(R Z5849 u120 120),Z2689,Z2689⟩⟩,⟨⟨Z590,Z3645,(R Z7230 u104 104),Z590⟩,⟨Z1195,Z4514,Z1195,Z1195⟩,⟨Z2237,Z5101,Z2237,Z2237⟩,⟨Z2874,(R Z6420 u104 104),Z2874,Z2874⟩⟩,⟨⟨Z768,Z3885,(R Z7387 u77 77),Z768⟩,⟨(R u27 Z1398 27),Z4664,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,Z5270,Z2392,Z2392⟩,⟨Z3076,(R (R (R Z6769 u34 34) u77 77) u98 98),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z88,Z3282,(R Z6944 u70 70),Z88⟩,⟨(R u27 Z941 27),Z4164,Z7675,(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4805 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2606,Z5691,Z2606,Z2606⟩⟩,⟨⟨Z478,Z3449,(R Z7053 u77 77),Z478⟩,⟨Z1102,Z4378,Z7826,Z1102⟩,⟨(R Z2138 u34 34),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u101 Z2746 101),(R Z6034 u70 70),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R Z617 u92 92),Z3727,(R Z7267 u104 104),(R Z617 u92 92)⟩,⟨(R Z1224 u8 8),Z4546,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2257,Z5135,Z2257,Z2257⟩,⟨(R u121 Z2931 121),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z796,(R (R Z3998 u8 8) u72 72),(R Z7463 u104 104),Z796⟩,⟨(R (R Z1498 u77 77) u94 94),Z4700,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R Z2434 u103 103),Z5390,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3136 121),(R (R Z6841 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z141,(R Z3311 u120 120),(R (R (R Z6972 u34 34) u70 70) u98 98),Z141⟩,⟨Z999,Z4214,(R (R (R Z7744 u34 34) u98 98) u104 104),Z999⟩,⟨Z1815,(R (R Z4828 u8 8) u72 72),Z1815,Z1815⟩,⟨Z2646,Z5750,Z2646,Z2646⟩⟩,⟨⟨Z501,Z3519,Z7113,Z501⟩,⟨Z1134,Z4434,Z1134,Z1134⟩,⟨Z2170,Z5039,Z2170,Z2170⟩,⟨Z2806,(R Z6084 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z680,Z3787,(R Z7304 u77 77),Z680⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4584,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2273,(R Z5161 u120 120),Z2273,Z2273⟩,⟨(R u57 Z2948 57),(R Z6628 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4030 u8 8) u72 72),(R Z7541 u104 104),(R Z824 u72 72)⟩,⟨(R u30 Z1515 30),(R (R Z4741 u8 8) u72 72),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2452,Z5452,Z2452,Z2452⟩,⟨Z3192,Z6871,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3246,(R Z6911 u70 70),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z905,Z4102,(R Z7608 u104 104),Z905⟩,⟨(R u27 Z1572 27),(R (R Z4767 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2483 u104 104),(R Z5581 u120 120),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R Z192 u72 72),Z3359,(R Z7005 u70 70),(R Z192 u72 72)⟩,⟨Z1031,Z4292,(R (R Z7767 u34 34) u98 98),Z1031⟩,⟨(R Z1868 u98 98),(R (R Z4858 u8 8) u72 72),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2666,(R Z5784 u120 120),Z2666,Z2666⟩⟩,⟨⟨(R u91 Z557 91),Z3598,(R Z7186 u77 77),(R u91 Z557 91)⟩,⟨Z1180,Z4484,Z1180,Z1180⟩,⟨Z2225,Z5086,Z2225,Z2225⟩,⟨Z2862,(R Z6266 u77 77),Z2862,Z2862⟩⟩,⟨⟨Z728,Z3863,(R Z7366 u77 77),Z728⟩,⟨(R u91 Z1384 91),(R Z4634 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,(R Z5188 u120 120),Z2367,Z2367⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3270,(R (R Z6928 u70 70) u77 77),(R u65 Z34 65)⟩,⟨Z925,Z4138,(R (R Z7650 u34 34) u98 98),Z925⟩,⟨Z1626,(R (R Z4792 u8 8) u72 72),Z1626,Z1626⟩,⟨Z2571,Z5637,Z2571,Z2571⟩⟩,⟨⟨Z406,Z3418,(R Z7027 u70 70),Z406⟩,⟨Z1089,Z4332,(R Z7806 u104 104),Z1089⟩,⟨Z2028,(R (R (R Z4885 u8 8) u72 72) u120 120),Z2028,Z2028⟩,⟨(R Z2696 u120 120),(R Z5857 u120 120),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z595,Z3689,Z7236,Z595⟩,⟨Z1199,Z4522,Z1199,Z1199⟩,⟨Z2241,Z5115,Z2241,Z2241⟩,⟨Z2878,Z6432,Z2878,Z2878⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z3974 u8 8) u72 72),Z7418,(R Z773 u77 77)⟩,⟨(R u27 Z1402 27),Z4672,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z5308 u120 120),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3092,(R (R Z6783 u34 34) u98 98),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3288,(R (R Z6951 u70 70) u104 104),(R u1 Z103 1)⟩,⟨(R u91 Z967 91),(R Z4176 u120 120),Z7680,(R u91 Z967 91)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z4811 u8 8) u72 72),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2621,Z5700,Z2621,Z2621⟩⟩,⟨⟨Z483,Z3472,Z7069,Z483⟩,⟨(R u30 Z1106 30),(R Z4408 u120 120),Z7839,(R u30 Z1106 30)⟩,⟨(R Z2143 u34 34),Z4911,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u38 Z2767 38),(R Z6044 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3755,(R Z7271 u104 104),(R (R Z642 u5 5) u45 45)⟩,⟨Z1228,Z4554,Z1228,Z1228⟩,⟨Z2261,Z5146,Z2261,Z2261⟩,⟨(R u121 Z2935 121),(R (R Z6550 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4006 u8 8) u72 72),(R (R Z7491 u34 34) u98 98),(R Z802 u8 8)⟩,⟨(R u30 Z1503 30),(R Z4710 u120 120),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2438,(R Z5404 u120 120),Z2438,Z2438⟩,⟨(R u121 Z3143 121),(R (R Z6847 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3315 u120 120),(R Z6976 u70 70),(R Z163 u8 8)⟩,⟨Z1003,(R Z4238 u120 120),(R (R Z7748 u34 34) u98 98),Z1003⟩,⟨Z1824,(R (R Z4838 u8 8) u72 72),Z1824,Z1824⟩,⟨Z2650,(R Z5757 u120 120),Z2650,Z2650⟩⟩,⟨⟨Z508,Z3525,(R (R (R Z7129 u34 34) u98 98) u104 104),Z508⟩,⟨(R (R Z1146 u70 70) u94 94),Z4446,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2194,Z5063,Z2194,Z2194⟩,⟨Z2824,(R (R Z6130 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z684,Z3820,(R (R Z7324 u77 77) u104 104),Z684⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4592,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R Z5168 u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2952 57),Z6640,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4038 u8 8) u72 72),(R (R Z7568 u34 34) u98 98),(R Z828 u72 72)⟩,⟨(R u30 Z1519 30),(R (R Z4751 u8 8) u72 72),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2456,Z5470,Z2456,Z2456⟩,⟨Z3201,(R (R Z6885 u70 70) u77 77),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R Z6915 u70 70),(R u65 Z22 65)⟩,⟨Z909,Z4112,Z7615,Z909⟩,⟨(R u91 Z1586 91),(R (R Z4775 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),Z5591,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3376,(R (R Z7011 u70 70) u104 104),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1039 u92 92),Z4302,(R Z7772 u104 104),(R Z1039 u92 92)⟩,⟨(R u101 Z1899 101),(R (R Z4862 u8 8) u72 72),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2675,(R Z5798 u120 120),Z2675,Z2675⟩⟩,⟨⟨Z566,Z3603,Z7197,Z566⟩,⟨Z1184,(R Z4498 u120 120),Z1184,Z1184⟩,⟨Z2229,Z5091,Z2229,Z2229⟩,⟨Z2866,(R Z6280 u77 77),Z2866,Z2866⟩⟩,⟨⟨Z735,Z3874,(R (R Z7373 u77 77) u104 104),Z735⟩,⟨(R u91 Z1389 91),Z4642,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2376 u102 102),Z5192,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6744,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3274,(R Z6933 u70 70),(R u1 Z38 1)⟩,⟨Z929,Z4146,(R Z7663 u104 104),Z929⟩,⟨Z1642,(R (R Z4796 u8 8) u72 72),Z1642,Z1642⟩,⟨Z2585,(R Z5649 u120 120),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z424 1),Z3436,(R Z7032 u70 70),(R u1 Z424 1)⟩,⟨Z1094,(R Z4354 u120 120),(R Z7811 u104 104),Z1094⟩,⟨(R u121 Z2093 121),(R (R Z4889 u8 8) u72 72),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2729 101),(R Z5869 u120 120),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z602,Z3694,(R (R Z7251 u34 34) u98 98),Z602⟩,⟨Z1205,Z4530,Z1205,Z1205⟩,⟨Z2248,Z5125,Z2248,Z2248⟩,⟨Z2885,Z6468,Z2885,Z2885⟩⟩,⟨⟨Z778,(R (R Z3982 u8 8) u72 72),(R Z7426 u104 104),Z778⟩,⟨(R u30 Z1449 30),Z4682,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2415,Z5375,Z2415,Z2415⟩,⟨(R Z3101 u92 92),Z6802,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3294,(R Z6956 u70 70),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),Z4184,(R (R Z7735 u34 34) u98 98),(R u91 Z977 91)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z4816 u8 8) u72 72),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2630,Z5724,Z2630,Z2630⟩⟩,⟨⟨Z489,Z3491,(R Z7087 u104 104),Z489⟩,⟨(R u30 Z1110 30),Z4418,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2155,Z5014,Z2155,Z2155⟩,⟨Z2786,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2786,Z2786⟩⟩,⟨⟨Z672,Z3762,Z7287,Z672⟩,⟨(R Z1248 u72 72),Z4564,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2265,Z5151,Z2265,Z2265⟩,⟨(R u121 Z2940 121),(R (R Z6558 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z807,(R (R Z4014 u8 8) u72 72),(R Z7504 u104 104),Z807⟩,⟨(R u30 Z1507 30),(R Z4720 u120 120),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2443,(R Z5412 u120 120),Z2443,Z2443⟩,⟨Z3155,Z6852,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3321,(R Z6980 u70 70),(R Z167 u8 8)⟩,⟨Z1012,Z4250,(R (R Z7754 u34 34) u98 98),Z1012⟩,⟨Z1828,(R (R Z4844 u8 8) u72 72),Z1828,Z1828⟩,⟨Z2654,Z5765,Z2654,Z2654⟩⟩,⟨⟨Z512,Z3547,(R (R Z7135 u34 34) u98 98),Z512⟩,⟨Z1152,(R Z4456 u120 120),Z1152,Z1152⟩,⟨Z2203,Z5070,Z2203,Z2203⟩,⟨(R Z2831 u39 39),(R (R Z6194 u34 34) u98 98),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u30 Z688 30),Z3824,(R Z7338 u77 77),(R u30 Z688 30)⟩,⟨(R u30 Z1325 30),Z4602,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R Z2325 u77 77),(R Z5174 u120 120),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u57 Z2956 57),Z6656,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z842 1),(R (R Z4046 u8 8) u72 72),Z7575,(R u1 Z842 1)⟩,⟨(R u30 Z1524 30),(R (R Z4755 u8 8) u72 72),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2461,(R Z5490 u120 120),Z2461,Z2461⟩,⟨(R Z3208 u94 94),(R (R (R Z6891 u34 34) u70 70) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3262,(R (R Z6919 u70 70) u77 77),(R u65 Z26 65)⟩,⟨Z914,Z4122,Z7629,Z914⟩,⟨(R u91 Z1596 91),(R (R Z4782 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),Z5599,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3385,(R Z7016 u70 70),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1044,Z4312,Z7782,Z1044⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z4866 u8 8) u72 72),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2682,(R Z5843 u120 120),Z2682,Z2682⟩⟩,⟨⟨Z580,Z3619,(R Z7207 u104 104),Z580⟩,⟨Z1189,Z4506,Z1189,Z1189⟩,⟨Z2233,Z5096,Z2233,Z2233⟩,⟨Z2870,Z6328,Z2870,Z2870⟩⟩,⟨⟨Z757,Z3881,(R Z7377 u77 77),Z757⟩,⟨(R (R u91 Z1393 91) u92 92),Z4652,(R (R u91 Z1393 91) u92 92),(R (R u91 Z1393 91) u92 92)⟩,⟨(R Z2381 u102 102),(R Z5243 u120 120),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3069,(R (R Z6754 u34 34) u98 98),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3278,(R Z6940 u70 70),(R u65 Z63 65)⟩,⟨Z933,Z4156,Z7669,Z933⟩,⟨(R (R Z1655 u92 92) u94 94),(R (R Z4800 u8 8) u72 72),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R Z2592 u98 98),(R Z5668 u120 120),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z459,Z3443,(R (R Z7043 u34 34) u98 98),Z459⟩,⟨Z1098,Z4362,(R Z7815 u104 104),Z1098⟩,⟨(R u121 Z2109 121),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u101 Z2738 101),(R (R Z5990 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z612 u92 92),Z3718,(R (R Z7255 u34 34) u98 98),(R Z612 u92 92)⟩,⟨Z1214,(R Z4538 u120 120),Z1214,Z1214⟩,⟨Z2253,Z5129,Z2253,Z2253⟩,⟨(R u57 Z2923 57),(R (R Z6536 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z784,(R (R Z3990 u8 8) u72 72),(R (R Z7446 u34 34) u98 98),Z784⟩,⟨Z1473,Z4690,Z1473,Z1473⟩,⟨(R Z2429 u103 103),Z5379,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u57 Z3106 57),(R (R Z6819 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3302,(R Z6964 u70 70),(R u65 Z127 65)⟩,⟨Z985,Z4196,(R (R Z7740 u34 34) u98 98),Z985⟩,⟨Z1811,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1811,Z1811⟩,⟨Z2641,Z5737,Z2641,Z2641⟩⟩,⟨⟨Z497,Z3509,Z7106,Z497⟩,⟨(R u30 Z1115 30),Z4426,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2165 u98 98),Z5022,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6070 u70 70) u104 104),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z676,Z3776,(R (R Z7299 u77 77) u104 104),Z676⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4574 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2269,Z5155,Z2269,Z2269⟩,⟨(R u121 Z2944 121),Z6582,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z815,(R (R Z4022 u8 8) u72 72),(R (R Z7525 u34 34) u98 98),Z815⟩,⟨(R u30 Z1511 30),Z4728,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2447,Z5438,Z2447,Z2447⟩,⟨(R u30 Z3178 30),(R Z6862 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨Z181,Z3337,(R (R (R Z6995 u34 34) u70 70) u98 98),Z181⟩,⟨Z1016,Z4270,(R (R Z7759 u34 34) u98 98),Z1016⟩,⟨Z1838,(R (R Z4848 u8 8) u72 72),Z1838,Z1838⟩,⟨Z2658,Z5771,Z2658,Z2658⟩⟩,⟨⟨Z534,Z3563,(R Z7149 u104 104),Z534⟩,⟨Z1163,Z4464,Z1163,Z1163⟩,⟨Z2214,Z5076,Z2214,Z2214⟩,⟨Z2850,Z6208,Z2850,Z2850⟩⟩,⟨⟨Z710,Z3830,(R (R (R (R Z7354 u34 34) u77 77) u98 98) u104 104),Z710⟩,⟨(R (R Z1355 u92 92) u94 94),Z4610,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2345,Z5178,Z2345,Z2345⟩,⟨(R u121 Z2976 121),Z6676,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z868 65),Z4078,(R (R Z7593 u34 34) u98 98),(R u65 Z868 65)⟩,⟨(R u27 Z1554 27),(R (R Z4759 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2467,Z5500,Z2467,Z2467⟩,⟨Z3219,(R Z6898 u70 70),Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3240,(R Z6905 u70 70),(R u1 Z9 1)⟩,⟨Z896,Z4094,Z7598,Z896⟩,⟨(R u27 Z1566 27),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2477,(R Z5528 u120 120),Z2477,Z2477⟩⟩,⟨⟨(R Z189 u72 72),Z3353,(R (R (R Z7000 u34 34) u70 70) u98 98),(R Z189 u72 72)⟩,⟨Z1025,Z4282,(R (R Z7764 u34 34) u98 98),Z1025⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R Z4855 u8 8) u72 72) u120 120),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2663,(R Z5779 u120 120),Z2663,Z2663⟩⟩,⟨⟨(R u91 Z550 91),Z3575,(R (R Z7180 u77 77) u104 104),(R u91 Z550 91)⟩,⟨Z1176,Z4474,Z1176,Z1176⟩,⟨Z2222,Z5083,Z2222,Z2222⟩,⟨(R Z2858 u103 103),(R Z6258 u77 77),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z3860,(R (R (R Z7359 u34 34) u77 77) u98 98),(R (R Z723 u70 70) u94 94)⟩,⟨(R u27 Z1374 27),Z4622,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2361,(R Z5183 u120 120),Z2361,Z2361⟩,⟨(R u121 Z2981 121),(R Z6714 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3267,(R (R Z6925 u70 70) u77 77),(R u65 Z31 65)⟩,⟨Z922,Z4132,(R (R Z7647 u34 34) u98 98),Z922⟩,⟨(R u30 Z1620 30),(R (R Z4788 u8 8) u72 72),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2563,Z5615,Z2563,Z2563⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3413,(R Z7023 u70 70),(R (R Z349 u72 72) u103 103)⟩,⟨Z1069,Z4326,(R Z7802 u104 104),Z1069⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z4876 u8 8) u72 72),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2693,Z5851,Z2693,Z2693⟩⟩,⟨⟨Z591,Z3647,Z7232,Z591⟩,⟨Z1196,Z4516,Z1196,Z1196⟩,⟨Z2238,Z5103,Z2238,Z2238⟩,⟨Z2875,Z6421,Z2875,Z2875⟩⟩,⟨⟨Z770,Z3886,(R Z7392 u77 77),Z770⟩,⟨(R u27 Z1399 27),Z4666,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,Z5272,Z2401,Z2401⟩,⟨Z3077,(R Z6770 u77 77),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3283,(R Z6945 u70 70),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),Z4168,Z7676,(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4806 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2613,Z5693,Z2613,Z2613⟩⟩,⟨⟨Z480,Z3469,(R Z7056 u77 77),Z480⟩,⟨(R u30 Z1103 30),Z4396,Z7827,(R u30 Z1103 30)⟩,⟨(R Z2139 u34 34),(R (R Z4901 u8 8) u72 72),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2753,(R Z6035 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z621,Z3750,(R Z7268 u104 104),Z621⟩,⟨(R Z1225 u8 8),Z4548,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2258,Z5136,Z2258,Z2258⟩,⟨(R u121 Z2932 121),(R (R Z6542 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4000 u8 8) u72 72),(R Z7464 u104 104),(R Z798 u8 8)⟩,⟨(R Z1499 u77 77),Z4704,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2435,Z5394,Z2435,Z2435⟩,⟨(R u121 Z3137 121),(R (R Z6842 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z149,(R Z3312 u120 120),(R Z6973 u70 70),Z149⟩,⟨Z1000,Z4222,(R (R (R Z7745 u34 34) u98 98) u104 104),Z1000⟩,⟨(R Z1817 u103 103),(R (R Z4831 u8 8) u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2647,Z5751,Z2647,Z2647⟩⟩,⟨⟨Z504,Z3521,Z7114,Z504⟩,⟨(R (R Z1142 u70 70) u94 94),Z4438,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2175,Z5058,Z2175,Z2175⟩,⟨Z2811,(R Z6088 u70 70),Z2811,Z2811⟩⟩,⟨⟨(R u30 Z681 30),Z3792,(R Z7305 u77 77),(R u30 Z681 30)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4586,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2274,Z5162,Z2274,Z2274⟩,⟨(R u57 Z2949 57),Z6632,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4032 u8 8) u72 72),(R Z7543 u104 104),(R Z825 u72 72)⟩,⟨(R u30 Z1516 30),(R (R Z4742 u8 8) u72 72),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2453,Z5462,Z2453,Z2453⟩,⟨Z3195,Z6874,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3247,(R Z6912 u70 70),(R u65 Z19 65)⟩,⟨Z906,(R Z4106 u120 120),(R Z7610 u104 104),Z906⟩,⟨(R u91 Z1580 91),(R (R Z4770 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2486 u104 104),(R Z5583 u120 120),(R Z2486 u104 104),(R Z2486 u104 104)⟩⟩,⟨⟨(R Z193 u72 72),Z3372,(R Z7008 u70 70),(R Z193 u72 72)⟩,⟨Z1034,Z4296,(R (R Z7768 u34 34) u98 98),Z1034⟩,⟨(R Z1869 u104 104),(R (R Z4859 u8 8) u72 72),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2667,(R Z5785 u120 120),Z2667,Z2667⟩⟩,⟨⟨(R u91 Z558 91),Z3599,(R (R Z7192 u34 34) u98 98),(R u91 Z558 91)⟩,⟨Z1181,Z4486,Z1181,Z1181⟩,⟨Z2226,Z5088,Z2226,Z2226⟩,⟨Z2863,(R Z6268 u77 77),Z2863,Z2863⟩⟩,⟨⟨Z731,Z3864,(R (R Z7370 u77 77) u104 104),Z731⟩,⟨(R u91 Z1385 91),(R Z4636 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,(R Z5189 u120 120),Z2368,Z2368⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6725 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3271,(R (R Z6929 u70 70) u77 77),Z35⟩,⟨Z926,Z4140,(R (R Z7651 u34 34) u98 98),Z926⟩,⟨Z1631,(R (R Z4793 u8 8) u72 72),Z1631,Z1631⟩,⟨Z2574,(R Z5639 u120 120),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z408 1),Z3425,(R Z7028 u70 70),(R u1 Z408 1)⟩,⟨Z1091,Z4342,(R Z7807 u104 104),Z1091⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R Z4886 u8 8) u72 72),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2697,(R Z5858 u120 120),Z2697,Z2697⟩⟩,⟨⟨Z596,Z3690,(R (R Z7248 u34 34) u98 98),Z596⟩,⟨Z1200,Z4524,Z1200,Z1200⟩,⟨Z2242,Z5116,Z2242,Z2242⟩,⟨Z2879,Z6436,Z2879,Z2879⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z3976 u8 8) u72 72),Z7419,(R Z774 u77 77)⟩,⟨(R u27 Z1403 27),Z4676,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2407 u39 39),(R Z5309 u120 120),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3095,Z6789,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3289,(R Z6953 u70 70),(R u1 Z104 1)⟩,⟨(R u91 Z970 91),Z4178,Z7683,(R u91 Z970 91)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z4812 u8 8) u72 72),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2623,(R Z5704 u120 120),Z2623,Z2623⟩⟩,⟨⟨Z484,Z3475,(R (R Z7072 u34 34) u98 98),Z484⟩,⟨Z1107,Z4410,Z7843,Z1107⟩,⟨Z2144,Z4981,Z2144,Z2144⟩,⟨Z2768,(R Z6054 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3756,Z7279,(R (R Z643 u5 5) u45 45)⟩,⟨Z1229,Z4556,Z1229,Z1229⟩,⟨Z2262,Z5148,Z2262,Z2262⟩,⟨(R u121 Z2937 121),(R (R Z6552 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4008 u8 8) u72 72),(R Z7493 u104 104),(R Z803 u8 8)⟩,⟨(R u30 Z1504 30),(R Z4712 u120 120),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2440,Z5405,Z2440,Z2440⟩,⟨(R u121 Z3144 121),(R Z6848 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3316 u120 120),(R Z6977 u70 70),(R Z164 u8 8)⟩,⟨Z1005,(R Z4240 u120 120),(R (R Z7749 u34 34) u98 98),Z1005⟩,⟨Z1825,(R (R Z4839 u8 8) u72 72),Z1825,Z1825⟩,⟨Z2651,Z5761,Z2651,Z2651⟩⟩,⟨⟨Z509,Z3539,(R (R Z7132 u34 34) u98 98),Z509⟩,⟨(R (R Z1147 u70 70) u94 94),Z4448,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2197,Z5065,Z2197,Z2197⟩,⟨(R (R Z2827 u39 39) u53 53),Z6141,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R u30 Z685 30),Z3821,(R (R (R Z7333 u34 34) u77 77) u98 98),(R u30 Z685 30)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4594,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z5169,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),Z6642,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4040 u8 8) u72 72),(R Z7570 u104 104),(R Z829 u72 72)⟩,⟨(R u30 Z1520 30),(R (R Z4752 u8 8) u72 72),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2458,Z5481,Z2458,Z2458⟩,⟨Z3205,(R Z6886 u70 70),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3258,(R Z6916 u70 70),(R u65 Z23 65)⟩,⟨Z910,Z4114,Z7617,Z910⟩,⟨(R u91 Z1590 91),(R (R Z4776 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),Z5592,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z300,Z3378,(R (R Z7012 u70 70) u104 104),Z300⟩,⟨(R Z1040 u92 92),Z4304,(R Z7773 u104 104),(R Z1040 u92 92)⟩,⟨(R u101 Z1901 101),(R (R Z4863 u8 8) u72 72),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2676,Z5799,Z2676,Z2676⟩⟩,⟨⟨Z570,Z3613,Z7198,Z570⟩,⟨Z1186,(R Z4500 u120 120),Z1186,Z1186⟩,⟨Z2230,Z5092,Z2230,Z2230⟩,⟨Z2867,(R (R Z6312 u34 34) u98 98),Z2867,Z2867⟩⟩,⟨⟨Z737,Z3875,(R (R Z7374 u77 77) u104 104),Z737⟩,⟨(R u91 Z1390 91),Z4644,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2377 u102 102),Z5214,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6748 u77 77),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3275,(R Z6934 u70 70),(R u1 Z40 1)⟩,⟨Z930,Z4150,(R Z7664 u104 104),Z930⟩,⟨Z1652,(R (R Z4797 u8 8) u72 72),Z1652,Z1652⟩,⟨(R Z2588 u98 98),Z5656,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u65 Z434 65),Z3437,(R Z7033 u70 70),(R u65 Z434 65)⟩,⟨Z1095,(R Z4356 u120 120),(R Z7812 u104 104),Z1095⟩,⟨(R u121 Z2096 121),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2732 101),(R Z5870 u120 120),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z604,Z3696,(R (R Z7252 u34 34) u98 98),Z604⟩,⟨Z1206,Z4532,Z1206,Z1206⟩,⟨Z2250,Z5126,Z2250,Z2250⟩,⟨(R u57 Z2915 57),Z6472,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z780,(R (R Z3984 u8 8) u72 72),Z7430,Z780⟩,⟨(R u30 Z1450 30),Z4684,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2418,Z5376,Z2418,Z2418⟩,⟨(R Z3102 u92 92),Z6806,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3296,(R Z6959 u70 70),(R u65 Z118 65)⟩,⟨(R u91 Z979 91),Z4186,(R (R Z7736 u34 34) u98 98),(R u91 Z979 91)⟩,⟨Z1799,(R (R Z4817 u8 8) u72 72),Z1799,Z1799⟩,⟨Z2632,(R Z5734 u120 120),Z2632,Z2632⟩⟩,⟨⟨Z491,Z3493,(R (R Z7097 u34 34) u98 98),Z491⟩,⟨Z1111,Z4420,Z1111,Z1111⟩,⟨Z2156,(R Z5017 u120 120),Z2156,Z2156⟩,⟨Z2788,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2788,Z2788⟩⟩,⟨⟨Z673,Z3763,(R Z7294 u77 77),Z673⟩,⟨(R Z1249 u120 120),Z4566,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2266,Z5152,Z2266,Z2266⟩,⟨(R u121 Z2941 121),(R (R Z6561 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z809,(R (R Z4016 u8 8) u72 72),Z7509,Z809⟩,⟨(R u30 Z1508 30),Z4722,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2444,(R Z5427 u120 120),Z2444,Z2444⟩,⟨Z3158,(R Z6856 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z175,Z3326,(R (R (R Z6992 u34 34) u70 70) u98 98),Z175⟩,⟨Z1013,Z4260,(R (R Z7755 u34 34) u98 98),Z1013⟩,⟨Z1835,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1835,Z1835⟩,⟨Z2655,Z5768,Z2655,Z2655⟩⟩,⟨⟨(R u27 Z518 27),Z3548,Z7141,(R u27 Z518 27)⟩,⟨Z1155,Z4458,Z1155,Z1155⟩,⟨Z2205,Z5071,Z2205,Z2205⟩,⟨(R (R Z2832 u39 39) u53 53),Z6198,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z689,Z3825,(R Z7339 u77 77),Z689⟩,⟨Z1331,Z4604,Z1331,Z1331⟩,⟨Z2329,Z5175,Z2329,Z2329⟩,⟨(R u121 Z2973 121),Z6660,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4048 u8 8) u72 72),(R (R Z7588 u34 34) u98 98),(R u65 Z859 65)⟩,⟨(R u30 Z1525 30),(R (R Z4756 u8 8) u72 72),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2462,Z5493,Z2462,Z2462⟩,⟨(R Z3209 u94 94),(R (R Z6893 u70 70) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3263,(R (R Z6920 u70 70) u77 77),(R u65 Z27 65)⟩,⟨Z916,Z4124,(R (R Z7643 u34 34) u98 98),Z916⟩,⟨(R u91 Z1597 91),(R (R Z4783 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,Z5601,Z2537,Z2537⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3386,(R Z7017 u70 70),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1063 u5 5),Z4318,Z7787,(R Z1063 u5 5)⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z4867 u8 8) u72 72),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2683,Z5845,Z2683,Z2683⟩⟩,⟨⟨Z583,Z3620,Z7209,Z583⟩,⟨Z1190,Z4508,Z1190,Z1190⟩,⟨Z2234,(R Z5098 u120 120),Z2234,Z2234⟩,⟨Z2871,(R (R Z6362 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨Z758,Z3882,(R Z7378 u77 77),Z758⟩,⟨(R u27 Z1395 27),(R Z4658 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,(R Z5254 u120 120),Z2382,Z2382⟩,⟨Z3073,(R Z6756 u104 104),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3279,(R Z6941 u70 70),(R u65 Z64 65)⟩,⟨Z934,Z4158,Z7671,Z934⟩,⟨(R Z1657 u92 92),(R (R Z4801 u8 8) u72 72),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2593 u98 98),Z5670,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z471,Z3445,(R Z7045 u104 104),Z471⟩,⟨Z1099,Z4364,(R Z7817 u104 104),Z1099⟩,⟨Z2112,(R (R Z4895 u8 8) u72 72),Z2112,Z2112⟩,⟨(R u101 Z2740 101),(R Z5998 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z614 u92 92),Z3719,(R Z7257 u104 104),(R Z614 u92 92)⟩,⟨Z1216,(R Z4540 u120 120),Z1216,Z1216⟩,⟨Z2254,Z5131,Z2254,Z2254⟩,⟨(R u57 Z2924 57),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z787,(R (R Z3992 u8 8) u72 72),(R (R Z7448 u34 34) u98 98),Z787⟩,⟨(R (R Z1494 u77 77) u94 94),Z4692,(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨(R Z2430 u103 103),Z5382,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u57 Z3112 57),Z6825,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3303,(R Z6965 u70 70),(R u65 Z129 65)⟩,⟨Z989,Z4202,(R (R (R Z7741 u34 34) u98 98) u104 104),Z989⟩,⟨(R Z1812 u103 103),(R (R Z4824 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2642,(R Z5747 u120 120),Z2642,Z2642⟩⟩,⟨⟨Z498,Z3510,(R (R Z7108 u34 34) u98 98),Z498⟩,⟨Z1122,Z4428,Z1122,Z1122⟩,⟨(R Z2167 u98 98),Z5026,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6076 u70 70),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u30 Z677 30),Z3780,(R Z7301 u77 77),(R u30 Z677 30)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4576 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2270,Z5156,Z2270,Z2270⟩,⟨(R u121 Z2945 121),(R Z6610 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z816,(R (R Z4024 u8 8) u72 72),(R (R Z7527 u34 34) u98 98),Z816⟩,⟨(R u30 Z1512 30),Z4730,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2449,Z5441,Z2449,Z2449⟩,⟨Z3179,Z6865,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z182,Z3339,(R (R (R Z6996 u34 34) u70 70) u98 98),Z182⟩,⟨Z1018,Z4272,(R (R Z7760 u34 34) u98 98),Z1018⟩,⟨Z1852,(R (R Z4849 u8 8) u72 72),Z1852,Z1852⟩,⟨Z2659,Z5773,Z2659,Z2659⟩⟩,⟨⟨(R u91 Z541 91),Z3564,Z7167,(R u91 Z541 91)⟩,⟨Z1164,Z4466,Z1164,Z1164⟩,⟨Z2217,Z5078,Z2217,Z2217⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z6244 u77 77),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z3835,(R (R (R Z7355 u34 34) u77 77) u98 98),(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R (R Z1356 u92 92) u94 94),Z4614,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2348,(R Z5179 u120 120),Z2348,Z2348⟩,⟨(R u121 Z2977 121),Z6684,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z875 65),Z4082,(R (R Z7594 u34 34) u98 98),(R u65 Z875 65)⟩,⟨(R u27 Z1558 27),(R (R Z4760 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2468,(R Z5503 u120 120),Z2468,Z2468⟩,⟨Z3233,(R Z6900 u70 70),Z3233,Z3233⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39762 ok39762)
