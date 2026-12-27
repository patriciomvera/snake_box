import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s27905 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 954868683783176256) (lf 155655) (lf 155655)) (node (lf 1523884) (lf 9298240002412830916708) (lf 1523884) (lf 1523884)) (node (lf 122609976533143) (lf 8560289137286418513952) (lf 122609976533143) (lf 122609976533143)) (lf 16980549813)) (node (node (lf 114910844559497) (lf 954873082366558232) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337380) (lf 999902477677985843) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17114587295) (lf 8560289146082511536176) (lf 17114587295) (lf 17114587295)) (lf 70927023841401)) (node (node (lf 51131384569883) (lf 9150611967044938924060) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 8707601867903835865096) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1892455) (lf 3277089)) (node (node (lf 8264866511433774596240) (lf 8265006135112823734324) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15369674885) (lf 7674692296060883664922) (lf 15369674885) (lf 15369674885)) (lf 17114734823) (lf 3178861))) (node (node (node (lf 1543577607) (lf 1008923973939626070) (lf 1543577607) (lf 1543577607)) (node (lf 15906250925) (lf 999897532694511624) (lf 15906250925) (lf 15906250925)) (node (lf 1549291054145634328) (lf 8117414159328276348964) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141303956185273)) (node (node (lf 2080579607) (lf 8855473066865280729112) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 1112510068198965328) (lf 1564823) (lf 1564823)) (node (lf 6510321697) (lf 9445669817824467091516) (lf 6510321697) (lf 6510321697)) (lf 70926621089889)) (node (node (lf 120957017759898) (lf 900818892795314216) (lf 120957017759898) (lf 120957017759898)) (node (lf 4362592315) (lf 8117459179931387346952) (lf 4362592315) (lf 4362592315)) (lf 66527500754985) (lf 3408183)) (node (node (lf 10773348923201055662114) (lf 8486511185782886891584) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 126458200121478) (lf 9445669799132769419290) (lf 126458200121478) (lf 126458200121478)) (lf 70926083956785) (lf 3219847))) (node (node (node (lf 145138219417609) (lf 7084252369413516525592) (lf 145138219417609) (lf 145138219417609)) (node (lf 35737416622125) (lf 1044933530176258074) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725718556701) (lf 8191345250811324891172) (lf 68725718556701) (lf 68725718556701)) (lf 70926889558109)) (node (node (lf 204809) (lf 6641602571436743295004) (lf 204809) (lf 204809)) (node (lf 12953526441) (lf 1062971565836959838) (lf 12953526441) (lf 12953526441)) (node (lf 141302345375905) (lf 8191345269503022563398) (lf 141302345375905) (lf 141302345375905)) (lf 9482770504547611443392)) (node (node (lf 14966579351) (lf 9150593959243499175976) (lf 14966579351) (lf 14966579351)) (node (lf 35738222010417) (lf 9445732839631948070920) (lf 35738222010417) (lf 35738222010417)) (lf 136904835915945) (lf 3547567)) (node (node (lf 15503515811) (lf 1117010368754810966) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 8560027928508030550048) (lf 6375989319) (lf 6375989319)) (lf 141303419347121) (lf 864774701003046936))) (node (node (node (lf 17985536028) (lf 7822176175558769311768) (lf 17985536028) (lf 17985536028)) (node (lf 864788446778294416) (lf 1112516662316040228) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1826911) (lf 9445579739234849751088) (lf 1826911) (lf 1826911)) (lf 139104664395965)) (node (node (lf 1270046982769172498) (lf 8265006121918684200988) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 35738222026805) (lf 6493974564656153624584) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418583777378) (lf 9445732879214366670928) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260685)) (node (node (lf 88521357631633) (lf 1080973873275338796) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197728433) (lf 7305649328194964455450) (lf 141300197728433) (lf 141300197728433)) (lf 68726792478821) (lf 3195229)) (node (node (lf 128104984289445) (lf 8855446079352376918102) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430150867) (lf 9445579730438756728864) (lf 14430150867) (lf 14430150867)) (lf 2056371) (lf 1134992877669023772)))) (node (node (node (node (lf 1161964990027153414) (lf 1116998270368809024) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 33538393350181) (lf 9372081028500401651824) (lf 33538393350181) (lf 33538393350181)) (node (lf 1108007568553853078) (lf 9445777888822361391136) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 991351)) (node (node (lf 221203) (lf 1117002668952191000) (lf 221203) (lf 221203)) (node (lf 1098981675520925874) (lf 1153024870713393212) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510338141) (lf 9445777897618454413360) (lf 6510338141) (lf 6510338141)) (lf 70927023808625)) (node (node (lf 4093911069) (lf 9372062967922403770396) (lf 4093911069) (lf 4093911069)) (node (lf 103916399665325) (lf 8117360100739585015816) (lf 103916399665325) (lf 103916399665325)) (lf 128108608643271) (lf 3227941)) (node (node (lf 8265006124671490523280) (lf 9150666023434607001652) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125358554284164) (lf 8707709964190497603610) (lf 125358554284164) (lf 125358554284164)) (lf 2081008) (lf 3285391))) (node (node (node (lf 10134560903) (lf 1117015862554853472) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 1153057303420731400) (lf 103915728511141) (lf 103915728511141)) (node (lf 1827037) (lf 9445579732637779984420) (lf 1827037) (lf 1827037)) (lf 1121531563521933496)) (node (node (lf 10671562903) (lf 7084261378811794538524) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 1044949474772582480) (lf 2023575) (lf 2023575)) (node (lf 8657838161) (lf 9445723861019995635772) (lf 8657838161) (lf 8657838161)) (lf 141304359002361)) (node (node (lf 1302559) (lf 1008916278968844328) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9445624753240890982408) (lf 4228341791) (lf 4228341791)) (lf 66528037642281) (lf 3391803)) (node (node (lf 99517413531813) (lf 9371954901322555981888) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 9445723842328297963546) (lf 128107132035271) (lf 128107132035271)) (lf 16175177937) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 8264843990133075312664) (lf 92919001391241) (lf 92919001391241)) (node (lf 62126769446959) (lf 1112485875721568288) (lf 62126769446959) (lf 62126769446959)) (node (lf 1567320846287667228) (lf 8560289139485441769508) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 68727329366109)) (node (node (lf 88520954929289) (lf 8412490002516081475612) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622825) (lf 5903651732698609958920) (lf 16711622825) (lf 16711622825)) (node (lf 9445746397716005126304) (lf 8560289158177139441734) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227907)) (node (node (lf 18144022470681) (lf 8855473075661373751336) (lf 18144022470681) (lf 18144022470681)) (node (lf 35737953509409) (lf 6051252716781923729434) (lf 35737953509409) (lf 35737953509409)) (lf 136905372803273) (lf 3260743)) (node (node (lf 26940786663433) (lf 1035953272043389028) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513271053890756686) (lf 7305703374689027883040) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 132506789224625) (lf 1008889889079164952))) (node (node (node (lf 10604380294) (lf 8486258962213521129496) (lf 10604380294) (lf 10604380294)) (node (lf 1080969475564830864) (lf 1112503468981616688) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 53332689936415) (lf 8560181059691454447664) (lf 53332689936415) (lf 53332689936415)) (lf 9445872513899808129212)) (node (node (lf 102815008776339) (lf 9371810766343270563868) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064438813) (lf 8117288043145546956808) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108474425509) (lf 8560289170271767347292) (lf 128108474425509) (lf 128108474425509)) (lf 3227925)) (node (node (lf 123705863954585) (lf 8855446056262632734764) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695649) (lf 8560027925209495666714) (lf 141300197695649) (lf 141300197695649)) (lf 13429788193594314407980) (lf 3162463)) (node (node (lf 128105521225897) (lf 9150666042126304673878) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430134419) (lf 8560181050895361425440) (lf 14430134419) (lf 14430134419)) (lf 2007157) (lf 963862688898400296)))) (node (node (node (node (lf 1204359) (lf 126457260146790) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 806232303356608520) (lf 59927477755949) (lf 59927477755949)) (node (lf 8120967255) (lf 7674638258362913259556) (lf 8120967255) (lf 8120967255)) (lf 2040055)) (node (node (lf 1946361875) (lf 8265105198911463276568) (lf 1946361875) (lf 1946361875)) (node (lf 1515699) (lf 1112510067527876678) (lf 1515699) (lf 1515699)) (node (lf 6510338129) (lf 8191246184813662093372) (lf 6510338129) (lf 6510338129)) (lf 70927023743041)) (node (node (lf 761885) (lf 8855211861385427648542) (lf 761885) (lf 761885)) (node (lf 139101174472885) (lf 9445525674049088651272) (lf 139101174472885) (lf 139101174472885)) (lf 15503777959) (lf 3440943)) (node (node (lf 1351843) (lf 9298167921729048674362) (lf 1351843) (lf 1351843)) (node (lf 12027664488512300269574) (lf 8191246166121964421146) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129722695761) (lf 3359091))) (node (node (node (lf 1368199) (lf 1144046256412147824) (lf 1368199) (lf 1368199)) (node (lf 1062952877965025444) (lf 1112485875318915098) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1827027) (lf 8560181053094384680996) (lf 1827027) (lf 1827027)) (lf 17114833147)) (node (node (lf 14429642899) (lf 7084306414808068325404) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 1062963869255565392) (lf 8120639541) (lf 8120639541)) (node (lf 123710025212113) (lf 8707908141265799938108) (lf 123710025212113) (lf 123710025212113)) (lf 141304358969585)) (node (node (lf 10805829787) (lf 1117002670025932840) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 8707800026287440527368) (lf 12953575583) (lf 12953575583)) (lf 13282196226605860028456) (lf 3195197)) (node (node (lf 8412526040113757855906) (lf 9150666030031676768320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399305) (lf 8707908122574102265882) (lf 14027399305) (lf 14027399305)) (lf 16175145137) (lf 85771571191836))) (node (node (node (lf 6198790635083801870468) (lf 9297861658262689251352) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11215908654132681343016) (lf 1153057305031344160) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101304989) (lf 9445777891021384646692) (lf 15101304989) (lf 15101304989)) (lf 139105067180253)) (node (node (lf 101165338640520) (lf 864776894657445916) (lf 101165338640520) (lf 101165338640520)) (node (lf 11585104751533025091634) (lf 7305604282303086018568) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6913024035) (lf 9445777909713082318918) (lf 6913024035) (lf 6913024035)) (lf 3211529)) (node (node (lf 53328528793625) (lf 7084360466799689891884) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228420168508112928) (lf 7674566195271317061658) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 9150666052579048063144) (lf 3211601)) (node (node (lf 57727112224777) (lf 1117019164847833190) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085524113) (lf 8560081971703559094304) (lf 123709085524113) (lf 123709085524113)) (lf 2056437) (lf 774704907478728732))) (node (node (node (lf 10805715081) (lf 7895981166252251250712) (lf 10805715081) (lf 10805715081)) (node (lf 417827) (lf 1112518862144634928) (lf 417827) (lf 417827)) (node (lf 12913288357932668993566) (lf 8191291214212866113584) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 14093889002893577470046)) (node (node (lf 2214830107) (lf 8265105201110486532124) (lf 2214830107) (lf 2214830107)) (node (lf 68723839311925) (lf 9445453616455050592264) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081112293) (lf 9445777921807710224476) (lf 134706081112293) (lf 134706081112293)) (lf 3195163)) (node (node (lf 106113677893785) (lf 1008911876090232878) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595545760) (lf 7305703371390492999706) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507057823917) (lf 3318163)) (node (node (lf 8560118009301034123428) (lf 9298240000213807661152) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7852499029) (lf 8191291205416773091360) (lf 7852499029) (lf 7852499029)) (lf 8389566517) (lf 864785696119324716)))) (node (node (node (node (lf 11074084997) (lf 139651399680126) (lf 11074084997) (lf 11074084997)) (node (lf 7315234853) (lf 936847137911209992) (lf 7315234853) (lf 7315234853)) (node (lf 6510256153) (lf 8707655926492527198244) (lf 6510256153) (lf 6510256153)) (lf 2039929)) (node (node (lf 1243022086335823890) (lf 9298167903037351002136) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 2023609) (lf 1112518863621029958) (lf 2023609) (lf 2023609)) (node (lf 53332689952801) (lf 8117504244514963456060) (lf 53332689952801) (lf 53332689952801)) (lf 70926889590849)) (node (node (lf 121506840682651) (lf 9298023791147809767454) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100905906333) (lf 8191201120230085984264) (lf 139100905906333) (lf 139100905906333)) (lf 66527500755045) (lf 3309873)) (node (node (lf 1351717) (lf 1080973874617516096) (lf 1351717) (lf 1351717)) (node (lf 126458200129735) (lf 8117504225823265783834) (lf 126458200129735) (lf 126458200129735)) (lf 62129722499121) (lf 3408249))) (node (node (node (lf 1122313) (lf 5829873772398985314328) (lf 1122313) (lf 1122313)) (node (lf 1360121175547961382) (lf 1112503467505221658) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 2056347) (lf 8191291207615796346916) (lf 2056347) (lf 2056347)) (lf 17114816699)) (node (node (lf 1253401) (lf 8412471988117571960860) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1112518865097424988) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490593) (lf 8191291226307494019142) (lf 141302345490593) (lf 141302345490593)) (lf 141303956250817)) (node (node (lf 14966595743) (lf 8265105207707556298792) (lf 14966595743) (lf 14966595743)) (node (lf 17114325151) (lf 8707854069482969071624) (lf 17114325151) (lf 17114325151)) (lf 128108608659625) (lf 3375425)) (node (node (lf 8412526040113757855876) (lf 9372062987713613070400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876623) (lf 7305649331493499338784) (lf 876623) (lf 876623)) (lf 141303419347177) (lf 774702708455473176))) (node (node (node (lf 7379454317793767399558) (lf 756688303369289752) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390276241) (lf 936838890433151012) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709890928797) (lf 8117414165925346115632) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653501)) (node (node (lf 10404224882845128286226) (lf 8855247889082935050268) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16845873339) (lf 8559982879317617229832) (lf 16845873339) (lf 16845873339)) (node (lf 1876069) (lf 8707854109065387671632) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 10625612834976808796184) (lf 8265006130714777223212) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744817) (lf 8707583863400931000346) (lf 141300197744817) (lf 141300197744817)) (lf 7315742819) (lf 3342673)) (node (node (lf 97318121824393) (lf 8265105231896812109908) (lf 97318121824393) (lf 97318121824393)) (node (lf 123159329702032) (lf 7674692299359418548256) (lf 123159329702032) (lf 123159329702032)) (lf 2056439) (lf 1008892088102420508))) (node (node (node (lf 14027071633) (lf 8264952076524132401176) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 936852081955274803) (lf 1466515) (lf 1466515)) (node (lf 15101321375) (lf 8191345257408394657840) (lf 15101321375) (lf 15101321375)) (lf 17249067199)) (node (node (lf 237595) (lf 9150593952646429409308) (lf 237595) (lf 237595)) (node (lf 33538661785629) (lf 7674584199774221926408) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443613413) (lf 9445795942803289505896) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 106113677861009) (lf 1117015860944044078) (lf 106113677861009) (lf 106113677861009)) (node (lf 581699) (lf 8560081968405024210970) (lf 581699) (lf 581699)) (lf 1135039063399366828) (lf 3408231)) (node (node (lf 8560118009301034107016) (lf 9372081019704308629600) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 134155184283858) (lf 8191345248612301635616) (lf 134155184283858) (lf 134155184283858)) (lf 16712114389) (lf 1080958478233501740))))) (node (node (node (node (node (lf 286727) (lf 963875883037933632) (lf 286727) (lf 286727)) (node (lf 12483657890) (lf 9150666050922397696102) (lf 12483657890) (lf 12483657890)) (node (lf 1108007568553951430) (lf 8707863089876363362336) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16443547861)) (node (node (lf 114910844690577) (lf 963880281621315608) (lf 114910844690577) (lf 114910844690577)) (node (lf 103916265447589) (lf 999902483382517820) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699579551) (lf 8707863098672456384560) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841393)) (node (node (lf 270365) (lf 9150666010240467468316) (lf 270365) (lf 270365)) (node (lf 95509714816837451367415836) (lf 6936768480020026228744) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 13208400238713586335782) (lf 3326241)) (node (node (lf 8265006124671624773784) (lf 9298023803242437673012) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15302557896) (lf 8117414153830718210074) (lf 15302557896) (lf 15302557896)) (lf 17047617766) (lf 3195245))) (node (node (node (lf 2617319431) (lf 1080981567977685078) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 1044933528968298504) (lf 12684992677) (lf 12684992677)) (node (lf 12691900407449786155032) (lf 8191201135623248773156) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 1153058410315284712)) (node (node (lf 2080563219) (lf 9150620972045170425880) (lf 2080563219) (lf 2080563219)) (node (lf 2023615) (lf 999913478498795600) (lf 2023615) (lf 2023615)) (node (lf 70925010313297) (lf 8191345264005464424508) (lf 70925010313297) (lf 70925010313297)) (lf 70926621089857)) (node (node (lf 990895282853224602) (lf 900825489865179176) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362592303) (lf 8191246156226359771144) (lf 4362592303) (lf 4362592303)) (lf 66528037642341) (lf 3424567)) (node (node (lf 10773348927599370608674) (lf 8855446067257749012544) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14027399367) (lf 8191345245313766752282) (lf 14027399367) (lf 14027399367)) (lf 13577380161131920359472) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 900805697581842456) (lf 110511187370119) (lf 110511187370119)) (node (lf 62125695688749) (lf 1112516661644951578) (lf 62125695688749) (lf 62125695688749)) (node (lf 1567320846489067604) (lf 8560280132286187012132) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 70926889492573)) (node (node (lf 2214797321) (lf 6862963500321660567580) (lf 2214797321) (lf 2214797321)) (node (lf 12953526425) (lf 1112518865902731368) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564942032) (lf 8560280150977884684358) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9482761497348356702400)) (node (node (lf 14966841503) (lf 8486529186987256873000) (lf 14966841503) (lf 14966841503)) (node (lf 35738221944865) (lf 8707908112678497615880) (lf 35738221944865) (lf 35738221944865)) (lf 136905372803301) (lf 3162439)) (node (node (lf 1035920284480454790) (lf 1026943873765376096) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 8707601881097975398432) (lf 1712209) (lf 1712209)) (lf 132507057660081) (lf 109961364504600))) (node (node (node (lf 17985536028) (lf 7895963151853741735960) (lf 17985536028) (lf 17985536028)) (node (lf 1080969475564863656) (lf 1112497971423395888) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332690001999) (lf 7674737344151785357360) (lf 53332690001999) (lf 53332690001999)) (lf 139104127525053)) (node (node (lf 102815008792731) (lf 8855301932278463594524) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 6936696422425988169736) (lf 68723839311931) (lf 68723839311931)) (node (lf 107598678076773038304280612) (lf 8707908152260916215888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293453)) (node (node (lf 123705863954589) (lf 7896161321232462676012) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197728417) (lf 7674584209669826576410) (lf 141300197728417) (lf 141300197728417)) (lf 68727060930661) (lf 3244381)) (node (node (lf 101716168319113) (lf 9150593984532266614870) (lf 101716168319113) (lf 101716168319113)) (node (lf 1745107) (lf 7674737335355692335136) (lf 1745107) (lf 1745107)) (lf 1859795) (lf 774711504548495400)))) (node (node (node (node (lf 1106053) (lf 1135012668878323776) (lf 1106053) (lf 1106053)) (node (lf 3288703013) (lf 9372081032898448162936) (lf 3288703013) (lf 3288703013)) (node (lf 6510272597) (lf 9445795903220870905888) (lf 6510272597) (lf 6510272597)) (lf 1040503)) (node (node (lf 1812127763) (lf 7896161310237346398232) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319140) (lf 1153057306910392380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690051153) (lf 9445795912016963928112) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808609)) (node (node (lf 6241394717) (lf 9372080982320913285148) (lf 6241394717) (lf 6241394717)) (node (lf 139100906021045) (lf 8191147077034557440008) (lf 139100906021045) (lf 139100906021045)) (lf 15638257863) (lf 3260709)) (node (node (lf 1335331) (lf 9298239976024551850036) (lf 1335331) (lf 1335331)) (node (lf 15302557828) (lf 9445579727140221845530) (lf 15302557828) (lf 15302557828)) (lf 2080998) (lf 3375473))) (node (node (node (lf 11208302727) (lf 1135030261064368224) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 806232304564568090) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810643) (lf 7674737337554715590692) (lf 1810643) (lf 1810643)) (lf 1153058410315186360)) (node (node (lf 10268893319) (lf 8264852999531353325596) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 1044949470746050640) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510223393) (lf 8560289152679581302844) (lf 6510223393) (lf 6510223393)) (lf 141304359002353)) (node (node (lf 52229017165851) (lf 1026930677478359080) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228243487) (lf 8117504215927661133832) (lf 4228243487) (lf 4228243487)) (lf 13282196226605860044900) (lf 3440955)) (node (node (lf 95119098552453) (lf 8855464081656258527296) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 8560289133987883630618) (lf 114912455614601) (lf 114912455614601)) (lf 16175177905) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 8412417942723020161048) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605737) (lf 1112497970349654048) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492374438441811996) (lf 8707863092075386617892) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68726792364093)) (node (node (lf 101715631349897) (lf 8855211860285916020764) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 6051225685288554807304) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564843680) (lf 8707863110767084290118) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3318163)) (node (node (lf 35736342749213) (lf 9150620980841263448104) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862469153) (lf 6493974574551758274586) (lf 70922862469153) (lf 70922862469153)) (lf 136905372803241) (lf 3342663)) (node (node (lf 57727649128487) (lf 1080989268317175908) (lf 57727649128487) (lf 57727649128487)) (node (lf 1513271053890756686) (lf 7674638256163890004000) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 141303419117745) (lf 1080947483117223960))) (node (node (node (lf 1179782) (lf 8855193843688383250456) (lf 1179782) (lf 1179782)) (node (lf 8855301943827363070096) (lf 1112510066051481648) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 52232641437727) (lf 8707755012281399296048) (lf 52232641437727) (lf 52232641437727)) (lf 9335178535360133824700)) (node (node (lf 12550660251) (lf 1008916278163537948) (lf 12550660251) (lf 12550660251)) (node (lf 68723570860077) (lf 8191075019440519381000) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676963) (lf 8707863122861712195676) (lf 15906676963) (lf 15906676963)) (lf 3277077)) (node (node (lf 106113677910161) (lf 9150593961442522431532) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197630113) (lf 8707601877799440515098) (lf 141300197630113) (lf 141300197630113)) (lf 13429788191944845590572) (lf 3211615)) (node (node (lf 128104984289417) (lf 8855464099248444571744) (lf 128104984289417) (lf 128104984289417)) (node (lf 1744981) (lf 8707755003485306273824) (lf 1744981) (lf 1744981)) (lf 8389599349) (lf 1008898685172187176)))) (node (node (node (node (lf 1335431) (lf 131954818285680) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 1112477078017802248) (lf 7315267629) (lf 7315267629)) (node (lf 6510272537) (lf 8117360116132747804708) (lf 6510272537) (lf 6510272537)) (lf 2089207)) (node (node (lf 3557007385) (lf 9150548914451132366872) (lf 3557007385) (lf 3557007385)) (node (lf 1564857) (lf 999907980940656710) (lf 1564857) (lf 1564857)) (node (lf 8657838175) (lf 8560181066288524214332) (lf 8657838175) (lf 8657838175)) (lf 70927023611969)) (node (node (lf 6241624093) (lf 9297933719155262193694) (lf 6241624093) (lf 6241624093)) (node (lf 106115557073053) (lf 7305757404690416893960) (lf 106115557073053) (lf 106115557073053)) (lf 9076843046387410583718) (lf 3457327)) (node (node (lf 15235063971) (lf 963880284305670208) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 8560181047596826542106) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129722695729) (lf 3391859))) (node (node (node (lf 1630343) (lf 1135043455203901560) (lf 1630343) (lf 1630343)) (node (lf 1360121175547961382) (lf 891811142845382682) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 2056415) (lf 8707755005684329529380) (lf 2056415) (lf 2056415)) (lf 2072827)) (node (node (lf 10671546503) (lf 900812294920142876) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 1112518864292118608) (lf 4362543145) (lf 4362543145)) (node (lf 123710025212065) (lf 9445777904215524180028) (lf 123710025212065) (lf 123710025212065)) (lf 141304358969537)) (node (node (lf 122606352326811) (lf 7896161319033439420456) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114341567) (lf 9445669789237164769288) (lf 17114341567) (lf 17114341567)) (lf 132506789404901) (lf 3277117)) (node (node (lf 8412490009117514285188) (lf 9298239982621621616704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012041) (lf 9445795899922336022554) (lf 15638012041) (lf 15638012041)) (lf 17248952529) (lf 94567664214060))) (node (node (node (lf 7379382255801213173892) (lf 6346391613663047041048) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11216124826914795126824) (lf 1112485875990003748) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16980353237) (lf 9445795905419894161444) (lf 16980353237) (lf 16980353237)) (lf 141304224719085)) (node (node (lf 828750302635278472) (lf 1008892084880785436) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 7674539163777948139528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504023779) (lf 9445795924111591833670) (lf 15504023779) (lf 15504023779)) (lf 3227913)) (node (node (lf 53330676293663) (lf 8264952087519248678956) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421873) (lf 8117288053041151606810) (lf 106115691421873) (lf 106115691421873)) (lf 8855486620552901755048) (lf 3244369)) (node (node (lf 57728186064937) (lf 1117024662405972080) (lf 57728186064937) (lf 57728186064937)) (node (lf 132505178546321) (lf 8707655924293503942688) (lf 132505178546321) (lf 132505178546321)) (lf 2007267) (lf 864776900026302492))) (node (node (node (lf 11879456905) (lf 8264916047727113371672) (lf 11879456905) (lf 11879456905)) (node (lf 1482931) (lf 1153019922709741616) (lf 1482931) (lf 1482931)) (node (lf 12913288357932668928030) (lf 8560226095687728234544) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 14093889002893577470014)) (node (node (lf 2214830107) (lf 8855401011470265925660) (lf 2214830107) (lf 2214830107)) (node (lf 35738221912093) (lf 6493992579054663139336) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 8707908159957497610334) (lf 15906709733) (lf 15906709733)) (lf 3277083)) (node (node (lf 106113677893777) (lf 117661166649390) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595480224) (lf 7674638252865355120666) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139104396091565) (lf 3342687)) (node (node (lf 8560081976655523119240) (lf 9372026976508780085344) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 761941) (lf 8560226086891635212320) (lf 761941) (lf 761941)) (lf 7852564533) (lf 109962706681900)))) (node (node (node (node (lf 1122437) (lf 963886878154211412) (lf 1122437) (lf 1122437)) (node (lf 7315365933) (lf 1112503466297262088) (lf 7315365933) (lf 7315365933)) (node (lf 8120868889) (lf 9445525689442251440164) (lf 8120868889) (lf 8120868889)) (lf 8658034793)) (node (node (lf 1243039678521868306) (lf 8486529178191163850776) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1466535) (lf 990906273405468723) (lf 1466535) (lf 1466535)) (node (lf 70925010329633) (lf 8191291220809935880252) (lf 70925010329633) (lf 70925010329633)) (lf 70926889525345)) (node (node (lf 121508719730843) (lf 900814494748737576) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 8707709954294892953608) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 57731273498665) (lf 3391797)) (node (node (lf 55528894308389) (lf 1117002671636545600) (lf 55528894308389) (lf 55528894308389)) (node (lf 117661167575174) (lf 8191291202118238208026) (lf 117661167575174) (lf 117661167575174)) (lf 70926084153425) (lf 3424633))) (node (node (node (lf 1188972293469052934) (lf 6198808653873847435288) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 166030416928806) (lf 990890334647713818) (lf 166030416928806) (lf 166030416928806)) (node (lf 1126021967398977690) (lf 8560226089090658467876) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 2056379)) (node (node (lf 2214797335) (lf 8855193845887406506012) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 1044957171353976926) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474257) (lf 8560226107782356140102) (lf 141302345474257) (lf 141302345474257)) (lf 9482770506747171700960)) (node (node (lf 10671579287) (lf 8855401018067335692328) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 9445723832432693313544) (lf 1581121) (lf 1581121)) (lf 136905372803303) (lf 3408193)) (node (node (lf 3154452519) (lf 9372081002112122585152) (lf 3154452519) (lf 3154452519)) (node (lf 181426532761666) (lf 7674584212968361459744) (lf 181426532761666) (lf 181426532761666)) (lf 132507057856721) (lf 83572547764248))) (node (node (node (lf 7379454317793767399556) (lf 6641584554839210524696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106114751766673) (lf 1112503468176310308) (lf 106114751766673) (lf 106114751766673)) (node (lf 139103322218653) (lf 8191201142220318539824) (lf 139103322218653) (lf 139103322218653)) (lf 141304224522429)) (node (node (lf 1270031589472165906) (lf 9297969746852769595420) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12819325083) (lf 8707556831907562078216) (lf 12819325083) (lf 12819325083)) (node (lf 59930430972003) (lf 9445723872015111913552) (lf 59930430972003) (lf 59930430972003)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 8855301941074556616748) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197744801) (lf 9445453626350655242266) (lf 141300197744801) (lf 141300197744801)) (lf 8255283307) (lf 3227993)) (node (node (lf 128104984289447) (lf 9150548947436481200212) (lf 128104984289447) (lf 128104984289447)) (node (lf 131955422724240) (lf 8117414157129253093408) (lf 131955422724240) (lf 131955422724240)) (lf 2023635) (lf 1026906486611935260))) (node (node (node (lf 14027202705) (lf 8264979098121896673304) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 936852088599216188) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 8560280138883256778800) (lf 123710025162911) (lf 123710025162911)) (lf 17114587327)) (node (node (lf 6241361947) (lf 9298167905236374257692) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810925) (lf 8117306057544056471560) (lf 68723570810925) (lf 68723570810925)) (lf 15906676901) (lf 3178785)) (node (node (lf 123708011454617) (lf 8264979113515059462196) (lf 123708011454617) (lf 123708011454617)) (node (lf 15369674953) (lf 8707655920994969059354) (lf 15369674953) (lf 15369674953)) (lf 131957302001836) (lf 3539303)) (node (node (lf 12550774947) (lf 8855473108646722584676) (lf 12550774947) (lf 12550774947)) (node (lf 1761367) (lf 8560280130087163756576) (lf 1761367) (lf 1761367)) (lf 16712114357) (lf 1116987275252531244))))) (node (node (node (node (node (lf 286739) (lf 1008911879311720512) (lf 286739) (lf 286739)) (node (lf 1523874) (lf 9298276037806919712880) (lf 1523874) (lf 1523874)) (node (lf 1108007568553951382) (lf 9445732852826087604256) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443547829)) (node (node (lf 936845490254913672) (lf 1008916277895102488) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 846777897163571364) (lf 999902479355985980) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1144037465621446814) (lf 9445732861622180626480) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023841377)) (node (node (lf 4093911069) (lf 9298239962830412316700) (lf 4093911069) (lf 4093911069)) (node (lf 95509714830349899516968988) (lf 7305703361494888349704) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13208400238163494748198) (lf 3522851)) (node (node (lf 8265006124671624773776) (lf 1080973873812209716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14228717700) (lf 8191201130125690634266) (lf 14228717700) (lf 14228717700)) (lf 17047617766) (lf 3260781))) (node (node (node (lf 4764803079) (lf 1117010364996714582) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 1112518859460280328) (lf 15906218149) (lf 15906218149)) (node (lf 1549304248956272664) (lf 8560136017098110894116) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9445854497302812360888)) (node (node (lf 5838725143) (lf 9150666008041444212760) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 1112511167710609488) (lf 1368215) (lf 1368215)) (node (lf 53332555735073) (lf 8560280145480326545468) (lf 53332555735073) (lf 53332555735073)) (lf 70926620958785)) (node (node (lf 120958896808090) (lf 8265006128515753967656) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362592287) (lf 8560181037701221892104) (lf 4362592287) (lf 4362592287)) (lf 62129454227497) (lf 3522871)) (node (node (lf 10773348927599370633253) (lf 9150593972437638709312) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 15638012103) (lf 8560280126788628873242) (lf 15638012103) (lf 15638012103)) (lf 16175177961) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 7822122132363240767512) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416622121) (lf 1112518860668239898) (lf 35737416622121) (lf 35737416622121)) (node (lf 1567305453124878364) (lf 8707854084876131860516) (lf 1567305453124878364) (lf 1567305453124878364)) (lf 70926889492541)) (node (node (lf 3825475609) (lf 7084324429206577840156) (lf 3825475609) (lf 3825475609)) (node (lf 16711688377) (lf 1153049056546455603) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714698912) (lf 8707854103567829532742) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 8855464068462118993960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862567473) (lf 9445777875628221857800) (lf 70922862567473) (lf 70922862567473)) (lf 132506789388457) (lf 3211591)) (node (node (lf 1384489) (lf 1080987069293920352) (lf 1384489) (lf 1384489)) (node (lf 184724396580942) (lf 9445471644047699640352) (lf 184724396580942) (lf 184724396580942)) (lf 141303419314385) (lf 954846693550620696))) (node (node (node (lf 10671497351) (lf 8264898033328603856920) (lf 10671497351) (lf 10671497351)) (node (lf 1080961228892078224) (lf 936845484885434416) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332690001951) (lf 8117459201921619902512) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131228)) (node (node (lf 10671595675) (lf 9150449837458353291292) (lf 10671595675) (lf 10671595675)) (node (lf 33539064504365) (lf 7305631303900850290696) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132963) (lf 9445777915210640457808) (lf 130307766132963) (lf 130307766132963)) (lf 3326221)) (node (node (lf 88521357598865) (lf 9150539918246993887276) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115288670369) (lf 8117306067439661121562) (lf 106115288670369) (lf 106115288670369)) (lf 68726792429613) (lf 3277149)) (node (node (lf 128105521160357) (lf 8855464093750886432854) (lf 128105521160357) (lf 128105521160357)) (node (lf 14295916691) (lf 8117459193125526880288) (lf 14295916691) (lf 14295916691)) (lf 1728691) (lf 109962438246440)))) (node (node (node (node (lf 1204357) (lf 1144019868133081152) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 806229004821676040) (lf 59926672416805) (lf 59926672416805)) (node (lf 8120885333) (lf 6936768495413189017636) (lf 8120885333) (lf 8120885333)) (lf 974951)) (node (node (lf 5570256915) (lf 8265096191712208519192) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675319574692) (lf 936857586157355078) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 70925010329693) (lf 7674737350748855124028) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808577)) (node (node (lf 51131384602653) (lf 900812295054360606) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399599773) (lf 8560081958509419560968) (lf 103916399599773) (lf 103916399599773)) (lf 15638257831) (lf 3309861)) (node (node (lf 2617548835) (lf 8265006138411358617658) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 7674737332057157451802) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 3441009))) (node (node (node (lf 13355786375) (lf 1117024658647875696) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 1112477079225761818) (lf 130304812916909) (lf 130304812916909)) (node (lf 2056413) (lf 8117459195324550135844) (lf 2056413) (lf 2056413)) (lf 8523849851)) (node (node (lf 14429659287) (lf 8855148809891132719132) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 1062963868517138483) (lf 1515577) (lf 1515577)) (node (lf 8657838113) (lf 8707863105269526151228) (lf 8657838113) (lf 8657838113)) (lf 141304359002337)) (node (node (lf 52231030448159) (lf 1035937876733116456) (lf 52231030448159) (lf 52231030448159)) (node (lf 8523341855) (lf 8191291192222633558024) (lf 8523341855) (lf 8523341855)) (lf 13282160193960349040680) (lf 3522875)) (node (node (lf 125905692598437) (lf 9298185939426093072448) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147913) (lf 8707863086577828479002) (lf 128106595147913) (lf 128106595147913)) (lf 17248952553) (lf 3408255))) (node (node (node (lf 110512261177481) (lf 8855139800492854706200) (lf 110512261177481) (lf 110512261177481)) (node (lf 62126769446957) (lf 1112503467907874848) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101305045) (lf 9445732855025110859812) (lf 15101305045) (lf 15101305045)) (lf 114852675792889672658288700)) (node (node (lf 87971199107208) (lf 9297933718055750565916) (lf 87971199107208) (lf 87971199107208)) (node (lf 9150449853405299277976) (lf 6493947543058389352456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1153045214430625952) (lf 9445732873716808532038) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3383707)) (node (node (lf 53328528793629) (lf 9150666016837537234984) (lf 53328528793629) (lf 53328528793629)) (node (lf 96718788228421268288241712) (lf 6936696432321592819738) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 132506789159081) (lf 3162443)) (node (node (lf 26940786647049) (lf 1117018065336205412) (lf 26940786647049) (lf 26940786647049)) (node (lf 184725470445649) (lf 8117360113933724549152) (lf 184725470445649) (lf 184725470445649)) (lf 9445818463007429755056) (lf 1116976280136253464))) (node (node (node (lf 1294480) (lf 9150341748868272947224) (lf 1294480) (lf 1294480)) (node (lf 434227) (lf 1112511165563125808) (lf 434227) (lf 434227)) (node (lf 12913288357932668993614) (lf 9445624775231123537968) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 9445872510601273245884)) (node (node (lf 837756402579759250) (lf 1080973872201596956) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221977645) (lf 8560009900915381501960) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497681061) (lf 9445732885811436437596) (lf 130307497681061) (lf 130307497681061)) (lf 3326229)) (node (node (lf 123705863954577) (lf 9298167914032467279916) (lf 123705863954577) (lf 123705863954577)) (node (lf 7121298999747529801888) (lf 9445471640749164757018) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13429788193594314358828) (lf 3244383)) (node (node (lf 128105521160329) (lf 9150612004428334268512) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241820755) (lf 9445624766435030515744) (lf 6241820755) (lf 6241820755)) (lf 8121131061) (lf 1080956279210246184)))) (node (node (node (node (lf 1335443) (lf 136352864796792) (lf 1335443) (lf 1335443)) (node (lf 4094009381) (lf 1112485874110955528) (lf 4094009381) (lf 4094009381)) (node (lf 8120885273) (lf 8191147092427720228900) (lf 8120885273) (lf 8120885273)) (lf 2023655)) (node (node (lf 5704491033) (lf 8855446045267516456984) (lf 5704491033) (lf 5704491033)) (node (lf 1515687) (lf 1112511167039520838) (lf 1515687) (lf 1515687)) (node (lf 6510338081) (lf 8707755018878469062716) (lf 6510338081) (lf 6510338081)) (lf 70926889590897)) (node (node (lf 6241624093) (lf 9371720695450234617886) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472861) (lf 7674692286165279014920) (lf 139101174472861) (lf 139101174472861)) (lf 1908841) (lf 3211569)) (node (node (lf 1368227) (lf 1008916280579457088) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 8707755000186771390490) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 70926084186193) (lf 3424627))) (node (node (node (lf 13355901063) (lf 1144050654458658936) (lf 13355901063) (lf 13355901063)) (node (lf 166029477404710) (lf 1112497969947000858) (lf 166029477404710) (lf 166029477404710)) (node (lf 1826971) (lf 9445624768634053771300) (lf 1826971) (lf 1826971)) (lf 16980598971)) (node (node (lf 14429708439) (lf 7895963154052764991516) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 999920069864292403) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490641) (lf 9445795918614033694780) (lf 141302345490641) (lf 141302345490641)) (lf 141304358904033)) (node (node (lf 10805829783) (lf 8265096200508301541416) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 8191345235418162102280) (lf 12819325087) (lf 12819325087)) (lf 136904835916005) (lf 3309885)) (node (node (lf 8412526037914533249156) (lf 9372026958916594040896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035209) (lf 6493992592248802672672) (lf 128107132035209) (lf 128107132035209)) (lf 17248952497) (lf 702645114417414168))) (node (node (node (lf 7379454313395251101828) (lf 8264852997332330070040) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11216124835161333678124) (lf 1112497970618089508) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832803997) (lf 7305757426680649449520) (lf 14832803997) (lf 14832803997)) (lf 141304224719069)) (node (node (lf 101165808427144) (lf 1080949679992455196) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819341499) (lf 8117261021547782684680) (lf 12819341499) (lf 12819341499)) (node (lf 15504007331) (lf 8191345275000580702288) (lf 15504007331) (lf 15504007331)) (lf 3260681)) (node (node (lf 35736342732825) (lf 8855247897879028072492) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421857) (lf 8191075029336124031002) (lf 106115691421857) (lf 106115691421857)) (lf 9150666052579047833768) (lf 3260753)) (node (node (lf 57727649128457) (lf 1135039060915486832) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353681) (lf 9445525687243228184608) (lf 132506252353681) (lf 132506252353681)) (lf 2007251) (lf 109961632940060))) (node (node (node (lf 14026940553) (lf 8855211858086892765208) (lf 14026940553) (lf 14026940553)) (node (lf 1532083) (lf 1153057306105086000) (lf 1532083) (lf 1532083)) (node (lf 15101321431) (lf 8707800048277673082928) (lf 15101321431) (lf 15101321431)) (lf 17249067259)) (node (node (lf 33537319477275) (lf 9298122869240100470812) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311917) (lf 6936714436824497684488) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 9445777922907221852254) (lf 16443580645) (lf 16443580645)) (lf 3293467)) (node (node (lf 123705863938193) (lf 123158724870190) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933327044768) (lf 8117360110635189665818) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104127590573) (lf 3375461)) (node (node (lf 8560118005452542083208) (lf 9298276029010826690656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832804051) (lf 8707800039481580060704) (lf 14832804051) (lf 14832804051)) (lf 16980582645) (lf 963864887921655852)))) (node (node (node (node (lf 1351813) (lf 1008922874427998292) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 990890333439754248) (lf 11879686309) (lf 11879686309)) (node (lf 8120967193) (lf 7305757420083579682852) (lf 8120967193) (lf 8120967193)) (lf 113643749955258445950943288)) (node (node (lf 1243039680132513810) (lf 8855464059666025971736) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1466519) (lf 990906279244038224) (lf 1466519) (lf 1466519)) (node (lf 6510321745) (lf 8560226102284798001212) (lf 6510321745) (lf 6510321745)) (lf 70926889525313)) (node (node (lf 121508719763613) (lf 8855211866882985787432) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401632412) (lf 9445579717244617195528) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66528037642343) (lf 3424565)) (node (node (lf 55528894341157) (lf 8265096213702441074752) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457260597382) (lf 8560226083593100328986) (lf 126457260597382) (lf 126457260597382)) (lf 70926084153393) (lf 3449251))) (node (node (node (lf 145137145552902) (lf 702645107840745496) (lf 145137145552902) (lf 145137145552902)) (node (lf 1450033) (lf 1112510064575086618) (lf 1450033) (lf 1450033)) (node (lf 1810525) (lf 8707800041680603316260) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 2214797321) (lf 9150341751067296202780) (lf 2214797321) (lf 2214797321)) (node (lf 12416622745) (lf 1112516666208354398) (lf 12416622745) (lf 12416622745)) (node (lf 123709890896033) (lf 8707800060372300988486) (lf 123709890896033) (lf 123709890896033)) (lf 9482770506747171569856)) (node (node (lf 12819095707) (lf 9150548923247225389096) (lf 12819095707) (lf 12819095707)) (node (lf 35738356260913) (lf 8560289124092278980616) (lf 35738356260913) (lf 35738356260913)) (lf 132506789404873) (lf 3440961)) (node (node (lf 6912598055) (lf 1008923977697722454) (lf 6912598055) (lf 6912598055)) (node (lf 5436465223) (lf 8117306070738196004896) (lf 5436465223) (lf 5436465223)) (lf 132507057856689) (lf 810731505474502680))) (node (node (node (lf 2195484) (lf 7084306412609045069848) (lf 2195484) (lf 2195484)) (node (lf 132503030833297) (lf 1112511164757819428) (lf 132503030833297) (lf 132503030833297)) (node (lf 139103053717661) (lf 8560136023695180660784) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527069)) (node (node (lf 1270046982769180699) (lf 9297996768450533867548) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9224227824150620029082) (lf 9445426594857286320136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139264549) (lf 8560289163674697580624) (lf 57731139264549) (lf 57731139264549)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 9298023798844391161900) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557171361) (lf 6493992588950267789338) (lf 106115557171361) (lf 106115557171361)) (lf 1941613) (lf 3277145)) (node (node (lf 128104447402121) (lf 8855446078252865290324) (lf 128104447402121) (lf 128104447402121)) (node (lf 131956429430928) (lf 8191201133424225517600) (lf 131956429430928) (lf 131956429430928)) (lf 2056419) (lf 1080949682140479516))) (node (node (node (lf 97317584773257) (lf 8265006119719660945432) (lf 97317584773257) (lf 97317584773257)) (node (lf 33538930286629) (lf 936852084572684348) (lf 33538930286629) (lf 33538930286629)) (node (lf 140202833862815) (lf 8707854091473201627184) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099733975230)) (node (node (lf 4093878299) (lf 9371954881531346681884) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810909) (lf 8191093033839028895752) (lf 68723570810909) (lf 68723570810909)) (lf 16443547813) (lf 3211553)) (node (node (lf 123708011454609) (lf 9297996781644673400884) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295834757) (lf 9445525683944693301274) (lf 14295834757) (lf 14295834757)) (lf 138554573168812) (lf 3211625)) (node (node (lf 12483657890) (lf 9150621013826612281444) (lf 12483657890) (lf 12483657890)) (node (lf 6376054855) (lf 8707854082677108604960) (lf 6376054855) (lf 6376054855)) (lf 16980549861) (lf 1135001673762045996))))) (node (node (node (node (node (lf 548899) (lf 1080969473349779520) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 9372063014101892137072) (lf 1417261) (lf 1417261)) (node (lf 1108003719927611542) (lf 8707908125872637149216) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443416757)) (node (node (lf 1204243) (lf 1080973871933161496) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1112511166368432188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843297) (lf 8707908134668730171440) (lf 1843297) (lf 1843297)) (lf 70927023841345)) (node (node (lf 6241394717) (lf 9298275991627431346204) (lf 6241394717) (lf 6241394717)) (node (lf 106115557187757) (lf 7674638242969750470664) (lf 106115557187757) (lf 106115557187757)) (lf 15638257891) (lf 3195173)) (node (node (lf 8265006124671624741008) (lf 9298167918430513791028) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15302459524) (lf 8560136011600552755226) (lf 15302459524) (lf 15302459524)) (lf 1966310) (lf 3309933))) (node (node (node (lf 1122439) (lf 1135024763506229334) (lf 1122439) (lf 1122439)) (node (lf 15906349229) (lf 1153019920025387016) (lf 15906349229) (lf 15906349229)) (node (lf 1549304248956256280) (lf 8707709969688055742500) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1153058410315284664)) (node (node (lf 10268893331) (lf 6346391615862070296604) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 1044949469739221043) (lf 2023591) (lf 2023591)) (node (lf 70925010313249) (lf 8707854098070271393852) (lf 70925010313249) (lf 70925010313249)) (lf 70926084087873)) (node (node (lf 120958896832669) (lf 963880282695057448) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228341807) (lf 8707754990291166740488) (lf 4228341807) (lf 4228341807)) (lf 66527500738601) (lf 3359035)) (node (node (lf 95119098552483) (lf 9298167925027583557696) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490512009) (lf 8707854079378573721626) (lf 13490512009) (lf 13490512009)) (lf 17248952557) (lf 3416479))) (node (node (node (lf 110511187370117) (lf 7895909108658213191704) (lf 110511187370117) (lf 110511187370117)) (node (lf 62125695688745) (lf 1112479278651703328) (lf 62125695688745) (lf 62125695688745)) (node (lf 1567320846489067548) (lf 9445723847825856102436) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 70926889361469)) (node (node (lf 3825410057) (lf 8264916049926136627228) (lf 3825410057) (lf 3825410057)) (node (lf 12416524441) (lf 1153049056546578536) (lf 12416524441) (lf 12416524441)) (node (lf 1153045214564941984) (lf 9445723866517553774662) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195139)) (node (node (lf 1318945) (lf 9150611973642008690728) (lf 1318945) (lf 1318945)) (node (lf 70922862567457) (lf 9445795890026731372552) (lf 70922862567457) (lf 70922862567457)) (lf 136904835899561) (lf 3227975)) (node (node (lf 22542605918217) (lf 1117015866312949856) (lf 22542605918217) (lf 22542605918217)) (node (lf 184725470322766) (lf 6936768493214165762080) (lf 184725470322766) (lf 184725470322766)) (lf 141303419314353) (lf 963853892805378072))) (node (node (node (lf 10604380294) (lf 8412471985918548705304) (lf 10604380294) (lf 10604380294)) (node (lf 1080969475564863632) (lf 936845487502917680) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 69825498701903) (lf 8191246178216592326704) (lf 69825498701903) (lf 69825498701903)) (lf 9445872513900345000124)) (node (node (lf 12550643867) (lf 9298023790048298139676) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 7674566185375712411656) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241507) (lf 9445795929609149972560) (lf 15638241507) (lf 15638241507)) (lf 3195157)) (node (node (lf 106113677910169) (lf 9150548925446248644652) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 8191093043734633545754) (lf 141300197695665) (lf 141300197695665)) (lf 13429734148749317144620) (lf 3342685)) (node (node (lf 101716705222793) (lf 9150621006130030886998) (lf 101716705222793) (lf 101716705222793)) (node (lf 1761491) (lf 8191246169420499304480) (lf 1761491) (lf 1761491)) (lf 9224480056518695862450) (lf 954855489643642920)))) (node (node (node (node (lf 1335429) (lf 117661167124566) (lf 1335429) (lf 1335429)) (node (lf 4094042157) (lf 1112473779482869768) (lf 4094042157) (lf 4094042157)) (node (lf 5839167513) (lf 7305703376888051138596) (lf 5839167513) (lf 5839167513)) (lf 974935)) (node (node (lf 945853788618670227) (lf 9150539907251877609496) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730989123072213014) (lf 1112503470458011718) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690051105) (lf 8117459208518689669180) (lf 53332690051105) (lf 53332690051105)) (lf 70927023743073)) (node (node (lf 499741) (lf 6641602572536254922782) (lf 499741) (lf 499741)) (node (lf 139100906021037) (lf 8707655911099364409352) (lf 139100906021037) (lf 139100906021037)) (lf 15504007367) (lf 3359023)) (node (node (lf 10699552943005363372067) (lf 9298023806540972556346) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12027736550504854511682) (lf 8117459189826991996954) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 70926084186217) (lf 3482023))) (node (node (node (lf 1237127) (lf 1135039057157390448) (lf 1237127) (lf 1237127)) (node (lf 130304812884133) (lf 1112479278249050138) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810587) (lf 8191246171619522560036) (lf 1810587) (lf 1810587)) (lf 8389615675)) (node (node (lf 10671546515) (lf 756690502392545308) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 1062963873282097232) (lf 4362543157) (lf 4362543157)) (node (lf 70925010214945) (lf 9445732868219250393148) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002305)) (node (node (lf 10551960982613844549654) (lf 1080973873006903336) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12953575611) (lf 8560226073697495678984) (lf 12953575611) (lf 12953575611)) (lf 13282196226605860044840) (lf 3178813)) (node (node (lf 125906229469349) (lf 9298194946625347829824) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638077641) (lf 9445732849527552720922) (lf 15638077641) (lf 15638077641)) (lf 16175145169) (lf 3441023))) (node (node (node (lf 110512261243017) (lf 9150287705672744402968) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446953) (lf 1112516662047604768) (lf 62126769446953) (lf 62126769446953)) (node (lf 16980386013) (lf 8707908128071660404772) (lf 16980386013) (lf 16980386013)) (lf 114852565098911132447113276)) (node (node (lf 101165808427158) (lf 9371720694350722990108) (lf 101165808427158) (lf 101165808427158)) (node (lf 1531963) (lf 6936669400828223897608) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8707908146763358076998) (lf 6913040483) (lf 6913040483)) (lf 3178761)) (node (node (lf 35736342749209) (lf 9298239969427482083368) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241696) (lf 7305631313796454940698) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136904835670185) (lf 3178833)) (node (node (lf 57727649128485) (lf 1080990367828803686) (lf 57727649128485) (lf 57727649128485)) (node (lf 132506252353737) (lf 8191147090228696973344) (lf 132506252353737) (lf 132506252353737)) (lf 111830139851395718072385586) (lf 1134990678645768216))) (node (node (node (lf 1294470) (lf 7822194189957278826520) (lf 1294470) (lf 1294470)) (node (lf 483379) (lf 1112516663121346608) (lf 483379) (lf 483379)) (node (lf 12913153249393488019486) (lf 8117504237917893689392) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 2089087)) (node (node (lf 1286173) (lf 1135017067730141212) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 8707583853505326350344) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789605) (lf 8707908158857985982556) (lf 15369789605) (lf 15369789605)) (lf 3162395)) (node (node (lf 88521223381137) (lf 8855464070661142249516) (lf 88521223381137) (lf 88521223381137)) (node (lf 9445602264933595545776) (lf 6936768489915630878746) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104396091621) (lf 3277151)) (node (node (lf 6789194545579406164104) (lf 9150666047623862812768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6241820755) (lf 8117504229121800667168) (lf 6241820755) (lf 6241820755)) (lf 8389566565) (lf 1116985076229275688)))) (node (node (node (node (lf 89070240841860) (lf 138551888052348) (lf 89070240841860) (lf 89070240841860)) (node (lf 59927477723173) (lf 891811141637423112) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120967253) (lf 8560081973902582349860) (lf 8120967253) (lf 8120967253)) (lf 2023639)) (node (node (lf 5704687641) (lf 9150593950447406153752) (lf 5704687641) (lf 5704687641)) (node (lf 1515671) (lf 1112516664597741638) (lf 1515671) (lf 1515671)) (node (lf 70925010329681) (lf 9445624781828193304636) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590881)) (node (node (lf 103914654638235) (lf 8265006123018195828766) (lf 103914654638235) (lf 103914654638235)) (node (lf 103915996946589) (lf 8117414143935113560072) (lf 103915996946589) (lf 103915996946589)) (lf 62129454243941) (lf 3244337)) (node (node (lf 1859747) (lf 1035937878343729216) (lf 1859747) (lf 1859747)) (node (lf 127008023044231) (lf 9445624763136495632410) (lf 127008023044231) (lf 127008023044231)) (lf 70926084186161) (lf 3252619))) (node (node (node (lf 13356032135) (lf 1144052853481914492) (lf 13356032135) (lf 13356032135)) (node (lf 166030416937007) (lf 936847139119169562) (lf 166030416937007) (lf 166030416937007)) (node (lf 1728667) (lf 8117504231320823922724) (lf 1728667) (lf 1728667)) (lf 2089211)) (node (node (lf 14429642887) (lf 8264898035527627112476) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 999920071542030428) (lf 3825541145) (lf 3825541145)) (node (lf 123710025113761) (lf 8117504250012521594950) (lf 123710025113761) (lf 123710025113761)) (lf 141304358772929)) (node (node (lf 12819112095) (lf 9150539916047970631720) (lf 12819112095) (lf 12819112095)) (node (lf 17114325179) (lf 8560280116893024223240) (lf 17114325179) (lf 17114325179)) (lf 128108608659657) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 9298276011418640646208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249747592) (lf 6936714450018637217824) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16174948529) (lf 756688309945958424))) (node (node (node (lf 7379454317793297612932) (lf 6346436649659320827928) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11216124835161333661736) (lf 936838887815667748) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 139103322218709) (lf 7674692308155511570480) (lf 139103322218709) (lf 139103322218709)) (lf 141304224653533)) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 1269787) (lf 1269787)) (node (lf 12685107355) (lf 8191047997842755108872) (lf 12685107355) (lf 12685107355)) (node (lf 126459139874978) (lf 8560280156475442823248) (lf 126459139874978) (lf 126459139874978)) (lf 3293449)) (node (node (lf 53330676293657) (lf 9297969755648862617644) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 8560009910810986151962) (lf 106115691323553) (lf 106115691323553)) (lf 9150666052578913616040) (lf 3293521)) (node (node (lf 92919941079177) (lf 1135043458961997944) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429430984) (lf 7305757417884556427296) (lf 131956429430984) (lf 131956429430984)) (lf 2007219) (lf 954848892573876252))) (node (node (node (lf 11879587985) (lf 9150359763266782461976) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 1112497972228702268) (lf 1466531) (lf 1466531)) (node (lf 17114603743) (lf 9445669811227397324848) (lf 17114603743) (lf 17114603743)) (lf 17249067231)) (node (node (lf 51129505521691) (lf 8855446047466539712540) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311901) (lf 7305649318299359805448) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 9445795937305731367006) (lf 15638241445) (lf 15638241445)) (lf 3326235)) (node (node (lf 123708011454621) (lf 136352864600110) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 8191147086930162090010) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 138554573168868) (lf 3391845)) (node (node (lf 8560118009301034123400) (lf 9372063005305799114848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16443482325) (lf 9445669802431304302624) (lf 16443482325) (lf 16443482325)) (lf 16712114405) (lf 1008900884195442732)))) (node (node (node (node (lf 1105927) (lf 1117009265485086804) (lf 1105927) (lf 1105927)) (node (lf 12685025453) (lf 1112510063367127048) (lf 12685025453) (lf 12685025453)) (node (lf 1549304248956272724) (lf 7674692301558441803812) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 141303956283625)) (node (node (lf 1243039680132513816) (lf 9150611964845915668504) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 1564839) (lf 990906275217506384) (lf 1564839) (lf 1564839)) (node (lf 8657838173) (lf 8707800054874742849596) (lf 8657838173) (lf 8657838173)) (lf 70926889394241)) (node (node (lf 103364831715482) (lf 1008898681950552104) (lf 103364831715482) (lf 103364831715482)) (node (lf 9298023808193998979228) (lf 7674737322161552801800) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 62129454243881) (lf 3359031)) (node (node (lf 10773132750418941878306) (lf 8412724209487914467392) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1035945575462789254) (lf 8707800036183045177370) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 62129454063665) (lf 3187075))) (node (node (node (lf 145138219294726) (lf 6641530511643681980440) (lf 145138219294726) (lf 145138219294726)) (node (lf 26941189365801) (lf 1112511164086730778) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057749) (lf 9445669804630327558180) (lf 68725987057749) (lf 68725987057749)) (lf 70926889607261)) (node (node (lf 270361) (lf 774704900902060060) (lf 270361) (lf 270361)) (node (lf 16711622837) (lf 1062971565098647603) (lf 16711622837) (lf 16711622837)) (node (lf 141302345474209) (lf 9445669823322025230406) (lf 141302345474209) (lf 141302345474209)) (lf 9482770506746634698944)) (node (node (lf 14966579355) (lf 8855446054063609479208) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 8707863076682223829000) (lf 35738356162593) (lf 35738356162593)) (lf 132506789404841) (lf 3473729)) (node (node (lf 15503532199) (lf 1080981571735781462) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 8191093047033168429088) (lf 6376005711) (lf 6376005711)) (lf 141303419347153) (lf 837753103238774808))) (node (node (node (lf 2195500) (lf 900812294651707416) (lf 2195500) (lf 2195500)) (node (lf 106114751733905) (lf 1044933530847346724) (lf 106114751733905) (lf 106114751733905)) (node (lf 1135030266232471708) (lf 8707709976285125509168) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139104664527037)) (node (node (lf 1270046982634954770) (lf 900825489059872796) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1548349) (lf 6051252706886319079432) (lf 1548349) (lf 1548349)) (node (lf 59930430971941) (lf 8707863116264642429008) (lf 59930430971941) (lf 59930430971941)) (lf 3244301)) (node (node (lf 10625756967207516209176) (lf 1008916279237279788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557105825) (lf 6936714446720102334490) (lf 106115557105825) (lf 106115557105825)) (lf 68727060930667) (lf 3178845)) (node (node (lf 101716705222821) (lf 9150593983432754987092) (lf 101716705222821) (lf 101716705222821)) (node (lf 5839167571) (lf 8707709967489032486944) (lf 5839167571) (lf 5839167571)) (lf 2056403) (lf 1116978479159509020))) (node (node (node (lf 114909770817673) (lf 9298023787849274884120) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094074917) (lf 1112503469786923068) (lf 4094074917) (lf 4094074917)) (node (lf 14967038111) (lf 9445723854422925869104) (lf 14967038111) (lf 14967038111)) (lf 2105473)) (node (node (lf 6241361947) (lf 8855464061865049227292) (lf 6241361947) (lf 6241361947)) (node (lf 68723570745373) (lf 8560027915313891016712) (lf 68723570745373) (lf 68723570745373)) (lf 9003074085041039229092) (lf 3244321)) (node (node (lf 7084274890716363292816) (lf 900825490670485556) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15369576581) (lf 7305757414586021543962) (lf 15369576581) (lf 15369576581)) (lf 138554371768492) (lf 3309929)) (node (node (lf 1409186) (lf 9150666049822886068324) (lf 1409186) (lf 1409186)) (node (lf 122609976631495) (lf 9445723845626832846880) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845) (lf 109964048859200))))))
set_option maxRecDepth 524288 in
private def p27905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11223c0c781192a36ee1098d988f03043c3c04d9d81fa2e423c0c20f1b761e041dc8e0500f2384c09481311b3a15a45ca80610db61e7c3778dfa9c2f1dc470ac6e300c1384e6dd8781041e3814708c07900d9383e03c8e0d827201b2705c00b00d52e5e2d98b969c1312540ae4dfb9bf60372703c013040938161dc8d9f1979380e013806a9b7f0fac2244dbb9b76043c0818bd69b770ee46dd8c950426367a6ddcdbb0252083c6df83430f020ee403086e30dba1dc43d087870dfa15a40ac8cbd01862c9c700c02700ea01aa6ddc20f1b7537fe3c487329b770ee46df834300de009c6dd8d9f164d36ee6dd87a10e2a095c0ea81cd00de004c00581c51b3201846198ccf0dc61dc439a830504f613dc0da4dbf9b3a36fa6fec7370dc937560948d649b7b02e401e4da381fa01823c1c1291ba91e063c183bf0f0204e40988c911b7a368c5c84dfb859e37e61028dad802601aa3c0c7830252374c1df8dad192232545eb813f16fe0ee42b487810f3e1bbc0788d649bef0d2c0ae4df58f0e378e3b886e31b8d36b66d683bf1ba6378a6f9c5ad1be319d42c44ddb8f121c026d6cdad06861e0c0948dd3021201846ed86dc9bdf1e7c3778ded81ba37ae16786f9840a1be41004dad8f0636fc6d68da381fa368a6f4c7a10ec1379e05e81589bb71e8437e8dd5895605723c1cdd30f06366464a4783877e0ee46ed8dcf0f062c9c6ea8de19b422c823c1cdd3077e1e0c6f38de28f07374c3c18de09bcf374c6dd87a10cee1b446cc8de580de162400f85ad007e07546674de39b32332a6f0cd9919a5377e25583cc9bbb1e1469384469bb70f0c6ecc23d1baf01b40378027010937562148b229ba7081c6e98c95041a1bac60e4dd3840e082410886eb1865373e013807100d11e0e1dc8dcf0ad21e0c3d087511b91373e64a83451b9d37462148cc49b9f3254037801300be1b8c3b887351b9a045407e8dc3198937361808dcb859e08126e4c4a90799371e08480609b8b018437287370eb20f326e1c42f1729370633b8c969b7b0ee46658dbd192136fe1dc8beb17ae36f610885689b771b7402f4d99877236626dcc191002d36de2d885869b6b017436d86dd0f3e1e8437786d101b6000401f4db380ee01aa6d8c13900dd36be6d08bea9b5b04e409f8b4e9b5703cc6c580891ac51bce3c486f28df30644118412f8b6a1622051c0dd01be028c37c812e9b5306441024da7805a0e9c1ce4d2d839e34b26d2c01d044606440d94da38f0e1dc4371805c9b33366402f4da18c96086c08a8d9f8ad23676682806086d30d6c1b482aa9b3709e413b80169b3334142b44d979b0e01ba6cac49d09562fe2129c1d504a5364e28583a5073936463b887189b1f1d9c2224d8d9b1a363c248849d19d9363e6c68cdb091233826c6c4930952127c66a4d8b820601726c4c05500a60b1c0674d87826a04dc1554d8580360e1a6c1c4a5079936060318d050acd35fe3b887869afb00741c44d7b858e034a6bcc0b10809351630983371a8919f6309867c9aef16cc1ee4d7580be35ce1e28d718dca1cdc3ac4d5f8c22357a6b7c05f1adb1b7c01f8d6b8f2e1b4a315c611058a15243154d698c2218aa169c26f05a5189630882c90c49359e15083749acb022406d4d6381b6358668386da9abf153c3c74d5d87c2101a6adc7690f3e1d3a38ec79d0e391c9e3d587269ab314fc6aa4d5781fe2b226aac1bf0a25350e30882c91a85354e28385e6926f18442a386248adf17f42b7866486630cc41ba46f9851e24dc37c431184e60c4415c86010511354630a85331a8d353e39e879b8f3a1e6a146c2730519353613982b905111c6e38d87989a97056c36e8d498f421bf23c8cba501e62fea366c6cd0f22173a6a3c4d30a251c6e3d3871a9a8b18e433e471f8d9a1c7c1474d438bea18926a0c2750c2618e42f34d3f86320492143c273050d0a2e139828a85a309bc16846eb832207fa336c7890dd50a1613982848cd319b42e886689a7b185c05683e1080934ee30885f7111d34e62fe866b1a6f177427f4d138c2234da499c5ff0cd5177e1478d130e710dde308893281ab17442ef83f8819b035414b80cc86e70ddc14983729a6f0b242fc86289a6b26a44f986a313ed34ce149829f03e934c64d88a050d0e281a3bfc2c703ed0d661b3835905551b2e365877e92830b14315423984720a3c49ec711126f1e7439148978c221e3e164862a830f0b0416381868e271e3c38941f98cee16220f9c1f3052a07e2447c2c90c512236446888f1126102c44b4935859618aa499c2cb0c512246448893d1282102c49b4891912224e420689349123104420b8932911b222c448840d1119222e2088417111534be2fb86229a5b082c129c05f04a634ae36e87a10e2934a63708d278f121d92692c3e30bcd348e0e8803e9a43170c1ee470d8ee21c3268fc4310bcd34762d4857a9a07340c02f4d1b8b5e0f6a68cc1cd1a2f009401f4d158f3e1d0a689c7ab0e3d3446285839c9a1f02f40ad4d0d801e0e1a685c5a907b511f619c863108f9342606482aa9a0f1e7c3774d058f0e1dc43714d038342340636f87098f2e1c2223ec61308fa1ab433e4a038c2a06fc155494d866e18e416e494b929a280c292894a929b145c28d894c99ff145c4e94cfd815a10124f3c1e903b60aaa307c60d0c1e279a67dc4cf0a05) (q (ReplayFast.packedGroup 6 0x3272338c1d51a2d17be1de84db878202362148c9a8117118c1de808b17b2040c23183bd0116327c1098a790782326c53e823d0772018437186db0ee21e7c3c386ef0ad2159c2f78dd9025204fc5c080db01ba0234167862f085232640918643194219dc3c988cf119619c42d687ad193a1e9c26d87848f2736a411847858f26173a235c5690f0a1e243998e3d0601022e235846307820ef41dc808b04ab33546d08cde8117118c1de846b127a08f412a8463077a11ac49e83b904223764094813f0116192c6fa856881172a7c54d808b173124f61dc8bf51b422fba397c1291bad0c9e10382090dd630f215bc30101ba341c3974255955a2ac46eb8129027e2e7c045c0f50686083c6e386e30db61b743b8879f0f421c6437786fd04aa095c06d80dd02b206ec193808b056e08ee147893d04752c4e1e083bd1b8e2fc24ccc4d90acd1e3e2178b9a8f0301bc2c480131c1111ae231823d0852375c09483c1077a2fc42178dab1735118e3c08463192a11ac4cc878f1626323a649c7890da92c4e3218c9714ef1304728478f933211ac2318e33097a01e471883dd085232442d78c93192e29dc1d88b1303aa124c30d87eb0f1e20a2719c4bd1ca126662358463192a1e044cc8c8f17ae084c08580610dca1cdc3b38e33090e396e1f984449c670ee45eb810b00c21b8c3b887870ace1b9439b87670c86325c26c8e4d1926137c60e801d07160fac25084449ba712b40ae4d89815236224ccc46308d62f5c11e8dd30976325c1b9834b0fff26641ea83cf0ffd266640383d11331374e2318bd708d610a46488dd3047a38cc64b83730696126c4d1880507a62652719c5b307ba01d4589805f0dba1e843688e4d192607546f4c0c3008137960958de1892a343a6eac34b095a02fc0af4dc19bd21d426cec4d907d60e2a235c463191a0efc6488c950f0211ac64786431b82325c6e98d9d0272373c589805f0dba1e8436885890b5a324c0ea803f003e01ba6cecc8f17ae2e5e252878382163712235c463191a0efc71944638f02118c3c1846b090e37541078de1022a192c66984c1096a36746f2834300c21b743d086fd172e05726f0c20f090e375466384c1096a367466083430212018436e87a10dfa057470d81291c462c82373c6d10f421b9a369c7970da60102235c78108c61e0c2358cc5022a3754669820f1c9a333c6f083d907622c9c727c05f03aa1b743d0806b0da2007c01f4de1841e01e40308d9d0dc636446f04e4d875e379a6f0c20f0686095c0ea8e011bc1378e3ee806d027e048a235c78108c637543c1864b198e16cc23583dd00f22f92235c20f07720d0c6e386e30ee21e1c38c856704ae136423585c5198607546f08d4d87623612235c3dd07ae01d41d78b2103aa330a231c20f08521e0c2318ccb08d6121c25e8beb0686042403086dd0f421bf46de8b979c3604a47118b2688d7118c2148ccb15321e0c217842b172a03f472b8beb00f238c41ee83af076216cc2018ccf164e334c24981d5104211ac6da4463841e10a43c187810c8a118c24384bd09762fb466683430212018436e87a10dfa057470d81291c462ca2231c7810c8a10a43c1863d1c9e118c2178d4d0b662e5c72b8ccc9a9b1e0431e87830852083c3228e4f08c60d0c08483d71bc610bc11e83b90f0e1c642b3825709b20714726845507ee0df446588e3046235347124e59867219f272bc12b1b55395605f8e538dc2376c0af4e4f8c8a01e471883dd085e16cc2d78b9719a203f41d88e4f1651394603c8d769c9f07546da812900d9118e5f38bed149616cc217842b169e03f4726845511ee118c20188f29c9b047c22f4e4b817e026a724c5af07ad391e0ea8db48dd31e5c3744e458112037a721c1d51c5f03040204e25832206d2711c02700ea01a26f3c5c507ad3796660864b199536765f5864b17c91c0e39b87029abb185c6ae47838f020ee41078d9d1b5e0efc3c18dd51c46379c09c86771b9e378402f86dd0f421b447128da11bc938960378589003e16b47178cc29bcf0ee47124dd58c8a191c6624daf997a192c65b47839b3a083c11e8daf0212371c36d86dd0f3e1e8437786fd0f06375c094813f1b7a12946f68b8e9b5f0ee46d78be49b7b0d0c0ae4d9d841e1e046f384291b3a32f43228cbf077210bc5c680fd1b461b8c36d86dd0ee21e7c3d087870dde1b442b384d91baa12fc5468a8f1b9e01bc58f800b003e00c4017838b06d211546de81829b3b083c1df842f1b3a2e4403086db0f3e1bbc720c0891aca037c71fc1291c7b0b3c71dc2051c73004c0374e3786d20aac31086c29c1325341024de7841e10a43c18be31972371c08483430dba1e8437e8e0900d6009c70d8b1e8f07083c1df8be70686371c08486dd0f421bf43c1806b00da009c0948de716451e0e1df878317cd38d6094815c9c132f8c3c1c109047a0214013878317c632e403083430dba1e8437e806f025238223c1c027077e2f9c1a180610dba1e8437e878300dd38ce2148c909c6312f41ec4e2f83aa00fa716c197040938ae00c80cb03c6016a714c5d30bba19aa713c3b107b138966658da11981388e1dc8cd31b42331a6f0c3b91bc22c9a710c5b303f1387e2fa866a9c3b17fc2f34e1b892a030c0af47318e2a1e843984e1985860db2709c48d088d0dbe160836e9c0b13046bb4dfb87e6) (ReplayFast.packedGroup 6 0x32ac33883b116312ebe1e08cad04262bd603a807900c22c647198bdc835b06b40f94a77801e07fa488c08b1c1e118c04582b7085208f44888a7717be329c6f185b306e632d41a584a70ffe201253bc46301160adc2148911155e29dc6f183cf0b5e084c1dc80610dc61b743b887a10f0e1b442b48567175e136426f86711b0a2bd253bc3d907ba256e2d782130772018437186dd0ee21e843c386d10ad22ebc33883b114ed244603a891117be1eb458d491180ea08f41dc821300c21b8c36e87710f421e1c368856912b612d41ea891092b7084c03086dd0f421b441dc86e30ee21e1c2b4856709b201d44ad83d70b6616bc5d784df0ce22bd657a8ca5803a0e1a5d7ccb30c8632924adc23d042601d41e981f912230dcc488895b06961c6458e4a77963a190c58b491197c2190c5ed47ad804a0d061a0805c8e330094051436984ea253215bc3690116118c1e082b71c1e29dc70881310e3203f45d647198262084407e87ad175d11ae1608188856f022c1b48463078211ac38c8911078233ac03c823d041e38143348cf7068a191c6cf8793059e01b40948131056e2eb26cfc0790ff934ae31b867c92d3058c036491187821c6453b83c104220ee46cc8da10c8a33b238cc079097a0f742d985af0e3233dc679820f068a22b47018b3e915b075443ac05f0fa734ac12b471980f2380c1088079097a0f742d785b3077201b409481310e322d043228d9e8e3308443d68cf51c8e2eba235c08b1c1e0da638c846b08c60f041b48109022a2fe21b4c4630782022c23587190fa60d0c1b4848710ea083c03086dd0f421bf40ae815f0252388c0618b3e90eb121c1a182111b9a018436e87a10dfa05740af81291c46030c59a436988c60f04235871901161f4c7288463078211ac38c808b077208441b483dd0b6638543b887870ad219143258cec86d3084423183c108d61c6404587d3068608f403a887506e6256c2d7836890eb084423183c108d61c6404587d3068608f42d98875119622b43c980eb1be921d611e871908c60f04045846b0fa60d0c10885b312b6048c0728211047a039c70b879306da25a448882c302a221d24adc8e312b6048c07387929c2f19e42c44e098da200f26eec617005e10223e9cbf918060ee46d047198e32041438c8463078211ac07e842f16a91c66235808b08c61c641e0823d09760dcc3e98ddd18051f4e1e0823d09760dcc6ee87d29bdf37bc1ea806c9bdf114447147d3842230143d6c6451b311c66231808b08d608f46f783430f5a394470b871907ba16cc1b987d28e3339441088343047a38242d985af0e3139467008e509c2f0d0c11e82111c1216cc2d783730e32047c07187930fe10b7613a833505b91c6610883c100ea0da670b821106860ee43c387190ad219141b44e09885e37d62c48339028a0a5c14e836d129a37d23d6c463011611ac6f78343047a388c72882111c1222b42d983730f5a01b2456c8e311ee22b446581510f2621341978e189ca30f0459f820f00c238ce01283409c1310bc08f436996820da467a4df58f26256a6f7c3c1180637bc7008aea9bdf08441e080251b32191402f8c050dba1e84368803f03aa3934600446b88d610a421a8109022a03f45a94ddd86861ffa6e6c3b90c96233a557c4b51aed2a762ee85130b1517be253844688d710a4235808b0bde0d0c107808b047a2a740a1813f024638841b988c50f2609d421982dc953b08f47108373153a08f4710866906e6388c21a8123118a22a447188e711c21e4c0a885af04ea2104037894d006223a43bf868511622d1c0ea8cf88bdf083c5fe823d00be1b8c3b887351c420dcc3348c0b068a191c2f74a7d84ea0b72235c08b08d610a41a1823d14f92a7621a812311c60f3c46f4a7d9c420dcc21a812311c61f4c3d6c3d311bd101e30b840688d7022c2148e21042211ac6cc45ef92ba0c04167879288d719143258bfe86d3075412b435b8942111a1a0c6dd0f421b44051c0c30079022e23180a301160ef42f781111931022e23183bd0146022c64f83bd0782326c09c8dcf162a00941098d9900c21b743d086d10bde32643218ca10cee1eb401f433d8322080a051c08b08c60f041de80a3025204e40988b9b064e03f411e806104ab37bc36d40a3821e022c6e78463077a0f041dc80a3165a2cc42148da11655028e0518463077a022c19383c104aa0cf466a8cdf0c96366219ec4630116028c12a83bd064e0cf45578ab319b2018437187710e6a01bc0098031005e37343238ce706d2377219ec4630116028c12a83bd064e0ee423583bd064e19143258ddd153a336c1ad843508660b7471d4255877a0c9c1e0842915462a9466f8d9900c218f432286e319c21dc425f871904ae07540378cdd006200bc2d683690d7e19e471b40a38116373c23183bd064e0ee453e80a31656368459840a388c60ef41938a7d07820ee412a846301160ef41938a7d067a0d041a2833b028e0f046ee8d99155a2ac403084350db61b745cf879f0f4238f437786d10146072468b4ddd877a18f46fa864b19ce12e433b80610d7e1b742d687a11bba338a6fac3bd19b612e433b80610d7e1b742d687a119ae37763688670864f08441934a7d87820ef42148cdf1b32018417186db0f3e1bbc722878e94f30f842f3493d8dd6307a467cddd0ad11eb60ea85890b5a))) (q (q (ReplayFast.packedGroup 6 0x32343c083908f4f0e9c1cd47a5885610b427785e6838714340e147a19b42017a3cfc3fd0721079e0198d9283b307640f382aa8f3b00cc034479798ae1ddc0454795805a243a3c4c1291a911e166468777806601ba3b8c07700d91da62348c9e8ebb176454e4463877a118a3a0c3bd078d19ce20e888a8c3b183467d45058c1a1412281c60d0a051826304861c8c17182c339439586f20e521c7c379071d0e4e1bc83928e6f146467f428184da0a021c8c3790721063e3a0818e8e5b1d0439645cf8f3a173a147c79d051d1bde39b86f68ddb1cdc37640098f420022383c7a10e0d1d6e3d387848e9b1e9c3d247478f4e1dda394c7a70e511c3e3d5870e8e6b1dc439a47238f121d72362c7970d891c863cb875a8e0b1e5c3a343bb8f3e0eea35cc79f0d711b263cf87688b9f1e542e743bb8e9a0eea147c723051d1b1e390828e831f1c140c740098d8e0022362c6c900111ae636280088c571ae43154d558c2a35526acc6151ab10fa61f48d78926f0b2449b4d478c2a351a49ac611126934be3088d2e928318444a0488f8c22223a314c6110c51188e3088622811f09e404746278c22189a144c2730511144e30a851299fb185c67e44038c2e100a202c6170809102630b84089a77089437545478a8e34ea307c6090c1d367e03b8d63806601aa3b7c7890edd352607c80891ac6018a4adc1e10365253602f86dd8dba1e84704493d803a0fdc27e838a922b10b44a649138c3620b2487c0191b71233e0988dce8e87079c0ec8d870e8605fa45fc2070dd5229e27384f50bcd214e1db83868f0f087437546ef885e1bba3c0c3fd01191d0e6c3807706ae1cce155802f00cd1bbe07c8b808db300a436c46e58e861e7c367805a8db300ac155456b831607fa234c207043224f2233c7370db1118e02e835b8dca1cdc3ac83c6864f1b743d086d100b7030401e405980b2002c02d425589760f720f2c64b088d06e606184a102bd038e0dc81e5193e038c2c68c8d0b2e32841e081f91935079607183bd0b3232520dcc0e30e66233c0dc84630782337c2cb8ce08373038c39988cf0b1a0d6c0dc81e507822a3412a81311bb109560dc806c83cb01b4098858d1bd906e64ad835b01c61ccc46783270b1a08f40dc83c1197a2a342c98cbb03ca0584098816b0f1e2e343c988be83cb0ee41e08cbd00be1b8c3b887870ad6136437287370ece1cd45478a8d0f0210bc65b8115088e1124233846904aa1e4c11882db059e01bc181800b006200bc13d8e2503ca0aaa12ac913114e24540b7867510a619ac04b8601121d06e61ad807112b6038c39988cf064e08f465c8b2d004a06e4094813104a906e61dc8cdf064e01c4596805f0dc61dc43c3856b09b21b743d086d10dca1cdc3b38735047a1bbc217810f19aa111c2248d49038a093c0e68305060230e413d82cf0f2606c60dc800f0361256e1ad873301c6233c2c6863d12b612fc6cf8da31c3e0f0465e8a8d151e164c70a8cba9c3f368c2c68aa3154a337c2c98cdd1c2b01b409b81351c6d368e018806a9b3f08f439980e3119e0d6c4ad84bf0c7a0c9c2c68d9f02520584098816b0d7e19d416e879304aa0f045c688bf81fa231412488be84ab2e6c6d180fd04a9367e39980e3119e256c2c68d9f078210bc3c0ca8d0f01367e39980e3119e256c21786ef954616343c0435b81c61ccc46786ef12b6367c1e0835b19a937b65518dd98f1e37e2589c5fd0cd50d6e1e08bf1021a0c9c1ad8b129b5f0f8c21d4d9f919e256c1938cb917c632dc247810d1927111c3b2ce150ec92f6e09d82aa92b736bc1e08cd50c96337a4a6c42b0bcd1e3e4a685888ddf1ccc07188cf1bb204a44ad83c117e20c9c11e8b1302121b6c3cf86ef1bda1e3a4adc8cf064e2f8c65c81291b8e042436e87a10dfa12546de48cf877a0efc2cc8cca8e671ccc70688ce83db07b41554725851e1d04392473381c608f421488cf00e2256c3348463077a2f6c0878c93064e367c6fa8793059e0c043998e158f12384637080609beb23340b9895c9b3f0ef4649824f068a2ccc03080250dca1b7439b87a10ece1b4422384491a93106401d4af58d7e387c36048cf8852038c2c6823d12b6118c1de88cf06860c9c5ed810d15e9324e323864b19cd2f6e66c859719b52bd61b98dd7027e048c462879306d216224adc0e30b1a07e2378c7a10de11c0664987008203256c080810d16a1256e5f780f517311d866a4876086b71b9439b876706b524460948e3a8c3f187c36148cf97ea165c5fb446388c632f42d08cd288c7165c2cc8cbe856f127c22340e3856e022c23183c101c6233c4ad891115ea328c07f8b85175f04c40364af581f210bc5c24911878224424adc07912232f74079810b170a10bc65148cf81c60adc0458e0f085210d446780f302162e0a467cbdb01fe2d32071c2b70116118c48883c1195a0ee41098baf19462bd4071895b090e13046578643119d256e1ee8e0512b60f62071cca3195a084c11e83b900c21b8c3b887870ad2190c65785b30fba1fe4091879301c601b257ac21307822bd25d7c3c1195a084c5d78d9f097a38c41ee85af19560ec458c8def8ce2378e0308dcd8da236863d086dc9b3f2ebc1e08cad042608f45ee80610dba1e8437e8d9f090e12ec6578373069638d46f74d9f8426018436e87a10da20f041ee83d90b5e) (ReplayFast.packedGroup 6 0x20aa76fc01303693b762c485330b153b6e1f98e4a9db303343da4ed78112026a76ac02d1a213b1606687c29d3713ec74d4c9d83a2345a62bc6d1183f36846c54443891a110a53fc09b14f7017433686e09117082c02f44db81fe037a234c19709ad075e2fd8ec481cf11a426d80e703ae1d0e2798d8483af039c1d984da81cf136c53d8a7f116a136c038802703ae039c53d8a7f00a6016400c8c1f0e86315c105888b00cd1d0e0388742993718d416e4c8d87fa27020ebc4db14f629fc0eb88b5819611aa3c0c1391b9d11ae0388da31b0e373a0ebc4db08d6326476a8c5714f629fc0eb8c1f04161e02459c0711c051e0626d80e700e204441f987850dc2349c64d8445090e06020ebc01b00e2009c0eb80508ddf1404296446b88d23b5462b8c9d09b6039c00d83a7191a1e04235804f0196032476b8c1f039e22cc6ae86ef11693b5e00d84fb127a0a24712446b94fe29ec07384db1daa006c038802700a23b5c4598da303e211342354ed780e2009c0ebc1d703c6361c0334ed589b6009c6d94ed38a020e82768c5c10cae15f2750c63d088538762808586962b1c143b148b388d229ec53f8ea90715136e2348b151c3a22cc7508c5709b632647698c8d006629ec53f84f31d860e0c60f83eb041607343c281110dc61b846c88d271d1e16342dc84491da21112769c4db19323a8462b84691d86307c10581cd06ae1e12768c2570d3e328226dc46914f629fc26d8ecf80660e7428484f307063b2e1fb891489b7136c6464ea188d229fc53d85bd0e8d22ce70e8ecb19323a842348b15193a315c0ea8ec303e6039c08888b29d43367c75084689d972c542348ecb18ae3af469d8c1e9d97367c7654ecd9a8e161a765cc8d09b62c52764c2210af53b1e2d287aa9d8b0afc3134ec389f63292760c20b039a3afe74c8d169d5b0afc1444e1d9c3a0e947564ebd841607347584ebb844a06ca752c20b1d493ae6193805e9d6f08840ff4eb58006340a759c6510bcd3ab664e8e1d162a367c62b81d51d5a307c1058eb180be3abe36f8d6b1c5d3ab669d8468993704e40988c9b170203fc7284eab826201ba754c4eb09f22452753c4370bcd1de6229857e8e8f01dc3b88da3026e04d46c389e706ca09a2271c7790e8e138a74ec5771d2f197448a4e1d962a3234012846914f629fc70e8c1f076e13cc2d285771d2e18cc74e8c571d4b07346b74e9d80ee1dc409b8139026a16244f38e150cf9136e26d8e9c9d473a643384ea180ee1dc42d58da3027204c42c385890a2618dc2f1843a9d3f04a46b2c0f91ac938762348a7b14fe13ec00e838b076e1694274857707c6387236ec0250222030436e805c9d3b00943c086e507213a6e1158e7e9d33373402f4e6d844239b274bc2070af5039e07380271d053a561fe89269d270ff44074e919b42018a743c6570aed04661d384fb1b09039e58a846901ce08841128c57183e04647438c8c9d1f0e94279839d07360e0c2bb850907c238763198e1c8233046407780630dbe3a366b58d189d1718f42bb4e89803a13ec1c54e8780663a0e035816100dd39de354866681cf39dc019820100de039c7324e7d89e639f273bc4691cee307c58a811901de32340128e8318ae0734742cd6d00c53a0e2348e77183e15ac2348e6d193a2c540e8811908d23a0c0d084d91cfd3a0e08c80ef0e121b7c0314e8187c2101273fc5ab0af539f62d2857a9cf701dc6d6cdad03fd39e61038e77803a13ec0c88e73036e06cc15d82889a13032c6844e6b9bfa017208cc20708d239ac60f820b18ae07fc73685ab0402003c2be86351ce60464133826300fa34cc0738a7c86af1b7c6b58d16823318d41ab836b14fa04643334e6b840e007427d8e6b1ce615fc2bd85a70cce18d419e4e6b840e39aa73ac76f0e9139ce27c857f0bfe0e2a738c5ff0ccd39be68a86ce9cdb16f4279857a9cd7007427d857f08ba0e2a67dc5ad19f539a60448e6781f6036a732c63b05b9398e05780b3002d398632185970ad9397e1c28e5d8c0613fa728c4890889391e01680168ad3190c2cb85689c6f0e140298d3d073538d60c58dca9bd7073401f4c9f87fa1b3c68a83908f2f1c843b14469993e11a471a87970272326c1e08c8d006636cc62b85931b2632723cbcc9f08d238d43b88c570b26038c0f38c9c89d3064c2744769834a025c01d473b8eb61de2234c7691932327c2348e350e7604e40988c9b17020f0407f8c8d006601840988b8102521b6c68380dd1b6637aa39ec73d069d1cee3cb8e348e531ca439d4e35993e11a43b48c991c6a04a40988b8101fe38dc36d80609c6f1da464c80ff1a0e037416782050df2004c6d94e358ed2326464f877118ae084c3c28c9f0ed232643b88c570db61b7c3708d151ad6349c6e78b1500de007c0198c8d0ce2327471b8e35194204443b48c99088e1da424f8c989c6f190c6508e358b5a387e2c38501072538561b585b504d1382628784d69bdb13bc27e85e68b9f0fbc2e74dd987660e226dcc6770d7d35e6244844699ff03240ec43958a020e523c2c11100c11da664f87850ed2315c109888a99f719dc2c147698f0a1da409c8c9b0782367c64647858ed210a464d83c10f091e5e3b88796953b084c02f44e989d2141c26b47ab8a16161a3b4c7690f56222e098878917011eae3b4805f0db63454037801f0066)) (q (ReplayFast.packedGroup 6 0x195409786570a6a10ac21680c90716059c7c08dec825f16b42838e2d1229032632a8657085e003c00e80c90c2a22340ff8369025e08c20b3c4ff09a603262c386ab0b15010e049842b085e032400d808f02ce0e2c1c280430766243c00b819702e2195c32a84fe82e314d40238093085a10bc22f89c113be05c436185a70df1059e217842b01260324047801b019614ac023845307ee1b6435e81671b9d1b6630986790f1e1b6400b452b84ea175c29541798b6638140bc86c30cb608c229ac11d0cb6117a18dc11d06c6196c18d450789ce141a023c04701260b2c31485ad0c223dbc29a85869edf141c48a82750a553cbe32b8f7a8a0f141c234404781260b2c32a85f90bee117c08e842d085e0e0c1c5800f008e03441508e9594fa08123aac6f30ea9350602f859106b5277e1b4862d0d7927061b585b50d8507ee2d3857c812710bc2168093023a07ea272c4e5122902c605880169253100c441481190221f9429088148f1f09dc0cb89148a573e0444641fb9d063cbc00580130066009c01881ff040a09d41b48a7d0f1e162c14985a70b5a351c118851303ee06d42e98288812710b42178f8101263dc47b786571ef639944e0888c812735041b1865b0312060c22f807900e20194094813507ee196c10f8223044e3e04103888d04ea0c240fd89150a5610ac21484050f423e141db81f30126277c4948b07165a2c7c57c81cf1d2924a62148f8513be0edc0f9842f11061ac42c384d3125212446a48ad693bf0edc5978b3d13be2c92049c42b085210143d0809313b13e162d68f838a0e161a4ecc42f08523e144ec8f829f0b35245d849d99a9227623d0c50f0741024e215851508be10bc1db808f002e0e04234858101263e142c981d50b3e1e8465e86d11a2d3e167c28d4916f53e162c88d4916e514ae21784290b121af42c5858d0b5a1864280850f0a563e127c3c02500b53e166a48b9f1e1e2e523bec6f31c2114ae7c18f850a561e843be452b8a5614bc26f81d51a922d727c2c7a10efa14ac26f8d4915953e0e02f8f831b421d446a488ed17393e0e6a48baa9f031854309858a9a8310ac21781ff0402004c13b819700d601bc0b58e650cb60c7c22f8607122a350430886bc9eff181c14547fb8436086460647f78fee317c10a8c188fef083c1058c268feb1fdc3fa84110ff5270632a860308bd26f619a8204911317e43144883910626f44428411111126f620a8413138d220e4de8883083a27024e1c2910c5124a64e189290a4a2712476c49111970efc1e5409391da261404988869193084c46588c90ac623327bec1d5039e2c027bdc5a70aed3be62f68ef88f1b1e6c3c647a386f6117a393c7270f453de6294851f13a138b630a86130b0500d601a839c93bf0ff424889bc93b32de42cc8b9c911b08147168277122919ce446867313b2104c20789de93b3276c20c89e28ce7106c339841513b114de29b8d469eef1b6402b4f759eea3ddc4e5852713a53dde292852913993dd649789310a4624aa7b9c59f0e813dc6216842f1e5e3dbc73286f89edf060c3168e3a9edb01fc7024f6b8b660f5a7b4c3f31ec53d9e2cc83c88abf157c1dd4f658cee04ba7b1c1111b1e3d227b0cd731b153d7e016839a9ebb12441e24f5b893a0f127acc0f3042601827abc0eb04093d566ed815a9ea70b1c0fa4e37803638da7a8c3f31ca13d3e09880689e9b35c41e44133826603e45b44f4b8ea236847a4c11100b90e4601283909dab04dc03643ad875a3b527a3c5471a260e22447c6c10d7e17d44474f1189be3c427a2c4bd07b918b61978a7c8c1718b43054f438c0218d453e82931a760a1a192c325069d3d066ad846c9e7f16643a04f3d8c6219f279dc5bb07ad256e00e819109ee256a429c01d10a53ce610c805e9e6f16ac2c34f3580be35b60018d6c9e670864798c4df1a053cbe6d98771002604c473282049e5b1c143a0473b8e76140a3a3c5b10e8d3cae01783589a9f18246a7834c9e373ca46b88f1a9b1f37f46c74f2982160172793cd6b0e313c9678c83c49e4718442a84f21827201a278fcda11e3e1d441e24f1f804a1b6c36f8d151ad60e44209803c9e3b030404d4f1b894a0f1278cc4670eb13c5e33b84849e2b0ef478a846290a713ec4294f13877a3c3c3d08f128e0b1c143a94f13804a1b443a28f129e2b009402e86db0dbe34546b58f138726147c68b4f118ace3416682805e9e1f1d04786cd7100bd0d9609c877083bf01dc3b88d8706ca077c1304f0b89a60e72784cd9104ad3c1e001803e9e0b05040344f03802607fa780c00100753bfe26985e69dfb10cc2188ef08e870ecc3a14efb8c86129c2254ef98562182277bc09b000200f277ac0891dd138de01383a71c6d1c8e39187488e031c040ad4ef3887210dc778c4eb09f2179a166c619059936266c480529ddf0ff44df4eed89b2340a75dc0b5081107b60ee81ec8edb03cc095846f0ed61db4378870501b600041c846ed8dda1d9a72dc1911d753266207815a97b305040a182aa81cf123c222408d811a32640738bd91703042c02e86e11a4e128472d408d81ce2f64081805d085e1b6c6838b8101ce2f640448ee90119327e38c80250782327a62bcc570e313bae14981449dd304ac06d4ee782060d02772c02f00620aaa771c01d087210dc6f6838a97b704f45ed4ee1899a) (ReplayFast.packedGroup 6 0x3f9404683bd1d9e08ac65a8a8984322a227f2c76918c201ec2b54769845632d454e8dcd1b4232cc3a88f3f19423f8c3b48c289fc70ebc377456b845632d42b5808d1ac6325c7f0821918521e1c1098c609fc30ef4767cf1f00bd1bbe27b8ca48ad73b3c68d8ecf045632d4659856b1852329426c83db1e32163463081d5153a37343718c970d961bbc79dc03307393c662db83da9d9f08ac65a83a3075e325c6598dcd1d9e31826e6c6711b9a2a72767c56b15131e1c614456b845632d40e8856a8e970de41e083ba88cf13641c1422b951232bc767874b08ce08ac7c38c969d9f08ac64b8cfd804a1e7a544ca89085232a2545c3af1e752a2611586dd192d246e1d784f3070d1e3e01285718db634543cf422b845632a42b8808d0ef312747b445718b520e8c1ed807904560e8c3bc8ec319520f5c6148c61039a00e45458a8917c2042c0198e8f073607cc1f3847519fa049c05e883a845708ac1d185710ef3170c2ddc07b07b515c67f0822b074615c422683d68ae308ac1d18ec3185231840e68fe10ef2030401c85bb0ae207cc1c3800b10be0e6c2148d3c8ef330a401c87790b8616ec63081f319660754105891a8ef30f5c22b857c84573f842158a8b151208ac65983a51d9d08ae3c781d503a2318461484fb04561de23c7c08d15162a242168ef11c5e3c642148453195e15dc1df84910f1d3f867448fe1185232cc0e88fe31eba02347178d6b0ea6059c2148cae9fc72a2c5448ea89fc30e9427983829ccb006c1d3838481d703ac7324fdf89320f127edc3e108053f662c887409e6716dc1d883da8ad706642ae8f330ad608c44648f3580e62c72464cf3304323cd23f1cd6b1e0d1da610c81990aba08f4118876907620ebc58e81f3196607343f1859307a624723b4cfd9195204444648fd9195206642ae823d0462086403186e30dbe1b843868d6b1a4e1da465981cf1fb51da62d783d7090e11141f583850016006c6c98b1d192e07340128768919315747ec86691952066411e823109b2137c65985af075e0f6c1eb811111923f760ba81269fb306642ae823d046208647ec8b1d039a3f7402f86e30e1a3f6c26f8cb30b5e0ebc08183d7097a2f827eecfd9163a07340cc855d047a08c410c80630dc61c347ed84d909be32cc2d783af07ae0e0c22b845911913f6e2b581a09fb30ec47ec8be100fe38c27ecc3b10036051c6c44b8b886a2e2a6a7c213041632d47618c288ebb082c031473d8eba29f238dc73d0e363be23cfc3c10f3d17b6317864c85670acc29485ed0d46353a7ebc54b112d1cf62f68280851f0a3c34f873c9a0334040d1477d8efa399a7eac2bb0c0a06bc1454fd38752344215fc5fb057d3f4606a8932857f0afc3144fcf857e17ec1434dff9bfe1b827e6c5b71e893f2e2e086590af93f266b5803a9f8f198c2be4805900a18ac4144fc58bf20dda7e1c31306e53f0608580609f7f01e47184fbd855607f616a81fc9f771b7c7dccd6b1c851c7e010871e9f6f121c4b94fb58066005a7d9c07907b13e867d082049f6335ac02d4faf820e343a7cdc3451f353eb615281ee9f5712dc1ec4fa9817e056a770c6471dc13e9e7d283cc80e7009c039806a83bf368c0ef4fa5983e1d427d1c02d07393e866a2858a9f3f02f401d4f9d8e823c6468b4239864608e27cdc647060136f60868dbc9f33088c3754f97806634427cac22f1dbd3e4e7a68f489f2301bc0b6806a9f1f122c465432980360e22137c26f06521c927c6c0330a1e0e727c5c59f07993e2616b82009f0b16ec1ed4f79844a0cf2711c4291a55362603a80271b12388a7b8c4a907893dbe1d98d849ebb0e8c1c14edf83220b5c1014e6b804a0e4a712c4b107b1365e1a5873e9ae7042c3d649df816a10124ecc3a3070927062238e6b0ecd266e25a85bf07ad265e2ff83f88db312ac06186d90799264e09c879c92ff358402e45798cb215e24bac10b12e7363c03049318b3e094a491c3a5194924860248d7a921f166c1e643cb89520f2a486c0cd0ce50dbe12f836e9023009401e471f80461c7a3cdce2504611e3e2c683c88e7f12b40af4713878a081c78647119ae6017211dc02304751b6678c80408da700cc1cd40d385420a4c06946ab9e4a00f232ac00b1dbd187e094806e8c1f0ef42efc4ab078914ae00a81b48703006c1c543518da61b7a195c10f042a018a192c457063b17fc332404f809e15341db431b8b3216546304309880a19ca136cded046b00741c541799ef224c428e892c82cf0efc7ae40df81121df406f412f84ea09cc18d40c98caa187a052c11d0639024e389873e808f07540e88a52808714ac02380930192114c1fb80a50702010c14c82c3122a1b0c35e858108d1010e052800b008614ac04980d1054a0aa46cb40a58a5603241fb812f008e114c4e08429012634f422a8043085a10bc33f8f81111a1e3c48a89df014e07fc16f8363044e0344103822302f20c2436186bd055a0b1c2c0846906f602940c2812910222762052c14702ca02944bb8975082225ca052c60f02ce02941228171932a266c2088992814b24344918921124e24b4195832504da02940de85de82cf183c0b3890d1242249c496832b04da02940de823882cf06ec11a87110e1e1e6c39c835112fe266c4cb85211df10326064817081570da42c540a78156029c00b40c98a56)))) (q (q (q (ReplayFast.packedGroup 6 0xec46c4419b91fe22ec0cd88d8a163041413f8098a15f0ff44f040ad815a1022856c27f03453d862558f609a03043c13f8d0100c52e0e07c8b82a11f042c847436b86d612fc0c4426b845a09aa855c0a9028909ae2e0826a9e67129479950a9894e3352853c10301f22d3a852c2f11199355e6ab810b01e62b52851c17913a6273c290892ea143043c07c8ace9ba70d1c6e9509f868e0c02399c4a90e65427624f8732a137426c084811517f9426e5ef810b194d42660c586b8875700b41d5839a92ab09fc4aa5097821e2c6a7fdcffb166a125c59d5095844215f2849c22d0af53c7e1de8f1e8af308b42bc5091832a0812847c0f3174d42365fe80ff16b11c3e6d087510bbd08ce3878232a11716f47f84d579aae2ba2844c3330b11155630a86110aa909ae1b0826a86a704fc034426186a6098212ac5cb04a9421e1fe8c04a10b1c646184e399c7207fa841cd150db541fe83f81fe9f4b3e947ef508186c2098a83fc2050b12087c31c82dca0fb34541c8507b822a03f45cc5079840e39ea234c50f08d141de10f8262a0eb087c0ff50739a4e1122838c8e30d32240a7e6c0831f9941be321882ea0db087c13046c18c22184c360506b88be3f1436150698b8e142c835803520d2279a835c5c70a1634442aa8035006e188415590698cf21612833c50b1b6d41962c48429085a3962831c4bb1ed5404e08585ee910b03cc09590128bdf190c2f747c3910e1f0c1ea8884a0c312ec6f34a919ffa2a4282fc3691c750d460e683511115417624a824a9933102c64c505b891e111a82cc5ad0cee0d8c35f505781122dca82ac0851ac525fe079897f1dd1414e82781fea0a3064c00b504f85ae08c2826c52711fd3ba60798ee8a097086445f8c0ea093385c1555047823a117a822c20b1865410e07c8bb0a08303e44ad8adaa07f081c6d6503d9a0e001406d503b818203ec04d47058e0a1e7a81cc2110c9615b202cc1ed1a120162055c19101561baa81bc1390eed40d61b486f8a0671d4c4764f118cb61b0a065c02700e211ac00c80cb1e2140c600080a28ec3192c3b0502f8de23ba2816c44508e1404605f90108157088c0558204a05700bc0a250299e4a1c62791c5891e4601ba813c12908e54096783819ea04709fc0cf50218326135a80fc01f0c3d407609480dca037007c03544e3899e138c28142838322088c14181b6a03319bc2c540e1802a021c070501784e609dc0da4285877a0efc63341a983520aec18b8284a02b009c037491f87fa0e3a19ac29f0289092e1fe900e8483092c120891e815f02bc19a4dcb8b22165464440e19b9603823b0c15f0ec2112a222c66f0b1103de07b84448287050c03741c3832a070a809c34b09360572808c10502bd403e095846ea01b0b5c0a24335866a03a40a2500b8696095a804c10902b9401e01380191b35401607c810302222d4a801c109022a2fba782c02f1e09400607f84469fff0d7c18f4ffd8c2a185c01983a09ff7122c2518b409ff30ef41df8b22816701dc7068ed50b56162405982670bc20dac33e4f0d9e1a0f1a7fbc48b094630127fac11117f53fce30a83a09fe308b47e340e78216039a7f3c5c103f13dfe5698ed716593d0e09580dc9e6b2ef407f8b489e6712642578cec9e4704a433784729e23078c0284ea788723a9a501c0f900b90c2e0db830b0afd232e24c88ca8e67186c21346059e9a0172143c605050d09966c3873281673cdc035858904ca099c03680b306720b045014edf8cb23cf2722c6151e451fee2858f3683b301f40ec476d87821db2159c24f05651df607f877c81bf03e406f471b84323c42158c2b10e3509c610987fa808712fc021418f84e2063a115c2270455256e1118ede8a6b12fc29a421d843a256a185c30b1e85353e07d8e44857b0af47bf4cff815a35721f4c61707d124de2fb8936996b16ac2be4837906a203434c8836995f198c2bf4ca99ab611ca650c20703fd318625183c897c313dc6be4b8b874e361258ec5930acd1d561de8e6a83b307640298cff00a9076601580291a12076402c41fd843e07f2115c2d5040102061158b1d0eaa328400d83b1195e0e141f58ca900fe02045f08c611a9e040c05f80630dbe1ba404d8089171532a63aa8ca1195e08ac58e83b11f560f642588ca90222049c3ea4caf996a32a40888caf1ea232d465487671bfa3d2265ac755194208ac58e801b07620e14226807507b132ce24a8c9787fa0f042374c2989620f7260fc0811e651d563aa8be104562c7460f875100e2009c7908fe6983f08ac58e8da100e631844458a9d185234ec65a47558eaa31841158f348eab307c3a884ab04562c747c583c519660ef41d68c968e7312ac7d4471f9fbe1d5476b434f8e3e1ce41a74fef80f23fb62d483dc9fd70d4402f4fe9877e122c1e24fe782ce32ba7efc3bf1fbd3bd603d8d629daf03c477a4a8981e23b5a3b4c3a307b515ae3e4841510410c6e2fc862284570c6c2b5822b196a01ec6308a9d0dbe35ac3b48be1018601040ea81cd19663f8c6144769863601e42b5431b845632d40468a8918c20c6c54e8da10ea21da44768cae8ed32a243b48c97007215ac0198fe59b620212544c22b196a3f94544805e9fcb02341158cb50ad61da464b8da10ea21b7c6b58fe50b2232cc6c9801f00b53f961e684ab00ee2f823b4c76918c2) (ReplayFast.packedGroup 6 0xf1a1e5c07902650eee09983cb077601e45e043bb886a2da41e583bb0dc2376c36f8d6b026601d403d8aff182e12cc4cd8c510696439a259c3a321090f2e61d842918860eec6d0875106a63d6a1ddc4291e92310a18ac3b11c4904ce18a813302062f02099c3cb18860c5407783bb182e12cc0878c2506be04cc0c243cb82220c561dd8c1706a60c54627855f087e30ec02e8da10ea210a462183cb0b2a31821e5c3bb182e157c21f8c3b00ba36843a890ed06a616342da83cb18a1157e21a8b690776305c6188561187616dc2af8c290da2310c6d090dc8ac30c54627805d06a636843a883c70b1a1654876455f8776305c2db8c1f07ba2bfc25b8719178110fe2db8768862b0eec60b85ab212a0eec60b82210c7a10fc1dd8c170b56298452f8e7f0fa21fe42fe8435085218cc77f8b691886199c62890eb062a1a9c3f8443f8776305c5308a5f040e3bf473f43bb94c2297c2148c43022210fc21a8b6907763bf42af8061040e15fc77f863d1b7231422afc6e11b42349c3a8844921e63a2a1ddc4291886157c8708bc1022210fc3eb87b1047a0d4c627821300c21f444b986db0dc208c424383bb1a4e112431e85610c861f6c62886030cee0d8c0c483770d7910fe2148c43022210a4621855f21c22f045308a5f1e42136477e8c4f042601843718d7f1cc2314470284b918761f642cc843f0ad93c861f5838b00163c822afc4291886298452f855f040e084c6278f491b421d448798efd0af5157e2148c43086a2da4077835300c236843a890fb0abe16341e38c3b155e313c62886431b73127c875455fa1f6313c07784291886018436d843516d243845e0823d06a643f487f855f06261ecc628859720dd1ece25c8db88abf1ecc3fc855f0ff943fe6278c250462192c3fe50fd989e08f431e90eb090e0f7461d85990ff20c6411850fb81de10a462180611b421d4421a8b6921e643ec2bb863d21d6121c7f68c3b094643b287dca6114be3bf2879c3530b1a16a42d38c3b18c2314277fc431086619dc2d381fb0af6160c3298efea1c343cc5578c510852310c44290e1189d43ce2148c4306a63c6c61d502d9b423ca2809c6770b4e16226fec65903f522161098fc10dc2349c8094569896a3daa1a9cdfd21e631241df8c3b074643cc62483bf187637f4019806b00f6305c1a98c4f153a1b6c364877702521b4c1fd8569090e0f548164569a1e631241df8c3b1bfa00cc035807b182e0d4c6278a9d0dc2376c3718d7f042601e45e083b91ed631442b48885188610bc5b450f7890e3daa879cdfd06a643cc87b8bc10852310c7c690fb15fd3e3687c83a71f1943ee0858c3b094a431c79450f99716397473250f7a1e630ec6fe803306a6313c6d98c17153a16646d08751079a127487850f580f2264a879cdfd21e60e8c3ce83d908f61b4a879c079178210a45c08c429bfb30c41e08c4921e230c46fe8353077a30ec2d98c51189e190c2db8c170b1a36ea068c2c301a137f661883bd18760f046248dfd178201e425b83dc9bfb37f46184e339c0230ea6fece3318860ef461d83c118920d4c62790f3096a314480987678ece37f479450f39c66310c1de8c3b078231241a98c4f07720f7403d8c171e52084c3718d7f0ad243b60fc8c509c670ef461d83c118920d4c6278c2900f201d403d8bc115fe305c7198a9c86a743b45e0835318620f041de8c491876438403a8aff1ae643c62148c42a1c316a45308a5f07ba30a42438c43086a3bf45b485770c7a43aa1a9c35318920efc61d85a921da2f045308a5f21d22da421784370872310c0858f290dc2349c82d863d1b573bc42bb4353a1da2f045308a5f06a643bc2148c431b5616ac219843121c202126d5c10b00ea01ec2df8aff182e3144794834b0dc2376c0dc4353a1da2f04019835316d21e740948daaa1df1ddc2408588a1db43bc8768c3aa1df01e48778d63186143be1e08c49096e3fb2876c3bd077e30c481b8c48a1d740043b38dfd21b943a676b80f31a0e1bec7008de515fd439e07984290372310a0e0c1c109aa144a2a1c5431a5d439627d8d4ca1c7438c87289a50d2227da872c68f0d4e26e2871c6a30d421a244d4480b8d02202a870cef117153fd60818ff4a1bf195c0fd50dd81fe017286dc0fd041e018a7dac5f90c4d3cb6796875484f3164410c871b07723c3213bc27704f23ed286cc5990799435e289858aa1ab13cc2bb48418b3e34b20a8c207040505362cf81d51f3905260a68151029223820a6c87d029a210239cc1290e7109d613b82750409434e2558fa68edf0ef43b750c7817a431c370497f89561c421a0c97f01e600041a04e4784ee09e47234fb19f621d4a101c27704ea080a6c4c0271b1143460758776a19f074402047018e020102866c4d921970fac1c450c9874a1bba863cddb02b643160948776a187336c2478ce09a5304a46f044f19a52112a272c4f109c943061db8ca4a17f24f485ec01d21771e941c54f1186c23c4285cc49d1e9a1e12814c12b1a911dbe25590288e931d243b7846ca13f191484f50b78e32086474c4f5582063d5285ac61b07fa278a7aacf551b1542ce6d0875102cd1bde37b8ed69eab1b842558f548c1f362c6d087510c1d403e08887851fab34a47a84d898036366a3b9c22104011bde80786f70ee51c3e387805e91ff3f5418f48d98036)) (q (ReplayFast.packedGroup 6 0x32c41d181d51d7e3252138c083117e09c24afca031c02023221fc4a112e5020e501808d010610fc03d8c9517be2c6458d8a03011a327c38c811f0da236847948ca70b6e30a221fca03011a10fc501807b0119020e501808d0106257c6b18c9492bf280c0468b191636020c372895e9633280c60f808c950f36843a88f5a950b36843a88f8a94072a1454083bf09220f143a88da1085e280c5c44a858ef2329a541cf1f00b92a06214811e92bf383408f44658782280c2b086db08ca41f2498c3c1004a199e2488666908b368c76a82648fff0d2c2ce87fe8ffb084c2cc8dc4851f04fc80a411f851e01cc62d811f150e2a0c3fe87511b42222c61180cb1b162f7208fc28f023e02342cf8599189232aa3fec28f023e02343a08ddf19222f7436cc0711c6d1aae1058f0c8b97151440944ff820e3b6a147c4ff051e3d24651428f851e32b435585cb051e32b427f805f040e2a1c541888b18b63adc2bf81971d2d172e1478cad150e2a0c75444ff89fe308c1478d3b195916f60c98e0889ff1b7c6b588d909fe082c62d807717ba1b641058c5b16320a3c65681d11cda32aa27fc6df1ad60a3c65688d91632047c5438a8309fe007c0128c910b962f7404286d903a232ac2de8e8e8db337a458c45cb89fe007c0378eab025235245c244ff8dbe35ac58c88d9007e073462d807701462f72278c1cd0db10a3e14782130432172c62d428f9632047c0468a871506017c14785990b2a164462d8081195613fc1d29068851f047c046828f11b2017c6d08751079a01dc2558bdc851f236408f808d1632017c6d087510dbe35ac5408a85010a316c0a384f1195624c445681d51f163c341918d6f008236ec0118021056a0a3a278c11f1b421d44278808c8d5734ec611467180d6368c79545cb8f0e308a278c74109e113fe78f8c9089e3079c64843b5877a1aaa1d4c5e309fd058e1d78d1a823f13c465583b51632058c08f8fe31c9a308c260835101862f7208fc3a919220ed458c811f1946172c6b98bdc8b9702042788cab02c608f408f8ca3093e0ebc7f185cb18462a2c105823112bd172e0408163023e328c2e58cad0cd2165c321881707aa27522e5c4f1195601e47c243a989e232ac1d485c99a22142c0058035070913c61da8b1902c6047c65184f1195a084c2c98a9d1b9a1b8c6488d7f0746172400e8ca5070a13641f5856d1cc221140408bdd09823daa2e4c163195a164c58c81d50a2a08f408f8ca3184607cc11884df123a39842d9808089e30ed458c816303aa16a42e48c2309e2222c2ce86df010235ac3388c9107460f5c2608de917b917262d483b51632058c0ea8ec309f60e8c2bd8c91040e3afa278c5a9076a2c640b181d50a2a08f461181f311161b7c6b5867119220e8c49743b589e22f7403f85c909e22f747b6808100fe0ed465585cb02c608f408f8cad0cd2084c3fe8231076238ac6b48c3089e313c465683b1188513c608f8ca30216172c0b184a10762006c872838518460fac278888a876b0ed4624c74319590ed61da8c4317ba01fc68d4c4382c6084c2e5811f1946042c7e086e11a4e006c6df83848b970ec400d838507d6047c65181630b962f740858845195a4394611820b0b523edc1eb4845823e328c08581630426190c04090f712e5172e08f8ca300fe172465686431eda02022e4c3b11a1505a62ce900a82c7316c03d816317ba047c651816919223c641d88d73163105a61d1876907b2172c26341638106058c65585c9075e0f6a0b1c0831ac601cc58c85150106047c651811101820fcc2db87711b460f740b1858702d2144c4228c3b8bc6174c1fc4c318c3620ca0c0c07f030130961d78e48823f047c5ee807911b1305e1d18e30978316bc7a248d980d6004c03680eb04091cfe1a580c30e7d047e2178b85028e047c0788147017e236458c80cd0f6a01ec62d8bc10cda2a241f58c170dbe35ac38c8c910746210a60bc0631eb2082c6568e8918452f0607886e10daa018c7ac8719041632b46488c2307463b0a5b4c07b00d500d61cc80351d0106061d88e3081a30604068818495ff087c7c44a618426411219ec2230679297e0888c928fef186c2c789d284e309c43fb499b8416084c62247f98fae34c43f8c7d70fe11f6e3fc8d310fae1f6a3fcc6890d221a0c4db47f18d3a282a3ebc6a30d1a1f5a3edc6890d0226ca3ebc69914111796340868b134d0a7614e85e508091c1624a8fa886a73d240888fd482671c1461d813318921f5c57f8353074630c4372c0250dca33f21a9c70518761f6c5e080790fae2bfc0998c4906a638c46218d63022230c402e83fd20fa1b6a3edc705187604cc62490e916d212547b4842f18851f5e7198705826631243828c430fa312447b44705826631242178b6909220d4c07c87108ccf1c141e245619aca3584501455f8f3e39d465944b38206352c6c543bb80ee3852099c35302660eec60b807b00ee01cc61d8bc115fe12cc2558f25014512ce1dd8c17026601ec03b8bc100e62bfc61d801f004a01bc618813f16d203cc25590c700b90f2e2c585870cee17321ddc3bb189e084c1e58c3b0b320d4c21490b918850f2e1e58aff076204cc03f856117810f2e2af83cb0776313c109805f0dbe35ac5e084b30ac30eec627856918a22214878455f8776313c109805f1b421d441a98c3b0b32) (ReplayFast.packedGroup 6 0xb1e6a684d321f107762e181ab0746251c03d847c835716dc2dd41a78946243a0b7c77916a502de1d78386816316341e640a78082105429740598d523cf202ac5fb1d59014e0b782c71242069c0d580a6805702dc058402980a600ac014805880a7014c02a81dd1a112c4631e89c0931709fc4c54b0382621dc253ac49d138129ce86e86df0dd227fe044844a93fb01e41ed47f98fb61fe44dd49c38bae270a4a5c29d074124ae07c8b7691ef252c47c892b11ed252e4a589070d36240a4a5c6a112952746199867c939f423c84649cd9336304a4e5c0f9174d2726217842b011d1e463c889c902162d5a4e4c0ff0f2117b65fc80f317450aae31782ab0bd91cde34b86851211149e6aa87370a4d260e2488d94802b03b400a820492171a2c485495f91f223ec34088fc92971a5c482492b8d2a24aa496c10f02222e0a35dc6110c261aea495c9070d4223ea39bc73713a2148c4e74527939a272428e89ca88bb11744a589ff0a4e27f237dc6fb1256147c4e4492b92561bee28b852512590b1e163892100923eb2225c3f32075108e0888f148567341c37d8704837323640dc80710566316403a808d178e12947b441b983720234159895e83732c0c1598c5913063ca408586df0dc235ac3908ddb1a4e29cc62a83a30da60fec25080c3037229d462e83f301ce112c211811f0d320204540c4b51c9929d6020842103a20fac606801d13b129ce58182b318b235cc4c149fb893e190c800498380f22f1a4bec6431c250ace159807512f90ace540897d00f22f1c58182b3193e3152159c97d00f20e8c36983fb178e2c0c05e81031b163b9c36f86e1000235ac37487211bb6026402080cd092a1c1470d87c3084a04b4159497d811a10a408f8491023e0efc38880f9085e2dba4afc77918b1254603c8f4488fb368c79b853700da162423e85769293188c69785f50aed251e03d8d20928b3ca40858e52928735142c248dda132081246dc3e70805235e2468f62905716a41eb47178f3a37740344715a10e2fb2383c7150e2e1c1c6b590248ed71ce4609895f15f51ce639c8c7b039a2cda39cc1cf03a22c22125c4950495157e699902a849704ac1e0824b0abe1dac000902e8c13174469b45e3930e0b844d3447b88f63aea2eec5e30bba10ea293c51f128d117622e8527128a14644a445278a4e14844fd42d385a6182222ec5290a3a148c4a1439787d2005c1cb8ddc862b36843a882fd893a0f3217cc0791e9d034e06990aa81e303c4459831518fe03c417e82f91f7d0bf663b82fd062b254417c8b1101e20c54636811100f23eac6428cfd162a3d4218ac0f121ea0d4c64242f996220be463b877905fb31fc18a8c85077e124438880f905f90c563bc88d685f30e8c63680250dca016c64286d11b423d2446b40f197aa03c408182f9062a1ce463b83b107462c440668c6d017a1ed437288db024d0c565ea80bf062a006c07888dd070a260c46e83eb05f202045ea810301e231dc6c584ab0dbe1b843748ddb0852027c80884cb05e21f6422e882a91bb0be45ea810301e231fc09384a10fb22374266431597aa2c4405e80f11d890be65ea810301e20be463f831518ee362c36d8d0712fa321424c8ed716fa046c26587d892fb0be446bc42918fd1ce65ea8d8b1b421d4439c8b1109560e9c1e283bd18d91ce65ea8d8b0dc2376c08180f118ae31b439c879c862b0be463f80f117aa25f471283150746235c588497d990a25f41d883a316221b94636497d990a0be463f80f112fa006c1c28983889a0f624bec2f918fe2f5408180f1162202f46c586db1a0e3b5c5be811b1db1257679486df0dd235ac05e810307e63bda17cc3f317aa040c17c8c771b1612946c742f9887a2f5408188dd162202f417c48dd97aa006c1d88d4d11ba0e124abc3e307f11c7e334882a81e32f540788c7712ae31fc2148c85085e1c7c5be495781e225463bc8c76876b00941da40f197aa03c45c08c7e91bb180c63f8f490dbe1ba40838a7314ea3b6c1fc80890bc63a9c5be48db885232123c6c4b107ad03c65ea8d8b0dbe1ba40788b1100360ec41c280bf07d62a2417e40f181e22f543c683a311af315c636478d9b161b846ed810307ae12c46428de505f903c65ea83d301e235341c18b11020602f40668455108503c61ea83d309b203c41c2801b003a2c4460d85af0b52322464581d11dce086475a40f1885210bc22a8c8516fa125407888ea8e4f02fc54442ff887210dc45342fd885e2df217ccf290dbe0bde6b586e91ded0bce0098d4504090bbe17782f305fe0be44c142f385de257417e895085df0bcc17b82ef12ad0b4e3c685a285571c9c169427384e60aec15542e98d2227e2172c2e905ca0bec17c88dc85d30ba446b82ff12f90ba617582e911b51f5e3ed8d310fae26d2380c0c30e012c6e0198fe51ac5280e00d83a7005a015a4b9c1cd12bf075409946d98f021b623edc66f0fb5179634685e484c3087c13045c18b32372a2bcc4a51fed13b627685bc84ab01ec12a42718b8215e2041c95f1636280c046808318be09c44b98fe3196207545c48fea92e725cc26c827112be2c6c0418c5f184e2f7e0e6888b17bb35b46814b8992be030458d4b85839a222c58ccd030dbe000c7e449738106317c4af8b1b12e63af4613497384e2257c58d808318be280c0468fe3194a))) (q (q (ReplayFast.packedGroup 6 0x13540778181214212f47d98e0f15ae254403c8a0f141a16cc76a8da317822b741328ad909260d7430d8189126a0c2a0c0c10301f2060408c4a2b80fe389a4c9c2271f8d253630b8615073124ae11282c69247198c11389219d5215fa26ac10301f20464491892109aa2dcc4958d9f171924ae49084d5124603e45b9810302320d943728b9a924313544c9810301f204644908e0f1f9a1b94495492180f23f346b18b7089ab264c08180f90232135449084bd1fdd24864c984d5020603e408c8921129a075401f86d11b422a7403c8c171c1e2e543728bac929b264c26a810301f2046425e89211f66016c3688da1153a0ebc82144d5924203044c98923020603e408c810f01de023426a8b9f0426253226aca39146e10a43318b9b0dca2e3401984d49243248c08180f90232007c0128a2b171a24846c98b9c924308f40ea8e2f0da2368454e8b9f00be081c163892089ab1ddc7c8813508be0fd41fb89c908fe245436983a109aa0df400b4a2b803e01e403549939246040c07c81190222264c5cc49df83e6217a4c9c0791ac62e3c3728e0f1745248e08180f9023228ac4968993124608b4059492381f204445158b75132624b44918ba50b3e07544ef8e2f174635ac819492389e628b45c789231d7a2d92516cec116ca08bc73e499381f228ac08889cb147a28ec0818119132616642c88b750e8e2e924fcc78716c9264e07c8a2b0222272c081811913f201dc83c8f0f1e1a2e3c1df8993174527e651580f902222dd41098f0d077e277c5d144d7885610b4453838307ee135a284c20b1709135e48a850909ae004c1ce49f793ee27e434c89a89457030408180f9023228ac02f894d0dbe368478f801f1ad61d440208a2d1d7a07545a48a41148604cc5c98b4b927a245427785bc9693364c5198a3516c22b2649e84e9122928b66d9816708522dda515c10301f2046408780ef04ea28ac1038a2d04322b2404180b303712b267c081ff0026065c6d98f9100d601bc5bd816b0cc60c7c8238607122928b63758e7b16b928ae1038ebd042628ac0418d3b16bd28ae3758b6b21be3f1c5b6858d0b4a37240998fb90ea5277e08180f9023204445ba80c11d7a2d946d8801f117e2532490cb7304162d8a0fdc659044e07ea484c21900be1b7c6b584df03a22d52221c643088523a60ca81fe88ff11fc4ef4427817e109a233c3eb08cd1b9e1108ed088eb13d448a444b9c5e1b9c22542038b3e301a0b7c21302de082c45f8bc282df082c103816f040611d427d84eb09f2291c5dd88e9122a2ef2474c4fb09e604cc2cf820309f6291c77e88e9177d23f62458f9291d33d2c7c74475840e05bc107820b09f62edc1018a471dfa16a42be858904563b7a185c3cf07a620a20b7c2070afe081c105820f061611d45de816f0c7a19645e28111093e2702472c60111ca23a434588e08c031804484869311f1180634686a511f911d6103820b041e05bc1cbcf95058d0a263008288861732bc0b7c6eb176d046608c820702de2d2c105821316922d64163cf79032213ec00e830a823304645a88921145a28ac23a8b4f07462b246a6801b1f4639941d5850f058e180c1f085e7086606441cb4ac982322d445a783a308ea2d644908b5702de2d2c5648b53194a2d2426f8bde96a711d45ac816f16962a7436f8d6b12422d5c0ea811916a22d3c1d18a2d145613645a98b4916ab3c1c6814b53803a13bc27e8da9070a18ec6924b4f82322d444908b5708ea2d640b78b4b169e373456485930762006c1c283e317062d4c5c48b5b0b6615a45aa84031ddd2e2608c8b5102de2d2c6a684d908ea2d646828e60970704645a8892116ae11d45ac816f16962d3c6e68ac90762006c1c28d4d07c610a4831844d1a5e2d542018b5b092642d223ac11916a224845ab816f1696380456484751d462d3a23ac11916a20e8c369882b07ce11d420280b50eed2df60c58d02864b28143198324951725840d6892e806f00dc288839c933316a42c4411992422d5c0b78b4b0b3e04645a4888b1b421d443a08b4f151628b451582791e1a2d641df8b8b1dfa2d5208cc92116ae05bc5a5859f02323c3c5a7411982de2d2c4908b5702322d642cf8a8b00be251e3718da11afe1d441e383b913322e2a08cc947169e0464545c3c302de41524a3c16f169624845ab859f1e1d24860f38b4f12422d247f18b51128e3f845644947924206ac5a44921928e2d444908b590b4a13cc1d790d515160e0c2278b4d8bfe255a4a3cb4d128e2d3a5a6c16f1696222c4908b591e3e1d0c5644b15877a0ff4248846e928f24847638b58806b142c01a492182de2d2c4908ac900be073436f8d6b007e345c00f8d93169d24860b78b4b075a2d3c7008b51121f166478745fb893a35d20b7c16f00e62b220d5c3b30ddd05be0d58b5102de243c5ab85fb00be24840f38b4e924306ac78f8b50921f06ac5a88921121e2d642c88f0d077e2d543bc842916a5243e4878b4f03562d44490805f0dbe35ac371870d145a28ac2d585870a1e3a6c5a48d2303a2000c0d084d91d3a05ba490c1ab16a217ec5a9900500ba36843a881a71fd22d6c7b28b54921f06ac5a88f151e2640142fdc5fb0f0e2d222fdc219042a2d645a685bb8b563fc20d5c1dd16b21e1c5a48ef5169e06ac23e8b5704320ec456484d39d32327223ec3af0355) (ReplayFast.packedGroup 6 0x9e422f8af28e4709e460746618b223c3a070c1c101c2005a2e0c21f008e2c341138207190e009c700806b18e601c402f8bd11b421d4422f8c69077a0f1c7ef858d0b8207e4640445f805a1e9a00ac2d7022e0052023c45f043e088c4b98227008e19841cc8c688cc3087c1118973044e011c643845f02661984103821f0446017c36d8d1500f2383467e89ca8cc342dc5e8445f843e088c4b9804718e6081c02f8da10ea21b6c68a845f18d21d043aa858d1c39117e10f822312e6011c1038227190e25cc639805f1b421d4422f89cb077e3fa47ef83c718f62f4402185c088bf00e458d4047843e088c4b98227040e074460c88cb008e30442c88f13181e3c3401983bf00de04e44a3404783a2087c1118973040e089c60c88cb008e117a1ccc3a307360e64005850f13b239741c3445f80f2358c7028722808f081c10f822312e6089c0e88c191196276c60884bd043e088c023820700be1b7c6b586e91456047422f830f0cc22232515c3eb018210bc03e8ef693b7164478683bf1459232e01c897303a22ed402f86df1b4235ac3a889db0ed628ac6088591119628b62148946945728ac5da49db83a225cc5da805f0dbe36843a88d6b13b63044515c719181e0e8c36949db8b22360a4e5c9731902251e0ea81d118290ec61d886c2925b0d8c36149138eaa420c02f46b3843601821b8c333058a1acc1b848ff809a097c0fb445b88b60c647ee48f58952127c61b410182020232138c24904e117d631885f51ced0c8614b82a503ed0b46317832105c60b421a6c32105c60d32462c22d1f951fc634887f091830f0482e4397845e0e5a23fc3e708fd22d610a8d008fe316343f8489380d605ac03747b38c0e0a3239ec005033d1cce14b8d668e473b546d1806d1c1a04c469585dd21ad108639184208b8f230485288c48b7f16fc26080948aeb166c07844d5878239aa25bc081041e03c223dcefd070d11ae10281ff05aa08c222bc57704610eae5e6849d17950dae2ba8b128563148c0ce82b084e30c8c1a6426f86b601820f5c41311e903ee07d8c6483d33b9403741d98c6e120433e40a1814209ba0ebc43506d1061627d857a830716942c1417f841e020a064c2e711810296102907506d21cf204ac07907b901fe1178cae80fb03bc08180f90232135403f807d012a42840bf8ad3014a2b342148ad709220efc1358adb044e13cc65740a5941e2834052821f06be01dc83681db03d2099c6c3854d0a8a061422b8382814b0d7c84580c9043e02920c0c9ef13e21a644d140c986be283c506818115ba12fc2e380c90a0e24520c0c4290cfe35140c081d70755060656d859506be16c43eb417f89aa03e403f8095214201f4081811901de05fc33181eb15a62b64566859f02fe10a456b83bf0cc62834786820703b215fa0bfcad915a62b6c2c8817f159a084c78683bf08522b5a0bfcad915a62b6c2c8835f02fe10a4229844d15ae23b43a787530d921c840c08add030616d4835418380ee0daa0c0c491077e0fac33f861b0e660c6c4d280b913ea1a1c813818282ff2b6c56c8a0f141a10ac216826d04f22b2a04ac07f030203e403e8103023202540218ba0812b01f4214807f030203e451c8a3700fa02541308b9c812b060407c807f02060464087808d147228dc04a835d08d5025603e85150cfe060407c807f01de040c08c8b9b003609c430d8a39146e11d45c683fd00e222d40bf818908f6224c04a844d13b5060603981808757087c7ff41eb845a32d20c0c1eb030201f407c84b707551af67a6888a896f12dc13a8a4504c112de2cc82131e1e0eb45198a3504c10eae0f5818100fa01fc08180f902320eac03e810301f2010c08c44759cca0fd41fb8b8b005a0e9c00d842d129a391c78585e68763160435e43ab8b9a006c13883ab0b32084c54e82c70dc60ee41df83bd1afe159c26c842917162e421d5cbb1176601c42cf8912858f16641098f0c84e334bc18d838a84d72a746b88f6683d7060408180f9023209d40f5426586c61eca130cf6f03fb139c23a41eb94622dec3c08b77077e12446ba821901962d720c0c10301f20464087818116de1d0c5c3859f03d6081c10582c716bd07ae78786d916fd060607c807d0302089c657842904ea076402f8da10ea207ac0b38a3e83d7198c13a892083b313ec331820b145e24820c0c0f900fa10a4331827514622ddc1df84911aea081c490407d80fe135407c811115aa2e640fe8ba500fa2dd413285990e862e9a03ec11101f207f45d28103023224b426a8ad500fe2e640c08a3d147601f40f5801b04c20762132c11101f207f45d284d515aa01fc5cc874313962a746d08751075a1d045c741fd81de03e40888103023224b426a8ad500fe2e640c0826503fa2dd41358ba71d862d946c2820b039e1364681818b044e07fa135cb7504262a746d087510e82251c5c741fd8222135407c8ad502060464496807f1732006c0c08a3d1476076413589cb04f22d940c881fc84d728ec51e801b04560762132c59f0b22166c5ba8ba7175201f41af8271045a196447f826a830306041d98ba4830306040398b748303167c1d38b8f1e1e081c105821316ca0e5c5d3407f8222060407c81030232135456a807f147a28ec51584b717460ec46a6801b070a035461d86030bce0f841d58e93171d060608180f90232)) (q (ReplayFast.packedGroup 6 0x4a458a4667877a199a525c429182925c62148b3c847f08fc4b84a47844e32ba521c3b30709290613a82ba945f15042c342bb8b4a38b415d4913800a42b2487c63305191bbe1fe846d071e19bc280818288b704a480a43ab86864042146ce2d1a3d08263298d5283fb082413f8647060903e607c828d15ca01cc07c8bc903fa1de45f283ab077e116a1d5c59f148507f614680f915ca292c13a8be907661de45f281fd1b0908a6114908081f303e4039828d0dde2bb407c878715be09e45778a13077a09d432e820707551bbe07c80730ddd232e2488d748ddf03e43c3828d15be03e41de8e6d15de08641d5c3ab1aea10a42488aea876b089473e43ab877a17ec57440f9876a0eac5e886ef01f22f4c2c884630d5f10bc03e40f9876a0eac37786af176a10a4744842b085e2f3c201844d08aa046424883fd01f223c2357c6af1b4210a43a88167179d1bbe1da88ca8d5f0a34570801b149209d479c832b00be2f4c0dc820714f10eae1da828d15c20ef43a183b317a60eac1e287511b423ce43778bb487570f0c1d58491145d0ed61da816f04ea1abc787858d0406167c2d08a4f181210ac2168ef11d0d1abe0b783bd1e1e17ec52043b58d5e1d0c0b7890f02de0ef46ba849d09220ed45fe46af851a1abc576859f148d1abe3578a5115dd1abe27985a502de0ef47878d750b42244c3574b4f829e161a5a4c43512552c4e1138a799ce6179e11381fb045608040ff82d9032e07042f3858b086234aa2e0c02700de03ac10281c10b0e162c2d385c094a31664523c16f1e1d29162bc8bfe948705bc7864a41979a167c5fd4a3b877a3d6a489ce8715e11d563c38bbc883f0e3c28c841e84071664101466189be073c33046af893a2ba22dcc5b91d0d18e6036806b002626f4102802f0b62279c2c4907f04d218e409f867113a10d8649e87a5070d0c7e035801320ea236215dc5a51f061392146c28d077a1abc15d82191d9d075e0eb858885771abc15d828d077a1d5451d8913180e32740e88f151e2635ac7ce80ef040e08543a9858d0b36020c1e28c0b090e196c1b0831f1e21244e51d8912947f3cdc51ec1c11d6d28ee357828d14763f841038215040238e404182d7025228d62b081188eab0aec14687551226301c78a909b15fe273a489c2bb051a3cdc48981c119411d5635782bb051a28ec5fe8fe1040e08546db80831f12140408c875521064372489cf370a02244a18fc2bf063d1abe51a828d147a04cc78982071e2a291c15d82750cba2f0c2c8821b040207fc51f8bb7038216d457f858b1a8a10a479a433386661abc79e4a3d8576087415d828d0b6228f45e18a3f0b2a2f1449881f9177d28fe70e8f2c947b3cdc73e8501040e244a51dce6d057528d63c382ba94672f640f449db89ce245215dc2bb14650ed62148c0285770ed44ed859905760a3421486e518050aee15d8a33851a0ed43728a2f88522f3a38ac34504ad0aee14683bd057634643678d15072207341da814d1f3a16342d084290e2a13cc67e8c008e2b3a1c38a42bb876a0a3415d8bb509f601fc78f81b9145b043c02e42bb851a0ed401c82750786053415d858d0b4228b427d8e891d8624f41fa83b709d23a1c2bb8a511d6528b65168657178928b62c690d50265276e15d828c91971de45e6488d9e7e20ce3a887239b422a721dac28d0e4612741da4723979a05bc7f043b581820ed215dc0251f621d02146c2bb17720a345f4872304f22faa391c83317ca0aec5dc828d17d2074439185ab1fe22f5c10a832b1ade1b8c001870d204520ce15d8bb9051a2fa40e88723149609d413c8beb0b5619742c4820700be35bc6d0801f0ea201bc7f4848117cd197673f8cb51e6e3bf43198d471de20a9414a829f086e021a0f2c11503c90a3641982bb051a2fac5dc8f391b421d440b3845b88522f9a146c03905761c8c41985b1177239f427990d521163a1c32e80cd17ae0a345f680c1021e09fc41f84a90f7a116c43c48338ef22f92272c4e51d391e9e094813f1cd20462391c2bb17722f240e68039078602140b7872284770c8c15a8021047519862b681a505e2095a15dc03907861e1c5e4808502de017c6d087510cc22fac2cc87a717d20aec17e8be48f4f05bc7274723a03635ba330c787179205bc02f86e11a4e00e41e18e891d860fac1db82bb0b4a2f9486a849d1d410aee27b80c1003a0e2c1f5821d179205bc02f86df1ad61ba477b842f214d0a2e0378e3b0026414a0a9c60705760a2a0a7c1bf0a72351a0a5ce5f1b0905260a48153029e052c42446038c0629e207ac34701ea2382212c6870d1a20ca143c4291a8906be15d81af050d0e667ba8d47214504f61fe83c108d9021e0a281e8808f011c11384250446021c1cc821f040e04f45668661059e037a330c2051c7607042c3858b0b66170624085218c6e396209ec2d7086a081471d81c1027a161c2c585b31a551096700808681b301f40314087808e089c111821f0b8231d45838c1108be22cc5e58f39043e318c36d8027044e006c3648d0700de04a404381c1079632cc6384087840a0b3c00b8205010e0b5c5b980f301b101461de81c511da0ff4248874f0ea63454390879f071e007c2908051017210922e0c047044e087c10385c1161e009c22f806b18d601c41de870f17a5170610f85c1008e088c10386610e46) (ReplayFast.packedGroup 6 0xe34028827514e2032c5b745db84ea006402883bd071a06ac35d8083041e043c13a806104de36842cf87511586176c1e246bb80a21aec37dc95b00f91aee02881ab04ea01441de838d08c61c442cf8ac30bb7032c525401980a2006427d8e89077a0e342ed88cf08a601f437d45db81f2114c08186fa803301441de838d0032032c2ec85da803303e474484fb00320f8c35d46fb8aee15fc2c6820704dd1aee08183f91ce617fc10385770b1a09ba333c39700a1194603e87108c03180447045db81961e042ed88cf0875179e0a3872f1b79170600e867a8ad7021446c452b9f3201421a4c3b7010a204a0e9c1d30692095a265c073004e00640c890151f321bac00b80af0f25109e3c380508847105440a402b88120644015400d801a14aa1f6c3f107da1d6a146c3f3084d013e0278d5f0ad620a2145c01b04ea099e7c08b130b81019e1138f8880a30a2c033842300ce0a2c0a6838d00a21dbc07c826706ca10a46094267871a019c14580511e2605343b780f91262081c60a8c410166099c62540678ef2019a0bcc5ab04423b240ff8cb521be17f40e08197121d019e03380510f16019c028817908522e2a0bcc0670cce007c1de838d1b662dda033c77900a20a2c1c6806702f2304c57d8f73202a22cc3a78759025203e436487030956293c620828f20262d9462380f31bed05e613a8051051614541c6817915e6294c146417984ea01441458515071a3dcc3a786c9085205e452e8afd051b248c2e041958cc624820bcc667203e2c52033c0510516019c5798c13183240547ec81290e9e10a43648b151829019e028828b1ee61d446d08067139a017a033c28b1ee61d3c364805100ce2c0480a842902522c546254067851620cc7b94051871a01441458279077a3c4c0e88c9d0d9e3e746b58753078a0f0c01c8515076e081c10a8d15072239ac28080670ede03e424383fb0b1a3cdc145851501060d7c0ff9077032a07d41648f531105019e28a81f302f21bec2fb83770826217a028c77905162d7c028828d04ea14541c68067040e02cc0398a1f0cb9019e1c6870f01f216ac033428d80a22d7c14583bd0d562c241de828b0d56006c53582750a2a0e3445980f90e1e081c10a8a7880a32d7c14582750a2a0f0c1c680510b56179c07c870f0956081c5db90df196a39fc2cd861b129217f432884eb13de0a3426545e78bce081c05945e79e1e2e142cd86e700e60d945a0405196be0ef414586ab071a014407c85e70b3603c486f82070e1d179e1de86ab071a03e413a87411e1a1d4410382151b4206e402e8caf085e03cc27c84eb14622452028c275077a1aac028858d0b3603c432b8e87097e13e427586bb1229014613a83bd0d561d047868757040e085436581b9195e13e426c84290cc6437c0788515071a186c29885e700a2285449045e794da179a028c01b00e201425afcbc1077a0a2c1c68bb301f212ac5af83c497672ecc1454b5f8ea2368402e838d17662d7a5e0c3bd05161aac13c8c7d161e2f042c6828b0a2a0e3445980f90e1e2f161038ba303fd2f061458279077a1aac3a0874f0d9210a46418a4f20292ede1038215176d250e2bd8cb509f213ac75b81c1121f08044878942976f437c7f88080976714541c68b9580ee2e525d4caff01052e8e0e085868d57167c3554ba1867201ba5cac7711b663b546d1813100260292033c22100cd2e2e0398afc8f1701cc57d4267840e086c214811f00ee0d7c8368267038a16347ce47739f021d1a033c0770ee63adc009826700ce0d7c2be813119350a2e145838d16dd08ce119878a85170a2c5c4c077063d2dee13f810f013d181603e860496bf040c07c4b55a0be1622525c4ab01f11c3e1de870e92e3083c02f44498c961122377c60707f100a600d83b300e200a409b8dce85170a2c1de838d12e2292c377827516be2d5415d8429161a24c46404b55961e24c45aa4b5f84323f845c284291615292e4b88275077a0e34525801b16be29bc63d849d1aea081c10c8215190e29e653c81b896bf22cc3a180f9095635d41e282190ea240b463e4a4b94961de463d4a4b877a292c584849d1aea081c10c8e7d161d292e4988fe11e3e081c10c8e7d190631f421a90dd16f525c613a813314a61de4609897104c22bca4b8c93114950a2e1de838d0516082c5c48b5f12e12d467c083f692e3082c76083bd170a0b1c13a8b51057625c24edc0df1c7e35221fbc385070e0fdc4ed4b898516222c6d0875104163b041de838d04122d7e6ba84ab116603e2104c3bd1e1e2e147b882c71aea163413a849d16722cdc50f8b351676435467d843308620822145c3bd071a04cc1458a410dde2d7c446842918952d7e1de8931092209ac580428b877a0e3414586ef91662dda145c3bd0dde0a2c2d28e7d21aa081c31e8fe115f62bf424e8435078a2d7c565428b85162e1e3bc8afa85170e343b7888d1e3e03e46228c4b21ba04e41458b6a8ddf0ef44988491078a1d3c1638d150d921bbc5804b85877a232a5c1c6c91e452dfe009823103fd2dde7b080f896df183c07c4b5f9b82400246ec0df01120b3c46e4b5b877a2d66109859904dd2d5e00090b08cf70d8456483b68013024400444d18cf616220c7c4d1031d2d562148c8296a70edc4974b5188522cfa281c5a11b91063e0c7877b0a05294625280f8949f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f43a880b1816215da232c05b160a222c6d0875108f62c942d28fe908c911ee4458da10ea211ec0d38b288af71aec2bd84458b5609d435c844501f2129408586c59622435235cc27500b61ae4043c4a3010d1aee24583bf0b5609d404384451e3603e2043c5ab0166021c2bb82070c7a297a232cb23086a11922bdcf370a2a28f2274cfe500d511ce2bb857b1a7e22ea09bc46100d601bc7c88129026e05ac2398d2b124a162c34684e88d7333248098cd08cf742cc445447b911636843a88fe920262c8a232cad1164a435407f863d14e9117e7368cc28227082c8074037822609d423d8113075a01cc73283a708be00dc1f18464822709d43a181128ccf1b9c295447b80360e9c4a6847a8cbb3cbc6684635886a3302307cd910391176e542888a8b9f112c609820f184115d62cf85748b7311fc1d0452b8b5608841008d450b1113a6280852e89cb112c607820f183901de13f810f00ed112e10a844a88cb34f450181f1052e1012225c20b03710fc61f885ce84cb169c32c8264813b109c2c4806b06d2381a03bc73d0139016e02d844b00ed118e6bc8b2a80b7016c13a838d02f2112e736805a888b38b43a3443f801601ba213c06b0777089c78142878b16161c2d382871c460ce471d414f89b23cba02dc05b1166016c0a7842d085e10ac2148009071a100c1dd8a4d04ea2fc41fe801b1de20e2c7978455089a2fdc24983bd80fa23c21ddc05b029e1d0c1dd842f00120e341fe84950eda28dc08943bb885200241c68aa30225016e02d8009160e053c372842918e1016e02d8199029e00241c683bb077a07cc0a683b708522cb41fe842b0806249a1dec20b0b4a13cc86a85b90c7a198c599808d021e0d1413f80631bfe0c121ddc0251d4a016e00483bb029e00241c6805b10a61b942148c3880b7009400485a521aa198c0468e7d040e043c6f1805a877734ec57c4303822a3e6a0a7c0770b4a00241dd90d50c7a1d0c5958e7d040e31bc0a78c37039a089c046810f04fe018c371870d0e6a067c71a830287773d243708d27022201dc2d28397a1aa18f46fd43798696129c0ae435f8112112a0f0c129088a11ca0a7cb4d1d1101de004814f00ee078463741fd8112353c71a86c4829f07840fe40878b5616247168f371dfa3bcc028814f1a8e34ac15282950776021a0fec07700123d2436f8d6b03fa3e1c583428b89f63a241cb8f79044a15ec2bf86350b4e39c2133c1ff0af6062c776418f8696129c4d14077847a00241c6807704ce063c099888b0dbe35ac1458b2f029a345a133c077031e07f4004823d029a0e341db81f3125e16745e28ea315f22ccc44586db1a2a162433b8587165a14041e0891e83fb0e34145418f89f6063c74440778b4e01dc0048ce519ae127c7b440779a7609d41c680770227006c1334091821610fa03bc009047a05342d38275071a024403b808d022630dc5958cdb04fe1c1c0e4411380123a8c599811315f101de1138009071a09d404881fd00ed0246103820b041e296c04841fd9d46286a089c1cf022607241a2873103f908764f783d113a508262c68f088393167438a414d829a072459741e1871a28fa0efc8bb1172148c45e41c9829a2c1c0e78af883673bcc1b4418f969a15da0bfc815061620b20a6c97318e6074460840b39e6e02cc30a865c8123023403bc1ff001e2c4a028c29f1d9900662d882088013002435784e48013014403b821d00a200240a6805d0032017a03bc05102fe077c0048787111a31ec78a8f13003301f44ad870e801309d40ef817f003201441e1838d012201dc27b842718ae03e4004858d029a017402f810f040e020c232835f03c2098a004c17f004a014400e83bd06f23e7423183c71e1a07143a88753040e06cc6b5818b001101de048827503be05fc00c805107860e340e48c5701f2063c03e8465085e01da232c01d18fa29c433d418f871a315c07c83bd1e2a1c446438cef06ca10bc0c78cf283930f0c1c6885280ef09d40ef817f00ee1aea048c0910a56109c0418a2d029b3c7c0bf409182fe006402883c3071a02440a6820f1fc1063e2328bb0829b214c0414091871a05fc0a6827503be014400e801907861394048858d09d233bc561867a812305fc0a6802500a206641de83791f3a0f1c79681c90e9e1d4c6b5803d0122063c35c44e9845e0612213c42702fd1396541817e884f39f41038fe0841309d40f084f71c8a2b220bfc42700a200641de860f1b421d443a083c502fe3f642cc8b0d142a09d4274849d161224f448a417f8c1e36843a88051003209d40bf866702fe014413a860f1b421d443a0858d077a13ec1048f710bb5082602883c3071a006442984fb1b421d443a0858d0b423a1c2748a2909c905fe02880190a5605fc3078da10ea21d04397870316121454104472f877a2a1c307417f9cf205fa333ca25161e3dcc5648b428c1f199c307805f0e1f086c10981b88c1f183c02e46678032199c02e909700a2199c73c805e8ccf0064028805d0cce41020bfc17f161d0026004803c83bf3d2c51d407780ee2ae40288f13040e077a381cb090b3e2cda00cc42700321c0c08781b90c1f01f44ad8050803301440d5838d0c1e03e438782750032014402e8da10ea23f6453780ca8e1f2d6c00c4703911a006235dc11119dd176e74380f08033109c13a80190bb6) (ReplayFast.packedGroup 6 0x53407d87890eed03ee569807d026d008e010808d042a02c401b8023029a236401b8023004202342178085008603ec07e807d00c61b8c36f8d911ad607247178b3281fb2c1c5b980fd026f3abc03140fb804610ac2168ffd085e00845548c73173a339477890db068a04dc10486e281eb000c6f540b1806e03ec0f98021029a07840bc8b2f1656099456980ff0162018c3718d91160e00cc07a858d0b4e095c599834b1ac61ddc58d8ae702da05840d98b2c81eb018c3718d9103f62ccc2ce816911763a0c57340b18042023401b8ad301fe018c3708ddb0db6341c371870d160e00cc2bd8b2d016203d446c806f15ce0014094816b02c2067c06e82e11161099601b80fb0329078601982070416112c6fe8c6f01e201ac7c4806f010a2c6c5b9816d02c231c407f81b3891a22da0bcc03701f600840a68eb0829f236403780851d0622bc0b5814f02f1069e019806f025236d20cac0331ac63aac04241839ffa3bcc2bb865f0cb23a9c4a4850f08b905e674188ba829f092445840fb84ea16ac01980fb08f201ba059c275016503d6019806b00de021409481311cce2b4a058c48f0bcd008602d80b101ea29540108275085e10a4216842b185e3bc41df8f2f034e30d207ac0b10042008c21782751ffa10a40bc858d0b4e053c103819501e9053e02f8f0d1b420efc3a8814e82f310ac2168ffd04ea060a0a7cdc9189903d625b80f5077e125c30240f5982a083c08f402384ea008a058c02104ea0aec01b805b016203d40108b25029e2c14445859f1b421d4421488ed1645053e0bc80f59d8e008421780b104ea00dc7fe8023085210b421580f5077e09d40a786ab1de23cbc07881a7892e19420a7c275161a3bc41058f2f1e1a16845a240f595ae1ddc09485608163008452080b10042016c0d383bf01ea09d40d9814f0d56081c2728a63032906ce215842d04ea2a5c6348ef104163c342d0865c834f02c401081a700b610bc2148b9118ce222c75286db003e341c74f806e834f02c40bcc02101eb09d40bc40b18042029c05883bf01e9053e0e88f0d010e053c2ba40f5885610b413a8ffd01ea10ac21682751ffa3c342c68183826e09d477841379ffa11a474e40b1804210ac21682751ffa029c05880f5840e112c7788cae816300840538ffd04ea0aec214842d0856272c058805f010e35bc37186df09b2000c38686cb1ad6067c86780b9148e09ec0108f2f0aea00dc13a82bb03e63ff4019828711b201bc2808511010a05ac6c382cd0a5d02c613a8c8111163bc46d08f2f0ea2140c67a40a78852199a043ceb51add008e2d58e2d1e6e143c48a84f91d39008601b8021170e0084011805b185a00dc0198087077e029c6098ec7026607cc3b5859f078e3c343ab874f040e173c36586c91bfa109c6238085092e04da053c0331b663e945de40878042008c02d8c2d006e310458d80230042310402d80fb1859008e011802100b6021c3e88c2e810f008c010805b14aa09d477e8435010e10d45b080ff0b4a1274362408780b6008c0108b6121ba36843a880ff010e303c01b813303e625cc0d3859f08e6169c61a408780461aec010805b04ea30bc2228fe70a2a021c61a40238162008405380371d8e2c6c4e58d6300460212058c0210b561ddc2c481290cde02c4245846481633d243bb8129006636cc3708ddb01f62efc2528fae814f3fa43a88da121ba1d3c36487570d960efc2458033030604cc0538575006e07cc0998d630eee021409881e116ba2db44b9845e814f169c791402380661ddc755812908f62d9a010c03701621de4010802303662cd41df80a70d562c22053c0a7042a0e8458b40a7966a0efc13a80f51ae9008e7638b368043008401183bf03a21454058803709ba07cc0b384910eae1d3c3a982650d961b246b580a689bb008405885ab08c200cc6d987770b1204a4337898308cb0efc65483c4804700843bc80b100463b1c1df8c7b0416232a011c033077e1fec6d98bfb09323f7c6ad846480431de4058805b0a561ae431a81d1156a2adc63c888b0416167c42085db06a23a9437188ad0006008401186cb056a0c8c681872509ba1dec20e85050a5d1ae601b80b10ef214ac58d867b83ce33a231ac0b10af700dc58d452b8a5615ec07d80331b66260a2bdc1d101f600cc6d9877717f204a408187008a5716ac76390ef19d103d607a8ffa874323142954183877e00cc2858183074219bc1fd8f410789120e24183a088f3162419c80f51a5511962d581e10eed029e3bb80a70b1a078222fc5a7006604da053c0330eee3e4423f83a1127214040534265810a1e743f58479098906ce58d80fb8b5643ba07ac8c5016716ac7168589044208040d98ec8816302c402d8037164202cc632867b1982222c36f8d6b041607346f48d6f01f2007c6d840b38b56162454882750166330431a83651fce3bf423b8481171e03e46638e7f212601b42578c8f0246096c07a40b389220efc22f82750a2a1c4c05940b18af61f4407d849d0162169408886c4816309d402d8a9718d233244458efd086a1b846d08b931a4e1d44800863d016103ee3e880370af6119402d81d101f6129425180f904ca082c6b7801f1d5636c40378b91025211ee07f8db484cb319c078813904ca10d42d38b5481f7176c13a805b14c6319c77e843516e203ec86e89c11b42)) (q (ReplayFast.packedGroup 6 0x13144c189c4830703540c141b5835e06d4178c00903ce319a0dac1af036a0a3600481e7199506d60d781b50b3209d40f380f900122a541308b2309e22b2461741b5835e079c2cc80f90012330452882130f0506be0d781b5051a337a174cb5700750a36638821305d20a3461c42e9a19206ac65c8b2d059b009475c428d98e20a345968a9d0dbe3a340f38cb8851b2a945518260836b33540da81af03ce22cc65c86dd165906d60d7828d18e22fc408f834319aa042c66f82131f821b8c39a864b06020b3c0da87930dd630e20dac1e7197233545f882131f821b846ed810b036a42dc59641b5836a2fc2146c1af19be3e6461c8cd518e22fc41098fc10dbe35ac0f38cb9051a2cb40e680251f3d0a3666a8c7117e2337c1098fc10dc2376c08581b5a02a04a42508fa88327196c49e801d06c614d425f842d085624543618ded03260afc68981b4835f31c466f8cdd0b26084c146811f059a30e411881cf09be24744b781af12a90b3666f8c71059a2cb47dd8a9c859b2a9406584ca851b337c638828d19ba33847cc8c39039e137c6388213008610bc5f88dd7173604a47ac80f31a0640f436d428d859a33546388cdf19ba164c146811f04220ba461c8d3909be08c44b742e999aa337c08f8593022a007410880610dc61b846bf8d2720723674224428d9f320a32166ccd518e2337c66e8593059a047c32582e91872073c26f894f140206bc4c542e999ba0b341748c7119be337408f821105e22cb47518cb90df216240ca836885e32a9406542e999be335408f864b18e2164c5f884c5094227c2166ccdf18e20b34109833d12b60b3c06f8b9a859b337c66a828d98e2337461c84df039e083454e8d030db600140c58d07040a0b3c16b84db17350a2e27c857683c7078c17489a681ff438c07f828b0d4a1a4c503428b81fe438c4da868b136109be107830284cb128414642418a2a0e62117c1390f4d08b67c08638844b1a6c13241e38d3a08b20c2cd9f1729060e30b860282f30b0447f40cba00e032a027c04f079501fe1d284d680a70964029402180420ed4027c021009e089432b828a809f008427d801d044a013c1888178809f00845a4804e80b70a6415381f6809f01fc1128241059a008400e804f10a6198c0f1404f80423b0c7448e9b00b601fc11282411a86013c103822f0ae639c4318885304de01340c1404f8042090403f81851d863a24429804d1fb6130c6c6804e84830b341788020847f090411f892485e3007472d42ed8dde0032175c0f917c509ee631849718cd08960108225059a15fa137ccbf198e334466680810aea04541df826e83bf077c40b407f80420b34112802104f610bc03f82eb09da15fc13a8e9685d70a8c2ec8a7d1ef100de01b82eb05da42a45f8428993de0a244f842678d36099a01bc03721862fda176c49b091a2fba175c4af0af2125c5fc42e78fc21f7c34a87dc85cb20b44188681105d0b8e4f989f10d0e268a166c4fb00410a2634089f28307060c14486a30d2220d215dc10f01190a26416868d10610a1e1f4839a84f70a2c01041e383c60a240bc42678d421a9c4db414f829e1dda123c24711c622ec12288d4848f099c12482471161099e457824f11a106060c0826713ea1a8c4d342678d3a1a6c34a89a484cb1a9c34789ba845b1a0c34d89a8844320dc212880b1011082617582f5131908064b6896b0d3225620f0c95f0e6e242c48341df902a1a0440c41b793ee17944fa8687134906ce30b8ff2834f069c2f18990834f069c17882e71319069e4bd82e31301060e40388090d1220320bcc191044a06da0a8d07b0119053e19c858881930b9446680c9118503fe8718d3513de1a344d140b383be02cc294904c8167240c292890081631f6c3fc87d70fe21a544dc40a7814e02c44c382ed134d02c617d82f51301029e4a9896d05e2256201bcf331489008e4b98bd0804302cc217807d0166008401b80a700b6008c61580b1029a2be421781a716c5029e05380b3806e053c010805b004630ac61b80b301fe06545b140b3806e053c010805b004630ac76381f3029a30dc05985a7187e358c3bb8b1b010a05b40b081b3187102ce0108023006e2be40a78c3700b630ac76381f3029a04cc059827503062d8c019861f08f5053e0598023004230dc52d8275045a39fc4628cb51de630fc31e8b6301fe23d44e040fd86723cf2059c021004630dc0468115016600840118037182201743718d9100b630ac7638133011a083c0a681c9187e169c0f98033029d008e010805b00462a3407e82bb0042016c011815118c632dc105805f0db6341c0bc822700ce07fc1008b8d00260b3c07f901d00dd05e6010805b004605446318cb70416017c3708d2701fa16940468115072d054673680fd804200dc02d8023163e03f46318151196e082c02d8cbb03a210bc5c6842d050e07040ff8205044e0b740468b5521b6169c371860f197d05460108023006e03f40f9805b151e2a340a88b13044e29da0a8c05b19762c7c631820b00be1b7c6b586e31b2207440468115039232fc2d3814f003e37aa07ec021006e008c2d5805b151a03f4046822d118a250a07ec05b19762c7c2d581d1042a088413340fb8cfe130a058c50b00660aec214894a80473b1c05880230cc63ff407d820702a2248207dc037004202c421780230b76) (ReplayFast.packedGroup 6 0x339c024811319b201dc65e8c3d039a33f47378d1680ef11d425f8c3d04162cc40e6812f074a01fc046810f04fe018c37186df0e1a1ba40d2846700ed04be61e8b310416338c357804c8227044c61e40cb8f1e017a024c02b005201245fa80cb026e04ba0a7c3ab1d221bf209bcbf52192338c23a8b31010a07546f486d50f3a376c09481031bc1032e015802900922fd4065812f997a327c2658b308197336426580c797ea123c59880851e521b846ed879d02523eba024c02b19ce00a40248cd9018e32f406581ab0dca2cc2065ccbd19c602b4046820f021e37bc5988ab30195031e8648ce3015a0234107810f009a0a1c598404d83aa04da024c353005100ae0148049009a00ac2c98ce50086053a056c12f06c612fc36081928057013415e802b05e62a7436f8d6b0092013401580431c863392015c2bd009a0124014802b015a023410880c71656192c08a80610dc2349c23140c78052012402682bd0366075401580ad011a031c3bb8195025205446da8b98818f2a743708d2709120792056c1b3028e0b7c0b881d5015a2a7c54d8213115a2a7412986df064635ac020803f018e0d3a056c171091203040198f911ac61ddc0b28894805700a402482bd015a06cc00e8f99011a084401581d5035e192c1db89d5125e2a2c7148f470a4d00ae0148049057a02b400e8b1f076e0ff401589be835f373465b40ad809a012401480ad0b2633940218593026608340d742f380862cca056c2f300920af40a681f3009a00a4109891d046202b408e86af117502b6019814d06060c5424480ac862b2cac61b8a9d0dbe1f8c178430399ae122401980ad9f2202b2179c049057a05340f98b52859704543b281e4858712fc32d892c857b22cc026423b8baa0ea20d9c1b319ad06be8078cd6815b07cc0a6893e809b013482a8049009a11d401480ad029f164c1a98cd6815b01341d38029098a271424a848917dd01360148049009a02b42c98bf31976327c59740ad80920d24026c049005202b40a781af1fb6084c11d804d05d6017c36d8d071dae10bc5c6404d87820ff44df882306f601344f2893b0a360e3c391874484772fcc65d849507fa040c4f0845911e5053e05680490052053c0d7c59317e632ec1fe84950eda10bc5ce414f842600a40a78495035e0baa0a7c0290426009c0a782eb0782017c5c186da829f084c013801b0716136402f81030db6360436483b91e4502b602480290366131466b8bef0b26053c24a80bf015a22520dac18b05e105c6109817080930a340244171a01e2caa024c029009205c40da84f7003a2a7436f8d6b0dd208ec515838a847700a402481b5153a1b6c109823b201e32da11dcd1519fa00a20dacb1f042606be1e083fd035e017a0d9c213201d05c6024802903662a7436f8d6b02e230ac0e68e2e83672c7c57c888b07820ff40d7c6db1a2a38741c741718f1e2a720a9c15300d60bcc2c44153823e2dfc035411f80d6385c009802f1bae403410240cf817a1422024c3ad1166054c1d980490aaa033c00d83b31b120fda067c11f02a60ecc02480ad1b12009c0d781b50366093c26280cf05860b2c0b841b5876615542a983290aae14342fc82cb2092189a0d9c153009213d401381af098a02b406782cb12ae22420d7c0a900dd01260248e0282a7006c1d98d8916a20ecc00d802700ae13140a98fdb145e220a0a9c3b30036009c02b8b4f071100160028d02816b02d480a411f823e0ecc0388812823f06ac08f414f97de32dc24a90ae823f047c1d9801b070a009c0a782131b0a136421e8515035e274c0d987990e9a258411882df153a1b8c6bf85670ada156c0a9864c83673be44c241af8766006c6c4861107ed054e2f885eb1311053e15e815300ad047e08f8bef076600a426284951389047e0148489098a0ecc4e24029835e053c641802903663204585859114da09d40788279182a06d43bc8c790326047c387805f021e030436f8d6b0dd242fc1f58ef6836b434c5e741b3990606cc60a8009050e319a0d9c2791901053e0d78029029e0c0c67b81b3036a00246658033067906d659f8cf30b3e2b0455f8c4b041634b41a88ea5047622b20a7c1af0052002418181b5003a0c541cb814f03650e6601986190a5e3a04769414f8066162419e814f1a550e5e2cc8b23076e084c0ea8a8b070d0c560da81af00520c5219ec6eb1f32162403787930cea3aac16e4315953a36843a8800919922aec55e801d0b320bf4674893d06c242fc1bd85bd122906d61818029035e06cc18a8279060212740da8c40862b2cf475e8132860706bc0d980290606002436c8cca86070c541814287874e00b4143431580121b6454a80ca860700241818f8d0623002413c8c2e8607332417ac3a7005a3e34143c2870f2906ce0d78029036633cc2cf90d3180506ce0d781b300520bd2180ca8515390bd604285991ac60d220d9c1af005206ca178c213039e3cc20d9c2f1005a0e9c1ce850f0366006c2cc827502960d8417a414b8036052a178c009199209e42658c2e805300a417881ae851b0e942e441b58086313203fc12f06c61b0403f4029835e06d4146802900120c041d28ffd0da60a7403f430195262a5459185c11d7a30ba014c0090db200a201ac3a500690a360d7828d03ce06bc004859919820bee18a8a9c80532a4c54a802885eb))) (q (q (ReplayFast.packedGroup 6 0xf32143d00502421ed20d5c27b0b1a16842cf81f919f1065616381e7003208f41e1803300de2c6c0ca8129050a06ac7cc80eb1b510a1600c823d07860af20d5c9730356082c4cd847b16d506ae13d805f1e1a1b7c1df8d6b051a33aa015c23d078606ac245802b0b5a33da043c1cd0416021a0d9c1b31e1909ee11e83c30b1a16840154203850e3e3a06dc49d01b502964de80a4826f00cc10187768033006409b827b127a0bcc1e182750012298c56487a5218109ee00c813705e60f0c0108009181e31ac13d827918d109ee1e18021003204dc179800918d6303c79c8da10ea20d241428315079209ec1814349885204da179c3c303ce0af6019806b00de021402181af20c904de00c877907860024632802103ce31f463d8279182604dc63c83bf117e350209bc7790032002463280a387862c6a01acd93074a002c1c28429006900663bc80a3026e0af413a80090786008459382f3078600840048b270032061407c800915ee3ce436d8d0708522c8c76b842f15a10bce592827905e50b0e0048b26857b0024590413781461e1c1e187770252367c01082bd15de12ac09b42bd8eee04a46cf9067057a164413c90d315bd0af657680bf1ea9036e2488b34814709d40c280db01f2040c25580a300b9036e1e182750ef2061401087770252036c15e82c3077e0d8c60142c3878600843bb82bd06b60f143a88da100ba01f4161810917510b0e010842f17f90af609483c3004204fc51a8429139e0eac5d340db8eee04a40f382750ef206141d08349057a0efc06d8279085e0efc09482c30f0e0ed45b342c3877e0b0a06dcc01095610bc5d580f301b50af621781e7057a16441a742bd857a3ce410c8da11aea1d4424885df18010d260f38983079616441e687511b42017402f83490bda0efc1d443498f0e2bfc1a443cb83ce19ec7d28bfa874310a41d043b581e60eaa1d0c777027e04a40f383b50b2209e43aa84ab079a1d446d083a100b90ed65fd8791174a0eae25580da87530ea42c88279078e1d446d0805d0eaa03cc4fc43a997f61e444bf43a18eee04fc802439f83a208546b7439799fa0e3e1fe8420866b0a9419a436381823d521a4c21904363082089c61702250c9e193834886b712442558c02869f0d6c1a4c07d00b9064e0c98cea86830fac744426d9aba09b219ec3c320a90c561e1858d0b2a00a2181c0f105eb16b401442f38f0e2bda09bcaef026e12ca165c8fd167d0b1e1e18020850f356c14342c38f0e2efa15ec7870265036e061815b0dfa1bfc3788d6b2062036a146c3c3004233cc625828d1759028e36f8d6b0dc2376c06180a3203e056a146c1d11a46407c23d4287877e122c23741858ee60612129c21b0595084607b86ed151108361f98880840716c428584830b0906e608a820f00c21b8c3708d7f1a4e045481c90cd089106ce10782130105026613f810f013106be01085cc8357128c24b8cea82e317fc06a866482cf0444321878520e61b820a8c59f0b3233ba08fc59f0b32333a03fc43500f900a6014802b00fe31d41df811f1ec22f4a08fc02b01e2010c03f802b18ea00a43e88c7c81971aa42c4407f82a2032c01580f1023e054403f80290196059c1d68f991f19059e1df8b7682a300ac078804300fe00a4065802b077e1f4424881671aea1d4410c8da118261bec02e407f80fe00a401580f10196054408fc085023d05465e5815108ea318c24a83c107fa1bdc0d54005843200143be407f8056032c078802900fe2c1c1a98c6f0a6a0fac2178b7300fa03040448a7e80ff00ac06580f1005229a413a835318de0984038807e82a30d4c63740cb805600a40b880ca822718541cf40cb82a206e438780cb179604240d78b07010a371c3708ddb0366044c63141b3993e2c1a0d7cbcb08ea06e4084870f00c21b6c3648c63118206ae2178b72819722cc583870f0372017c36f86e90196318c0d590c91822043c060827f085e415c04c41ab960e017c36f86e91ad629a413a81ab127a043c0608ef707d642f20d5cc73160e017c36f8d6b1822053426f8eb51a45032e38780ca82a305440b8c70f02e1054638781b918de122416540ada06a162203bc59302a100ae014802b015a01da0b8d0b300bd02b61df84910d5e1c4203bc0ad00ee00a401583bf00123314245817114c235d20b8c3bf117e17ea0a9c0c1026f02fc57740ad815a0eb417a80ad851a02b4015807702a600a409b859f04062d0c1a0842f176104de04281ab003a00cc3ce8191002e398c4e440ad851a00ac03b8153015a167c0218cf8815b00ac03b815300520efc24888ed0d7a1d443a98da11ad602b40f98171026e314a056c0ad19f2390c5a340ad815a25c40414193891612645fe415383ce01dc015819302a600a404183bf041e35d20d5c1f302e21fb20c9c02b00ee064c2cf877919dd064e0158029077e054c03b86bd1f323e4c622417192e63df45a141538056124401441518422198209bc4bf127d04be248826a80ef00ac03b8028818f3aec38b4077877e0b1a024c3e11ebd00ae0158029009201dc5fa80c7197a0f04097849507fa1bdc2178b9e825f00a40158049187a082c8078cd8818f031c23a808502a5031e5fa8c3d0416336404883eb1cca031a089cd290f3901de015807711662cc203fc4bf023a0d8c16185351f8a062203bc02b0052) (ReplayFast.packedGroup 6 0x41d2132c61904c9096e4b6825b134d12fe1f98107017e12fa26bc475140912fe84e87971df512de3c380f8800b137c00244b39a960182257c58f05e512ae57f808c8953040c3ae44a586a62c2a24ec34b0939128e2508491819a02fc248449d818612844a2449b895a12841d644998212352c359402b874627640158386892f37b465244918922221c44a83d10f9512462c687c3079e0f4c3e4448b908621241e887b481b7362406d42ef85de171a04ec3e5013908b613a822c890b266401041dd83ba0082241cd1d004111ee415802088f33fb401043e58b5200821b0c01d06c10bb61f282ec88eb18cc332446782de403a1c7c4c11c990cae67e83f3018212241c74099842a0cac37186df0e1a1ba45bd846712260262239c84d07a6210a15dc5c31325002600482ba829b00240a6410180120402169c00905a511be004900288d300247bf446580122862231c0091561117e0048aaa8893002450d4445801228e2213c00915410236004808c884b0024551442180122a32202c009155910060048a5687ff002452c43fb80122a921fbc0090b450fc60048ce287d3002459843e1801230f21e6c00919790f2e0048cde8793002467343c780122fd21e2c00918e90f0e0048c6e877f002453343b9801229921dac00919b10ec60048cd6875b002466d43ab801233521d4c00919c10e860048bf0873300245964363801231c21adc00917950d3e0048b9c869300245fb433d80122fba194c009173d0c560048b62862300245cd430380122e62180c00915a50bf60048b8c85f700245b942f3801231ca165c009165d0b1e0048cdc858700245f9428580122a9a141c009197109ee0048b1e84f30024615426d801232ea135c009196d09860048c628407002454741ab801232fa0cac0091655064e0048b3283070024573415180122c1a0a5c009187104be0048c108227002461f40f980122be2045c009177501260048c36806b0ff4412402b9876060a00cc00911662f2a004c3c30042006445980f90996006401a808b0786008407c802b04f6002402480191166294466583bf0d7a132c619408b8786008407c802b04f6006402488b304ea022c06d8ceb03260efc35e84cb1889022e04583c3004203e400480491f4a332a015c019004e00ac00480f900920f0c13a802118d6320c1d383ad0736036c64383fb18fa044c07c802b078600842c6859b0051044e22d820281f31de402483c3003200ac13a8021011603e41d680db18fa054486940f9801201241e180211ba1022e02483c3003222cc13a802101f2036c5fe40498786006445980210116132c0a5402d805a0e9c1cd83ad0092044a045c019011600b41d3839b08020ffc097814b803200d4045412f8f2a0a3c0474113816a1012024c3a70476012419440db805a0e9c08983ad00360d847c640a387e21eba045c019116603e404584ab0b323e9a045c02b00120f0c00c88b301f20084045904b172e163418a859503f203c2045c02b0012298c00c88b301f209d463284ab04c231a42c88fa680ff10a426540359b4e143c1d683a7078600840a5402b80e6006600c808b001201fc7fc87790505006603f83bf07720064045802b0b32036c051803514422cf438d81ab15f9036e045812f01b640dc136412f832a04bc15e807c825f00643fe802a80ff0064004808b005601fc1428429025e2c8a03fc019047a00ac2ae83c304d609e4142807f095200d408f8028850b09ac04580db00ff01fc142427984d609e4214826c857b00cc755428580322d64015426b803209ac0154135890a10c409a428388522c8213cc08b092212ac575426d811612742558ae8826b10cc136408b826a022c00c802b0b3208f41e183b704f207541098a9d1e1a35bc37183b9077e007c6bf856700d601bc26c808502720e1c00e831084f3022c00c8009005616641098a9d1b423c343a883bf05fa33242148cc2826b04d4045828483671ddc23f87a1122904d601981b3003207540158599047a0f0c1098a9d115a3c3413c83010dc6368419d83b9077e36642438d630eee2c6c6bf86cb0ea2159c31e8085026a363426c8283046a0e641d885b885070bf462041b381160a1400c802b0b32084c78683bf011608f41e181b3163633a20d9c02b0032166417d41ab9ffa2d2a0cac019047a0cf208fc043035d03d607a81a081c706446d1822305063ef2045c08b003200ac109805f1b421d440f3823d0aba0f0c07184a9005216b4004802b003216644768ccc81c7006486c802a81170064015821300be36843a881e7001216641e180e308520064015821300be36843a881e7001216642ae83c701160f346cc84870c7a416424e8dc9198d038e6ef82ea8057065401582c7058500ae07182c7001206540158a9904ea0f0c2e040e3858e006400481951d7a30ca015c01900120b1c0ca81ab0056047c7cc808b8786022c0d9402b8032065416381ab001233141e18f99117e038c6ba81b30056128c2c681f919a506ae163801900120654530805f1b421d446198cc5047a0f0c7528fe9003e13a4665419584ea06ac7fe8b4b032a0b1c0518b3f077e006413d82cb1671028e00c823d014506ae0ca82c7160206541638019111636843a881ab167e09ec47641ab832a0b1c00c888b1b421d440d5828d88522ce20d5c019058e00cc24e8d930356)) (q (ReplayFast.packedGroup 6 0x358c035822d00da004c052404f85be112a025c0bd0e161c3433686d705d100b62ae85908033083c24a814e800b001474480731166132c7cc9015051e1be421982dc800f171c17d4005a02a04a4003802103da012c039802d074e0014085801907720efc1e2812f04c23ce410c84a119261b6c37080a30966190c6838ddb017603140ae834d01b900660108005021640540948027003601cc00c840107fe0f8413c82131f821b6c0518d07029604fc02780e106290066002810b202a04a4013801b00e61d7410586e30db61b2c683808b0032073c278845f050a028c054808f0b85022e6839015025200840138073079a0cb41e5813f009e0384194401984164054094801b004e01cc00c80a9027e013c070834e8033009c80a80731166137c1788593031614b400b82050a02013c0574005a02a04a401080731166006416183c701160bac44581cf000a1b6c08c832d027e0e82016d015025200840f68007003601cc45981cb005a006416183c7039e00142c98119037206d4046402d839600840f6801b071208ec0168006811f0384027402d80360e2401381410942009c79486e11a4e376c371870d0216006c1c484d9202a04a4016815b0172015c0e2809701ce03dc05d820b0342062c00b820501d2023a05dc07306c604fc17d4097804e042c79486e11bb64054094815b0172015c0e2815d056a1b8c386802100e6025c1dc83bf078a086420d80bb034225dc0c68238812f042c79486e11bb64054094815b0dc61c3410580970349072e00d838909b240540948007004207b403988b30802022c1ff8133025e0f8408585930426018437186e11afe36443658ddb163a074c2ac855b094202440ae815b07da0cfc20d80bb0d8e072c29841ed8036290a003c02d0096362400d80731166009c19e83c3084e01240109015076a04a479c86e11bb6001c2e783b307123b7419c81ed00ae02e408187051b2e0eac33b83ac800f00841da8f390dc61c346c88d7f0db6082c17880770006001c0c5808d040a23740f8c2d70605050600d8f470bee0ddc02b40b5816a21c44b3841b12c502d605a886f082a259205ac40f081a21da054c8b30b9e117c14282c304da0b1c0858394805b05041c0804b01520a9414b801b00e622cc26280b50ce600b42a38dd903e100b60258073116613141c08021005a02d40548673054a0a5c15483b30c5235a42e9867f0a2600a4358858a85530aa415082971b12006c7bb80a9815240520a0c14120290e062dc82a9054a362400d8e650716351c77180aa8097006c1c08e65070a0ecc2f1804b00e606bc1528ecc8097399400d838507660e042f182a51a8e0aa415082971b12009c035804b1466236c2c585870d6a1ac433945e39cca006c1c283b30702178c14f8d47202a0ce42c545e5878e0f341e5824b0651178e4599015085210bc0a245c3858e04fc1a742f3804216ac1f8859705e516ae2ce858f0789093e03982fb003203cc2d542498492093c42c45bb9002202420688028b5701cc17d83630032092c13045a38b46207c20a87c48b47103c20687cc85670acc76b421187e60842236c073087a06540108f290dbe35ac38c8447218a0f32223cf290dc2376c2e1434d85a21ca41a64195832a168c1a98398872b028c031432d87820ff42448d150d92325c23681290cde01bc2c5801f0729028e1e083fd09121b6c37086c90e96349c64b846d0ab2156c728897d088e0cb4051860a8b47065401083e90b56064c2dd85a302a202141098139086a0c0471e80de8b47168c2d5c3f300420fa4321849f0b3e16ac52f45bb9eca01b4706813f024240142dd45df96760654282849315d2383c59a45db87fa1d243cf45d9820602fc25945cf9c020ec22e6c213076917262ac855b0e7515ee79486df1e4e15ea2e3c3f3017e128410845c38942343a2ddc085019a1ed405f80c1030503d60e68d6b0e1203d22dcc3b317c1136e2d885b905b1075e2db85870b1211dc61283d70746136c0e081d7040916e668681971cb90b660ff820504620b6416b8dae8b630e141c1800f0c1208ec0ff8205209e10ea2d3c2cf0b4d16b67168ef28b5712dc0a841b580420f1c57f895b05ae0d6c04581b5040916a610583e08b4f042484f45a5968a2c344428b36895f12bc01445a39eca064a2d0c30d1175167e1098166895f164425744238846203a2cdc64314bd16661a1867280a30f9427980508b2b351424240518b12014469545918b1a165c01442f58cfe0bd22c2c6450c960eb220ec7eb0fde105c208841d0fce1fa467f87b68aff29cc194457b94e60bf22bcc3eb1e39079635986e11a4e07922bac8b302a112962528b088ae71e1c18a44ab843612aa25bc219096d021e26c80868acf011c11845618616275a2abcbcd1b9a2f922a9c16f1d462faa297c0c115e114ae3a28da10a533ce4293c7870115144609183e509060c642bb434387c60a2a0aac0211e5e195c25d87a320c505260a4883902aa22a2145c99705160fe2122c10b0965055e12383d511c2234c12288b682ab02e40ab8154821b043425080bf07e60d0a286c5930b3a2d1a282c4ad09422cea05bc5af016e38b44534503839e24fa27bc7d9079e1f72278c26d039e09e20aac855122e055445544ed886a0482274c4c50f92139624a84a107551376217830086870d0c3b044db9746) (ReplayFast.packedGroup 6 0x2b32045c005013a2b3403d808a813b001404e8fe300ed0276002809d15b20ebc54085c500320f6a04ec09d02022b3204ec005141e28340a3809c820304040598ad48203001412a84bb159a393403bc07715b103be077800480ef01dc56d800501662b54077c42900a101de077807d04260184371870d1b2235fc2c9823d0a2a00140808acb03e6073c178807703162b3c2d981ff0b420812080c0ef0aba08f400280f78b663e6405640ef80fa084c03086e30e6a364456e8169039e2b2c7cc8da90b4e2b3a059c0b315b622140778adc816702cc105892b159502ce7e086e31b2210f403e823d0a2a051c1f28101159607cc0e780f702d2136456e8f7b0a2202cc32c85f50b1104061a0809081ef0f940e781691a062b740c581fb0b120da410240ef800a128421e823d0a2a051c2ae859304a62b3c2d98f9903f2035c56581f309b60f442814019800a01ec566807d15ae051c0778adb153a084c3708ddb019a125405f835300321c146cb815f15aa2b3c094812d15ba0cec32d84bb029222644398317061a21e443d85f1055503be028800481b70d4c56a80bf092a051c06680050f9212ec56e8d970dfa36840288a9d15b502a609582b280a30f9471680db00a20e8c369847b07ce02a421d86370b1102a61d186d307ce10b4227829d1b55014606d83e51c5a02a40328051085a10ac0718e8702aa3bc40778a0d142e092c51040e394820f942c381c10b2a0812028c0a901b6236c1f285890c6e36bc07183e5090615f402886ad0d522432071c20701b602a46ab83e500ca038c2c4866f01ee000403186db1a0e1b247748ad1092a04f207bc5890cde03dc0808b2104962b52080c48f1f821b6c37086c91bb602bc568812b193211c2071c0a900ca2e0459a40db87ca02a4032842f01c6002c00f80330062246c24285870cde351c241838b040e0fac07b8b350942036a07bc09101ee2c8207cc091166d03de24a80ae81c707741f280e90b5a13ec27980e30536270c14e8a2303e61b4c12040e9885e0f940748343071503a600780e79eae01ba071c3e50b5a0dfc6cd40e18cde02ba06dc975166902a603c85bf1ac6383c1f280a912a2177417c800b07ca014421b828b071502a61f280791b46058c3b480a88177162421a848116a9027603d867108fa2da47b2806d0abe02ea033c67f0c86163c30d862309ad01960c1806515d6388403383e5090a10d426881d900de0eec5aa406780ce060c0328aeb08522ba403d8ae102de044403086e11a4e38845788aef0c860ada033c18300ca2bac7108af108522ba4035806d0016004c094813f040a07fc08c809d01160b3c1038aef15c23c145098a110222037437a86f31afe1cd43708e6104de1d7426c8ae301c62b7a032c46101ae060c032801300de04a403d8ae102de036c032819115be004c0378197031611845098a11085e2ba4070848500ce14847538ae30ca63dec26c88b481c3060c03d8ae102de01940c88adf00be1b6c009818b15de0bc45768fd3065a2b92032c06500de3d5c094818300f62b840b780db9a920462032c205030601ec019803100ca036c16d82d5066e2d54242858b07a63544652846a81b700cc5728205030601ec570816f01b610bc16b8ae915c60454030832d0db5036e0198ae5003e08140ff818300f62b8431d8a7d044e2bbc2b88a9c81af01ac0368013005e26f47ab814481930ebc7c240c595d21ffc59d40bb8b6e09a2015c361005502e608e862b031224d47e28534815f0f042ed40a98a26161a052c1cd017a3c0472540a38b961f9204dc235194a026c1e7817113e9026e19289ee80af0f4c1ea89c6809f100c20485d5052e18a200dc3e50aed001e3b380e6800b006c002842f02060014003802100ae1b846ed80bf202a04a409f84e502b50016003804f00fa008400283eb017e015c36f86e915120ca418182130942116c122405780c23d242e6404f8042036c214814700fa00141f5804f00c21b6c36f8d150dd202fc04d8a8900020bf43cf8310800f00840398057000e0f0c06d8429049d015e039842f00ad013e2f28213049d006e02780210146006c3bb8129073212541f484b70bb1006e13d8195028e006c0468399092a0ff43b68301023602fc066810311b6211a051c4290329025e3708ddb1ba9013e0a38103019a02fc00d808d032a054401083e90426051c04287b500c2046c04b86da8037013c2328449003603e40ca808f927a007485d807f86c23b2c1bd85bd0b81013e00d804f011e00840a3807e813f3ff4101408f80e604bc08484290032052a02bcb810785013e00d804f00ae00840a384ca80af0b7c00d804f004e001406a8143032210d474a404f809201cc0978021021a0f8200dc08f032a051c00d84c5004201cc0cc82df0212013c118812709ca231a00dc0270286051c010801b00e6001416f809f06da386415c82c1086a015c080837b08661e6c09189330c5a032204fc021000a0b7c7e88147004201cc002819905be1ecc093804f04620bba047c08f00e6001402783eb020a09fc05f809f0cda384204bcd07085211a2047c147011e0b7c2b5408f80420fa426e81090d661b846ed86db0d92341c371870d042e0b7c06b808f0252374c0c98f650b6a0e6483f84951e8623040c5900905c209ec0d187ab09be0b2a047c08b16aa097471c408b9b46)))) (q (q (q (ReplayFast.packedGroup 6 0xe141c583d30a6e161a064c0cd1105031629080b99a8a38ea04dc1ff061e0812021c0bb085e036436d8d0700fa39047c0827500c2015c56b801900ca12f403c8fbf12a2010c6128ed5108a236456e80b91a560d7408e84930c0101860778051032a0fa40a8821313b6137201ac3eb00ae03bc01a806500c22c2c24a809b08aa113406681030189026e03280bb020901fe14c82a703de1552030c07f006a019405d83eb085e01f400c80610dbe1ba4393407f806a019400280bb07d6015c0778051019201fc07c85930136024450e8a1f092a03441f180d702021dac57d8b7d05b104066d4863b092e37b41e883d313d5034601a8065092a02ec1f580f90192001426f8afb02020e8c59083c107fa017c36d86df1a2a1c8420f409b80ca001402b84a3166901fe02b803500ca001461284c707d602ec07780510122287405b4035813611942248195006a01fc2178ecb08aa01f4283805107d2015c077802d032a05340f9811f1175026e01a8079013500d602b80ef02a22c2c50a827500f2211414b8e8102c6381418d8b0d1ac603c430d80351609026e70281630176026c5138a29108a0a5c089842f097a115456e878901a1044e02b8b410176403c59d409b80a2026c2cb850d1685026e02b8ed51a56162402b8d631fb63b54695831b07d60144089809b16862c9459e83fd022a2cdc221832d0ebd045621784bd08aa0ef2089c487093e177c217845500fa114c0f0409b8c36015c6b18fdb063602ec1f580510226026c08a8b3f0b3e2cd208ac61b201e3234590409b8c3601441e7837b13c627b408a83fd164e2c8426f864301362bda08ac05700a22cfc59a84df0c86026c57e4113863610bc25e845500fa23e2082c0ef020902ee0778051040e02ec58786eb04162c02082c0911611040626c8ca4819301440488b38816f3f8c1f18df305b2003c05b40c5817e212202bc10100ae02ee10980ef043222fc5794057805e019400280bb075e015a05dc057005e019400280bb096a379a05dc057005e019400285af005e019400283d7090e1e3405d8057020200bc032800501de3f8c0628b0915f60d2c79c81031ca903162cd8100817700bc0328b3b0b8e02ea02bc101005e019400280ef0852015c08584a11f821b8469380c5096a044c2f7811b01e103160628057005e019400283d70b1a128408a40c5805e019406280571f821b7c39084a10852040400280ef07a607e408980c9024603c42c781048247015c0178065018a001425083d303f210a408981010237164c08ac02f00ca124400240c9805e09940324057818a10a4080802f00ca00140778b09166e164c08a805707a607e459b80ef161200142828b3b0696186c4d189410191015e59b80ef161200bc03280050ad20f5c2828b3b0696015a08ac02f00ca001406284b507a2045418d8d2f070504562148b37005e019400284b51676186c0778b09018a121c0808593019103162148101005e019400280ef155e1414089811516122cec2c9834b0c36046c062894102fd046e1ec880507b904560178065000a10a455781130a0a040408581150b26046c27684f6823700bc032810b085213b43ea4115805e01940028429155e141408080ef0b3603c2089c101005e019407785a480af186c02b8941132904361e981098da611fc3bb41058c360322080c051051a00bc5c0806481df03940028b8900c9039603d831e8193015c10e40bb886a0062028c0510041020623b858880a3020402883e50175022e0728e3a81030f942c481fb044e08ac0ec8e3880ef07440ea8bb4807b07440ea8c0e805f36c4017803302723e0413a803d00ee12e40454077886a36c400981ff007a088c70680790042002c1b280ab015a06bc299853d070d00f63c084291c1a01e40ca80211b62004c0ff8207027238ec0178033003e0d941188015061e0c342188407019201f4031807701021b7c06d8d6b013a07ac01e40db8042190c2bf40c989723c5a052c1af05e641c4482409d94be025e166826a811719dc09a40818356044c76080f080ef0f0c7528048809700e4061852e8007000c60283a9014a03c43b885b700ed000e04b8c4d0192020413f808b1682027467a81d1042a012c0cf8003073d03260458b41012e313404e8cf503a23abc05280f1012e31341d48f291e7233b415d8cf6814b027467a8097189a022c5a0820b009a044403e842f19d9027604b8c4d01162d041d4809d180a02f423e80f1039a0294666802500761b446d084a8814b0ea423e80f1013a301404b8c4d01162d040e680bd0416040c3ae86e30dbe1c346b586e90076029400183eb034213647ae409d875201e40b14097812e16246a28da8812f0ea42d78cf50b6e03c40458b411f3236a445f8ea321a23332045ce01075101de29085888033001404e807b159a00641d780768033027400c8005013a01f40458add00f62b341a58147012e2b5407784b115b6033410984ad017e21cc43e8fc31091025e002809d00fa01ec566808b15ba221456d8ec31596025c3ae409d9ac6027456d808b15ba032456680db110a2b5206dc42901922b3456b807d01b5032600285b715a2001423e8ad901162b7430d809d15b6163c0648ad518522b5c06383fd13d2250444b82688193022c56e8ad9097e2b6a059c5fd1409027600280ef01922b5456c80b303ba) (ReplayFast.packedGroup 6 0x1f343e484110f8d01de705838a8093012403b807912d101de02484510092049c09082d70115012605d803507d6024425d85b3098219fc6a683e300ee0f4465280cd0516265c1fc85d70c0e17e40698153016e07cc7ba81331fea01240cd8099107e213c158884a816f00d402c80b681a700d465285b300b2353405b8035019a00640f98f751fea030406940778122130402c80d68087010c45088a50a322272021c0770085034e425884d0ac62142048c05901220f3c1c383830016113406a84c705f236ba048c09101770e0c1c583d11c15024602c8091089a131a039c03500e5024602c80791daa023e695858880e70a440fb901680b310a403d404792e6011a024cc07012233ba01bc1b7006e1a5c34586a5137500de01b86930d3e282a01bc9b70d0a26e2011c023006b07745c480e5017603bc01a82eb03ce041201ac0e501de016401a8283006e10a4135403781ca01cc00c80370af500d603980190186039405d811301e601743708ddb03ce1ddc094844702b60564243833b011e139424d80350b6a37c433b80d3111e2bd41148048811f03940f380ef013e023c214805901ca02ec16380d30295023e03980e504ea023a089c0bb01ca03bc02c803706220bf409b834f01a615ca077c0e504ea02ec01b807300320e340778445023235cc85b83030b820c52077c0bb01de039429480e5017603bc02c83a11eca0d243708d2713f610a419e405980e6006408980251712016407280bb1cae14ac3cf41139712044c02c80e51cae0baa089cd9f01ca02ec0f380591cae0416161852701a701cc484801880b3118407280bb00e6006401b810505fa00cc0898119092a030c0f3806f069e04a419a805901a612640468787043e0c540fa821903a2215a089c0e5006e04146cf82fc820b00dc13a80730032327c0c2811881df01cc00c80f30f5902ee05d8ef5006e0ca405d8d9f078e03cc07780a9079503be01b83290176367c1e380f300e60064019806f0252111c07740bb80e6006405d80e5079a0f2c01783c71ae603be21483b4817701cc00c80e504ea0f3464f8185078d016614b8eea806f2c0c21780e50042039402c80bb086a00da05dc0e515fe023402c80ef0176094c1d640bb80b22bfc05d80ef0cd2039457f808d00b204141a38585043610d4264825a81df039457f808d08de03bc1e340bb95fe016433480e5011a02ec08983c91dc20ed205dc05901ca02ec01b411381ca016408980bb0991044e072805915fe02342c2871e820b11bc0f2833c8203060413381010d3e1a5c4d8410184ce26cc3528a04814f078c1714059847a039413a867f086a2c0c21784c5004216d4716811502362bfc6f880590a2a029c1ac8af50cf2279c0808263055a188408e86c3081224cc33588910bd204144d2897913de0c8c0dd823307ed041616989e1081a2772053c1db0062070a02cc0e5085e16d46f8878715fe023421a8b03023609d471681150042131403980591af634cc082825904be029c0df8586814f045408082730592029c499866b0baa0c22082cb03085e1e1c2da843502090166072842f15fe008458182750b6a38b408a8435023e01640398df1098a044c84883590d8624cc33585d5019a0c2208fc5b51c5a09d413188e906b101662da8aff1606016413183710b11016657f87871f9e0394581842f011a10d408d85b5098a162433c837100b2069c089caff040e43443c380e5085e16d40108b03086a01cc0898018823b37cc28586210aa20dac36141059ac6368c0824035876200d4161411b89ca0cf424483a0822b0a5c150813b03d1041670b80e5004238b413a8073003204041b38105040e044e08a80e500e60064089805f0db61b8468a8d270236052c13c80250782387a08dcd1503a2071c16183b1050a117c163826d0216001c82d874b004a0f041c983910c920f7c2e4411587e20f3426983e0820b039401080730032098c0e281050227039403980190956017c36f8d6b1a2e09b44648278820b0ed41e383cd06ae3ca2080cbdb03d103be23683b481d703bc07588690a4a226a07cccc9201e330a077c8a110d6146c44e40eb8a2e147c43340838c8e190c04140df993e334203bc5170a46228a011c077004503661e780d90616102c40f40d9881a104440e40d18816218a05fc86d082e2192044c02f086a0a1a040cc250b5e020203dc43500f6380400c407b818200bc03d8119200a02fc04481d7179a05bc031804d0dbe2fec37485791fc62ef41d7838309b2142205fc07b005e401408c8a7b13fd01ee017807b086a0484700801902161284017803901860334245407b886a38040179005024202fc03d80cd1086034405f87b5108611cc00c83a3075e036462b8cc281b3006402682431079034600c83a318ae319203dc07300f63b6205dc13f00d90196012832680c325341cd839d053a143c765405784322f7479c405189420842021c89b0a3a227a01ac10b088d0066030803500ae00646b1806b02c6368c06b800b002638141c58d471f41006603080bb01a23e64021803500ae03bc028807900ca03642d883a307a6161c0e08205059e0b5c06f801881b3018403c806501de015c01a80431f0209d461283af0b5e121c26383830b0e162408182ff0a721adc090815709490346030803501de014446c86f901d601bc3bb800b0062)) (q (ReplayFast.packedGroup 6 0xbc6b180c70072002c7df84bd12a20dec13a8047007a18442fb87a512e500fe03c802f1ac6031c01c800b007a07544b9801d09fa00fc1bd8043012a011c1bb8049103a1f14209881a80930124205840f0f91012641084190f8d011e06c88211036105c4124043801601e46b18039007a07544b9801d007e0dec27e802f018e13041e78d2f012211d4021804719a1010e11082e502f605dc2cb85a305ce010c677404799f233d45638ac519e2084c1fe83950087206c2208826807f01e40178d63018e002c7d98385090e13041f581711a5e02440ef842319ea0e5c668403d806a01e40178d63018e002c01e803f1f6627f43f284870b1a368c2a3877f08461f0a01fc03500f200bc6b180c700160dec01f8da30a8e1dfc0fb82c10ce6168c2dd83cf049a208a01fc079008500f603c802f1ac6031c005803d06f600fc021c7e90fce102c207840d0fd61edc3f784c1126900fe01a8da3035a151c3bf80b4807b00d43f281ad0fe5003601e80470046002c26c803f09f625cc006816f00be3a8c02186de807f011c01f80230aa6301a023c00b09e600fc0118fe3010e2f0a01fc047075e00fc011816f1f2e01241668bb88093002c0438022808f00fc0118a9d0dbe35ac0b7800b09b225cc68b803d008703d45dc403f9fc6008c54e86df1ad600ac01f80c110222fa2015c01d1ffa0e8c3698277005500fe01a8a9d0dbe35ac37186cb1afe15740b7800b09b2164c75188ad03aa15b42988699007e2fb400f80f70322039a011c035008601e40248a4904ea002c0238bd309f60f9427584f90b5a2454011811906be2f32023c035008601e40248a4904ea002c26c804b179e013c02b8361008d015e01a8bb50046015a027c03507461b945e4404b806a010c03c8435009e0e8c025404f806a10d4021807900922f4400585691a5e03c43fb810d009701945e44049806a002c1d78fe309e62ed45e982191f2e0b345e4404786a62f32021c04702c6358c0058da31a8e010a023c0351ac62f24012804717a611e41f284870091011e01a81631ac62f245e8800b1b46351c02385b301e2013c5e784930095013e01a861b02c6002c2d98d2f1ac610cc2148557093e00d42ab856f0c861582023c0350aba011c0b18d6317922f440058da31a8e0f74243804b179e2abc6148d2f01e2155c30d80670c8602ca025c025203202ba023c03502c6358c5e4802517a216341ee848700922f4c2c780f1155e011a024c0351792292413a800b1dfa011e2c480e1179d010e0178e050122162a01ec3a30211006e0818e84801b00d45e88be91a2e05bc74c400b806a353402c8049184a002c03c80951b46358c00681f30efe07dc11a8187058204c40c484550bba3564055400d801601e446c8da5001601e481f8059001601e40248c251ac638146a680c708f2006403b8035083a1fd44b985668017012402c8d4d0032006c7b583a3001a002c01e8043019a030405f8860808700647ed80cd0182218c436841110c900f601a803d00160034024801b1ed60e8c2d9808b184a353400c81f30642016c6bd801d046a011c810804b1d96030402080430da23fd4748404b853601ca023cf6b0b66355406986c308a630ea01ec04900363dac1d185b3184a2f12005c00d0092006c7b583a30b66309402c8d4d038a002c1038ca10382117437580d6802f00d4667821318d1002e01a800d0092006c7b583a30b66309402c8d4d0032011c0128017001600f406b4017804a03e401a8025003e071422e803d0382007411a82ed002d011e6a68046801700d4005801b085e03da023ceb90031002e01a804900363dac1d185b3184a01646a6801909063cbc7bd8659040e34ec2c48587038208141b480e90016007c1c583eb1ade272c01180070ed5003600d85b3001a032c7bd400d803616cc0658d4d00320124612801b1ed60e8c06080cd057e16cc02c804b1a2600340d881ff038203ac09980d710b6219c0ce8856801b00d400d80490b6630940258889058a1afc33a82ad052217e46898f6b06fa353400c83a30182033402c804f057e184433f879b008e003432a90511a49011e16f804710b221ac42e832304e209240498236809700d46a680190092309400d8f6b074603040668059009e16cc11a838b03e6003c0ff8457008e218406888648037022c0248c2500b2006c18d8d6907060a4c1e9808e8037012402c8d4d0036018402583e501c6236c06685988097006c03080c9013202dc0458d4d0032033402580ba80c318cc024805900660e8c7ae806108f60c7204cc0990116012402c80c507a60322062c0c501fd026601a801b01160164399833301be026406440df87463d7474086d2803700d402480590036037c1d18f3b1eba1b4c1eb85811d021ccc01b40df8036022c024805901920f4c0809089011d035e01a801912e6272c0118c9f18d1035601a8295053e0dd2069c1bf02f1032602480591a9a0e0c7ed80c8803700d400d808b009230946a68019019a012c05b80bb194a277a05dc059000601246128d4d00320e8c1e980410da21b3c6d08d150176010c28084d5006a03c454e8cd2817733f466840b7806a016400180f1009230946a6801912e607546528c090746037a04cc3d30b110246290806c811701246128d77011601de18d80768117353400c80491ac603040668059018e) (ReplayFast.packedGroup 6 0x12e0308014805301bc00980288083009c037403b802a19fc01d804b02d60102025c0150076000400b867f009605b40b0813100fa091c039854911de237c34f88ea8097000400d8001002a00ec030803f8252001401f80571a9100ee33f804b009a02e200dc021002e0054030803b0426006a026c001005e021201dc01500b200ea025c0010cfe01262c4858b0a7601ca020c2c5013100b60c882231f79007e016858d044a029a00ac0011b5a081c00a804b00c61b6c68386df00821ec402480170cfe01340358df90b12007c0368d45093a07f401f404d840e012c03186e11bb61b6c68386e30e6a012400b867f00e601ac6fc801300da0b3c0948f9b01ba0de4046803f060e0c3c7d08d450a760882025c11100930084020867f003a0ed4024808d040e00746fc89db03e1012600e82df021e161433487e0808300740208125175e049a020c30d1bf100ee00e80050742403c19e4039803a03ea019c2990546012a016c02d014e1a7c3498a08805b029c4da868513650076000801d00ca01140608061005a019c032801d00c2030402280330f72005c37580390f6e073410983e08073019400e80610182011400b80330f721bac01c87cb004615342a2854b0a7e3cec1c183f508b210a4494403984861eea019c01d002e019402280c100c200cc01c822311b100e60328067087a012416f831906260c3418b87cf0f821efc3de85f10c5e0abc168872b0e5a1c743d482810c9a193c0e685970d321edc3e5807b0f9900ce00e806500c20304022802d8d5e1ed200ec02d127a007401c80331ffa09dc0d94039800200b4032802f007600e401780708073000401c806480771094372842080732b2401c8360805b00040178065002e010401681cd12e6052c3728f9704f100b603b804100ca0304000802f009a00b400b8a9d0dbe35ac01d801f00de3e447558e8302ca01f423f88831076213403dc54b004501de03280c1009a005c54e86df1ad6406c01d4041809a019400b80c10002084c54e8351059a1b7c13c8d6b074a25cc020404d80ce00040328017005e0f2c1f0820b0dca0f3403b83a507e210bc03e804c80ef019c000802f0796019437283cd085e01f40268f9707e10196032807580b20052032c02700ca001402b842f13b60462038c09f0dca0fea033c001004100d67cc803480cb016c035403980720eda030c03900fd011601c80cc807b00e401e402580720092011c03900450066022801880b701d400c405980e20062013c027003101360268016805700ac717405782de005a028c0210151011e10780168087373400b402d805a005a01fc02f027e0462015c1d5002d00a60ff83070409006e00283c6802f000400b8067003610bc4ed8056802f000400b805713b6006e0108077117e086400d40178002005c02d802f00c2028c014832b008500a60008017057a016a00bc001000a02f400b8067020e0fcc0288057086a01847a882f70ec5005e000842900c2362c36d8d071dae10bc02b40159c060062006c1310029002e2c680ab07e216340578028800f084c2d44001801a380400c8c571c020064006800712ba000401580ad03aa09d400584ef09fa011c01f8914800f0164214800d0206017400080590056001c00584fb001a380400c86df1ad61c646648017205210bc5c940598016000427d800d1c02006400381471fea00ac03d805d0dbe35ac38c801701f1000600380ad1c0200644b9800d1b161b6c683800103a2019421480911dae10bc02c4065800e00040568e010032022c1a9807b012500060068d8b0dbe1ba436d8007015a380400c8973001a04cc6838ee7000202cc0438429085e024476b8064816713fc00640ad801a362c36f800d1ad638046f48018806b00d4056402d806a00b2052c035014902be01a85aa815700d425740a9806a0bd2051c0350ae9026601a8330805300d40144095806a0bca049c035128d024601a89ca811f00d4399408b806a1daa043c0350e71021601a8dd6810300d437c407f806a021203bc035078901ce01a81ae80cf00d41e14065806a2de2030c03506c5016e01a835a80b300d45ae4057806a0bea027c03506e5012e01a8374809300d41184047806a3192021c03504c100fe01a8a62807b00d40fb4025806a07ba011c03503e5006e01a812e800f006c003843d001613d44ab401b875e003470080190186001c0a380cd0419001e0118e010032001c00584f31fc600340a384d902a6006c4cd8c450206018c0e68b188037380400584f3001a001c7f183af003216bc7cb878d007a0734105801b199640a46e1401b804a006a01ecc33193e312a011c0071fc60ebc0068e010032002c26c8a9d0dbe1b846b58ddb1f2e008c83180c30a121c6461a81030e7d008e06787191859001e01a800b09ea139c7f183af001a380413a802301e241842e28e4d150201fc243800718f2040c0548ea716e9001e00c80c102163ca43708ddb02b604a40f3800707d610fc1c24007806a001c6b98c668047008c33f800d028e309404084c6804700d41d78275001613d42738fe31c0216bc03f8914801b380400c800b004600340178079007a0ebc7f184f509e60e3c7d989fd1f7e150c0488475090e16342998f3b018e108c051880f102a077c0e6840d00060e5c61a403d8072002c021803f09f625cc01e404380f2))) (q (q (ReplayFast.packedGroup 5 0x2c1b7832f0101006600a800f00f20082007c67f001200cc06a804f00160b040478275013201040168024801300040108001002a002400d8061007d002600c80010cfe003c0398009001600540178059002200dc03e80668033000433f800f00e6005c014834b0016005405882c9126e357c7da80191afa008c02c400f8002005c014834b0012002c00f854d0a7e151400c800f07d6162c00e802f0cfe00e2007c00b0002005c014834b003e15142a68019005e19fc29f8389001e3e8200fc00b145e007a01cc0111a8a00e41da88d7079500e600e807d00ba1b6c68380170b3e0c0c4888d648033007400a8061067a0f1c02b80192196059a00fc01f020100a6000800b038a00e42c6801d002e00a41da8f490dc6364412b88bf0b51007e000867f003d00a600b8213005100e6000867f003e000400b800b038a19fc0808937007626cc4d189ab0072159443a4039803a005c1da818f091a00e201dc01d0cfe002c08089370592000400b80950b2e16742a083b5080a118c0888f490dc2349c01d869b0c7e19044d0899f099e13843ba8fb50d9a0fbc4ce403b803a00041da89a71c26129c01cc3cb005e0f1a014c7d31539007e00e84cd005e130a004c001003a007c00b808d068a002409288e70c8e191401083b4803f00a421a8039003d00a600e8435003e005433f8079098d007e21a80290036007c00580150cfe016c01d81011a560a7c14985af007900ee01b854f0a960f5a01bc2c90c4a00f42e8829f0cf9007e005867f006e3f5c00f40298016005433f802f00f204c40148d45006e007c2a580728053005403c8009011a005c014820f002a005c1a280790016071433f80630dc6364439a81c904a2095c04a859704ce1a6c2a089371bea263c48c88e7135e26b418280530c1a06f430e85f309c609f443f80a10ef500a600a801700f202341a28009001623844d381a7041206a402a82008017007400a867f00760134017805900f2005c2618d8d001600dc0808d4500e608fc0f38029026238ea008c131005e045c0084029803a025c06d809c8017007400a804d00f20084017867f1b1a130c01d816b02e600a4005807300d60a2403e801188720042014c01d002a01340b9816b00f201640f38047040e025c014801d002a013403c8021005e19fc6c684c30012020c47d4047803a0054026817300f200bc33f8d8d098601b40468009008e231a036c015009a05ac01440119a8a19f40768011174101ae00a804d00f219fc039803b00d605d40be80a480d7013401d8015020205cc47b4067814a05d4080403f807e0102026c04d004e005402d8065803600fc037404d8002) (ReplayFast.packedGroup 3 0x3401582c6801b403c003c021002e22fc003400b802e000400e800b07420cf402b87850db6341c117808480170074233833c8013000400e80090cfe002c010866880170004007800b0036002433f809b0026224c006806f1f223a0c03e80fd00922392007c015004e016c02c8064801700bc0254009802a002c00482c1001e01640b5801100320092008c00f002a00240b5805900160b04008803d003300c40374011801e0054004801f02e605f400880190df6078200cc00f0012007c1aa801502d600bc00582c10cfe184c4e885e103d1004633f800f0032002c00f854b0a82160c0088034803f19fc00a80190012)) (q (ReplayFast.packedGroup 2 0x14030801d00060004002814701860114044801d0006051c0008005008a030c274400380020024005802f000e0034028835300050036004801d005e01441d64007803a002c0108007001a0ed41d8800f0eee09ac021802700b201a2007c01d025204c46a48302801b002c03a800b000e00bc02f86df1ad6) (ReplayFast.packedGroup 0 0x181470002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27905 : (runProg 6 (evenMask 217) (s27905,get4 s27905 0) p27905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h36 h38 h44 h71 h74 h85 h98 h102 h108 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u87 := (R u119 (R u85 (R u71 Z1190 71) 85) 119)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u71 Z2000 71) 101) 119)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have good : Claims4 f s27905 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4850 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),Z5858,(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117)⟩,⟨Z2214,Z7479,Z2214,Z2214⟩,(R u121 Z2979 121)⟩,⟨⟨Z398,(R Z5012 u36 36),Z398,Z398⟩,⟨Z1329,Z6513,Z1329,Z1329⟩,⟨(R u109 Z2424 109),Z7678,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3265⟩,⟨⟨Z681,Z5180,Z681,Z681⟩,⟨Z1524,Z6803,Z1524,Z1524⟩,Z2594,Z3472⟩,⟨⟨Z825,Z5601,Z825,Z825⟩,⟨(R u98 Z1758 98),Z7345,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u119 Z2837 119),Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4876 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1125 85),Z6010,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7516,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3096⟩,⟨⟨(R u27 Z518 27),Z5047,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z6608,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2448 44),Z7711,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3281⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z5342 u36 36),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u27 Z1554 27),Z6850,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2656,Z3574⟩,⟨⟨(R Z906 u2 2),Z5733,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7376,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2879,Z3868⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z4910,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1203,Z6278,Z1203,Z1203⟩,⟨Z2348,Z7552,Z2348,Z2348⟩,Z3170⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5089,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1425 91),Z6679,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2481,Z7782,Z2481,Z2481⟩,Z3315⟩,⟨⟨(R u71 Z768 71),Z5400,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1617,Z6877,Z1617,Z1617⟩,Z2682,Z3620⟩,⟨⟨(R u91 Z977 91),(R Z5765 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1969 37),Z7407,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2900,(R Z4740 u8 8)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z4943,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R Z1248 u87 87),Z6388,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2382,Z7642,Z2382,Z2382⟩,Z3203⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5141,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1501,Z6781,Z1501,Z1501⟩,⟨(R Z2562 u34 34),Z7811,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3376⟩,⟨⟨Z805,(R Z5469 u36 36),Z805,Z805⟩,⟨Z1647,Z7311,Z1647,Z1647⟩,Z2758,Z3743⟩,⟨⟨Z1028,Z5819,Z1028,Z1028⟩,⟨(R u121 Z2093 121),Z7443,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2941 121),(R Z4766 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4856 u8 8),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1106,Z5871,Z1106,Z1106⟩,⟨(R Z2221 u108 108),Z7485,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5018 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1356 u74 74),Z6530,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2436 44),Z7684,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3269⟩,⟨⟨(R u6 Z685 6),Z5191,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1531,Z6823,Z1531,Z1531⟩,Z2623,Z3491⟩,⟨⟨Z829,Z5647,Z829,Z829⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7350,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u119 (R (R (R Z2856 u87 87) u103 103) u117 117) 119),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4886 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,Z6028,Z1132,Z1132⟩,⟨(R u109 (R u101 Z2304 101) 109),Z7521,(R u109 (R u101 Z2304 101) 109),(R u109 (R u101 Z2304 101) 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z544 91),Z5062,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z6614,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2452 44),Z7722,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3291⟩,⟨⟨Z724,(R Z5375 u36 36),Z724,Z724⟩,⟨(R u27 Z1565 27),Z6855,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2665,Z3591⟩,⟨⟨Z920,Z5737,Z920,Z920⟩,⟨Z1850,Z7387,Z1850,Z1850⟩,(R u119 Z2888 119),Z3879⟩⟩,⟨⟨⟨Z184,Z4914,Z184,Z184⟩,⟨Z1210,Z6304,Z1210,Z1210⟩,⟨(R (R Z2354 u38 38) u45 45),Z7557,(R (R Z2354 u38 38) u45 45),(R (R Z2354 u38 38) u45 45)⟩,Z3175⟩,⟨⟨Z596,Z5096,Z596,Z596⟩,⟨(R u91 Z1429 91),Z6764,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2485,Z7787,Z2485,Z2485⟩,Z3321⟩,⟨⟨Z778,Z5408,Z778,Z778⟩,⟨Z1623,Z7293,Z1623,Z1623⟩,Z2690,Z3647⟩,⟨⟨Z995,(R Z5774 u36 36),Z995,Z995⟩,⟨(R (R Z2035 u8 8) u38 38),Z7425,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2904,(R Z4744 u8 8)⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z4947,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R Z1252 u87 87),Z6464,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2391,Z7656,Z2391,Z2391⟩,Z3208⟩,⟨⟨Z656,Z5147,Z656,Z656⟩,⟨Z1508,Z6787,Z1508,Z1508⟩,⟨Z2571,Z7833,Z2571,Z2571⟩,Z3415⟩,⟨⟨Z810,Z5490,Z810,Z810⟩,⟨Z1651,Z7316,Z1651,Z1651⟩,(R Z2777 u38 38),Z3750⟩,⟨⟨Z1033,Z5832,Z1033,Z1033⟩,⟨(R u121 Z2106 121),Z7457,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2946,(R Z4791 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4863 u8 8) u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z5970,Z1110,Z1110⟩,⟨(R u44 Z2229 44),Z7504,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 Z460 10),Z5029,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u91 Z1378 91),Z6580,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2440 44),Z7700,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3273⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z5218,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1539,Z6828,Z1539,Z1539⟩,(R u119 Z2639 119),Z3539⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5691,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1787 u36 36),Z7365,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2871,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4900 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1147 u70 70),Z6248,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u109 (R u101 Z2313 101) 109),Z7535,(R u109 (R u101 Z2313 101) 109),(R u109 (R u101 Z2313 101) 109)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z554 91),Z5077,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z6619,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2463,Z7727,Z2463,Z2463⟩,Z3295⟩,⟨⟨(R u71 Z752 71),(R Z5379 u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1585 91),Z6860,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2673 u36 36),Z3599⟩,⟨⟨Z931,Z5747,Z931,Z931⟩,⟨(R u98 Z1857 98),Z7392,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u119 Z2892 119),(R Z3979 u8 8)⟩⟩,⟨⟨⟨Z188,Z4919,Z188,Z188⟩,⟨(R Z1222 u8 8),Z6348,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2359 109),Z7563,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3192⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5104 u87 87),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1469 u21 21),Z6770,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2503 57),Z7793,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3352⟩,⟨⟨Z784,Z5432,Z784,Z784⟩,⟨Z1632,Z7299,Z1632,Z1632⟩,Z2695,Z3690⟩,⟨⟨Z1005,(R Z5780 u36 36),Z1005,Z1005⟩,⟨Z2055,Z7430,Z2055,Z2055⟩,(R u121 Z2931 121),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R u71 Z384 71),Z4958,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6484,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2405 u45 45),Z7662,(R Z2405 u45 45),(R Z2405 u45 45)⟩,(R Z3232 u55 55)⟩,⟨⟨(R u10 Z672 10),Z5165,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1513,Z6792,Z1513,Z1513⟩,⟨Z2578,Z7839,Z2578,Z2578⟩,Z3443⟩,⟨⟨Z815,(R Z5535 u87 87),Z815,Z815⟩,⟨Z1655,Z7334,Z1655,Z1655⟩,Z2792,Z3756⟩,⟨⟨Z1037,Z5848,Z1037,Z1037⟩,⟨(R u44 Z2129 44),Z7463,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z2953 57),(R Z4802 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4867 u8 8) u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u6 Z1114 6),Z5998,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u44 Z2236 44),Z7509,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3052⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z5040,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1382 91),Z6592,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2444,Z7706,Z2444,Z2444⟩,Z3277⟩,⟨⟨Z701,Z5266,Z701,Z701⟩,⟨Z1546,Z6834,Z1546,Z1546⟩,Z2649,Z3550⟩,⟨⟨Z883,(R Z5713 u36 36),Z883,Z883⟩,⟨(R (R Z1812 u97 97) u103 103),Z7371,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2875,Z3859⟩⟩,⟨⟨⟨Z141,Z4904,Z141,Z141⟩,⟨(R (R Z1173 u7 7) u55 55),Z6264,(R (R Z1173 u7 7) u55 55),(R (R Z1173 u7 7) u55 55)⟩,⟨(R u109 (R u101 Z2322 101) 109),Z7541,(R u109 (R u101 Z2322 101) 109),(R u109 (R u101 Z2322 101) 109)⟩,(R u121 Z3144 121)⟩,⟨⟨Z565,Z5082,Z565,Z565⟩,⟨(R u91 Z1421 91),Z6664,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2471,Z7771,Z2471,Z2471⟩,Z3308⟩,⟨⟨(R u71 Z759 71),Z5390,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1598 91),Z6871,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2677,Z3614⟩,⟨⟨Z935,Z5751,Z935,Z935⟩,⟨(R u37 Z1880 37),Z7402,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2896,(R Z4736 u8 8)⟩⟩,⟨⟨⟨Z192,(R Z4938 u87 87),Z192,Z192⟩,⟨Z1239,Z6371,Z1239,Z1239⟩,⟨Z2368,Z7637,Z2368,Z2368⟩,Z3199⟩,⟨⟨(R Z639 u5 5),Z5123,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u85 Z1482 85),Z6775,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2541,Z7805,Z2541,Z2541⟩,Z3359⟩,⟨⟨(R Z798 u8 8),Z5457,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1641,Z7304,Z1641,Z1641⟩,(R u37 Z2706 37),Z3696⟩,⟨⟨Z1021,Z5789,Z1021,Z1021⟩,⟨(R (R Z2059 u102 102) u103 103),Z7436,(R (R Z2059 u102 102) u103 103),(R (R Z2059 u102 102) u103 103)⟩,(R u121 Z2935 121),(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R u71 Z388 71),Z4984,(R u71 Z388 71),(R u71 Z388 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6501,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u109 Z2412 109),Z7673,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u119 Z3246 119)⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z5175,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨Z1517,Z6798,Z1517,Z1517⟩,⟨(R u98 Z2584 98),Z7850,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3463⟩,⟨⟨Z820,(R Z5569 u87 87),Z820,Z820⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7339,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2801 u117 117),Z3786⟩,⟨⟨Z1041,Z5852,Z1041,Z1041⟩,⟨(R (R Z2166 u74 74) u108 108),Z7474,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2975 121),(R Z4809 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4851 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5863,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z2217 u108 108),Z7480,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z399,(R Z5013 u36 36),Z399,Z399⟩,⟨Z1344,Z6514,Z1344,Z1344⟩,⟨Z2427,Z7679,Z2427,Z2427⟩,Z3266⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z5187,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1525,Z6818,Z1525,Z1525⟩,(R Z2616 u55 55),Z3475⟩,⟨⟨Z826,Z5606,Z826,Z826⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7347,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u119 (R (R Z2853 u103 103) u117 117) 119),Z3811⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4879 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1126 85),Z6014,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2246 44),Z7517,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u27 Z524 27),Z5048,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1389 91),Z6610,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2449,Z7718,Z2449,Z2449⟩,Z3282⟩,⟨⟨(R Z721 u70 70),(R Z5363 u36 36),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u27 Z1558 27),Z6851,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2658,Z3575⟩,⟨⟨(R Z908 u2 2),Z5734,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u98 Z1845 98),Z7383,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2884 u55 55),Z3873⟩⟩,⟨⟨⟨Z176,(R Z4911 u36 36),Z176,Z176⟩,⟨Z1205,Z6280,Z1205,Z1205⟩,⟨(R (R Z2350 u38 38) u45 45),Z7553,(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,Z3172⟩,⟨⟨(R u44 Z583 44),Z5090,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1426 91),Z6692,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2482 u108 108),Z7783,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3316⟩,⟨⟨(R u71 Z770 71),Z5403,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1620,Z6878,Z1620,Z1620⟩,Z2684,Z3642⟩,⟨⟨(R Z985 u87 87),(R Z5768 u36 36),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2011,Z7408,Z2011,Z2011⟩,Z2901,(R (R Z4741 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z4944,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R Z1249 u87 87),Z6460,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2387,Z7652,Z2387,Z2387⟩,Z3204⟩,⟨⟨Z647,Z5144,Z647,Z647⟩,⟨Z1504,Z6782,Z1504,Z1504⟩,⟨Z2563,Z7812,Z2563,Z2563⟩,Z3378⟩,⟨⟨Z807,Z5473,Z807,Z807⟩,⟨Z1648,Z7312,Z1648,Z1648⟩,Z2764,Z3745⟩,⟨⟨Z1029,Z5820,Z1029,Z1029⟩,⟨(R u121 (R u109 Z2096 109) 121),Z7453,(R u121 (R u109 Z2096 109) 121),(R u121 (R u109 Z2096 109) 121)⟩,(R u121 Z2942 121),(R Z4784 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4857 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u6 Z1107 6),Z5872,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u44 Z2224 44),Z7487,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u1 Z417 1),Z5021,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1357 u74 74),Z6532,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2437,Z7686,Z2437,Z2437⟩,Z3270⟩,⟨⟨(R u6 Z686 6),Z5192,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1533,Z6824,Z1533,Z1533⟩,(R u119 Z2626 119),Z3493⟩,⟨⟨Z830,Z5648,Z830,Z830⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7352,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u119 (R (R (R Z2858 u87 87) u103 103) u117 117) 119),Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4887 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,Z6234,Z1134,Z1134⟩,⟨(R u109 (R u101 Z2307 101) 109),Z7531,(R u109 (R u101 Z2307 101) 109),(R u109 (R u101 Z2307 101) 109)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z546 91),Z5066,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z6615,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2453 44),Z7723,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3292⟩,⟨⟨Z728,(R Z5376 u36 36),Z728,Z728⟩,⟨(R u27 Z1570 27),Z6857,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2668 u36 36),Z3593⟩,⟨⟨Z921,Z5739,Z921,Z921⟩,⟨Z1851,Z7388,Z1851,Z1851⟩,(R u119 Z2889 119),Z3881⟩⟩,⟨⟨⟨Z185,Z4915,Z185,Z185⟩,⟨Z1212,Z6316,Z1212,Z1212⟩,⟨(R Z2355 u38 38),Z7558,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3178⟩,⟨⟨Z608,Z5098,Z608,Z608⟩,⟨(R u91 Z1430 91),Z6765,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2486 u108 108),Z7788,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3326⟩,⟨⟨Z780,Z5409,Z780,Z780⟩,⟨Z1626,Z7295,Z1626,Z1626⟩,Z2691,Z3651⟩,⟨⟨Z996,(R Z5775 u36 36),Z996,Z996⟩,⟨(R (R Z2036 u8 8) u36 36),Z7426,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2905,(R Z4747 u8 8)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),Z4948,(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103)⟩,⟨Z1253,Z6472,Z1253,Z1253⟩,⟨Z2400,Z7657,Z2400,Z2400⟩,Z3209⟩,⟨⟨(R u109 Z660 109),(R Z5150 u36 36),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1509,Z6788,Z1509,Z1509⟩,⟨(R u98 Z2573 98),Z7834,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3417⟩,⟨⟨Z811,Z5491,Z811,Z811⟩,⟨Z1652,Z7317,Z1652,Z1652⟩,(R Z2778 u38 38),Z3752⟩,⟨⟨Z1034,Z5839,Z1034,Z1034⟩,⟨Z2117,Z7458,Z2117,Z2117⟩,(R u57 Z2947 57),(R Z4792 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4864 u8 8) u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1111 6),Z5972,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u44 Z2230 44),Z7506,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z471 10),Z5033,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1379 91),Z6582,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2441 44),Z7701,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3274⟩,⟨⟨(R u10 Z690 10),Z5220,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1540,Z6830,Z1540,Z1540⟩,Z2644,Z3540⟩,⟨⟨(R u65 Z866 65),(R Z5709 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1788 u36 36),Z7366,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2872,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4901 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1170 u21 21) u55 55),Z6258,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u109 (R u101 Z2316 101) 109),Z7536,(R u109 (R u101 Z2316 101) 109),(R u109 (R u101 Z2316 101) 109)⟩,(R u121 (R u109 Z3137 109) 121)⟩,⟨⟨(R u91 Z555 91),(R Z5078 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z6620,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2465,Z7729,Z2465,Z2465⟩,Z3297⟩,⟨⟨Z754,Z5382,Z754,Z754⟩,⟨(R u91 Z1586 91),Z6862,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2674,Z3602⟩,⟨⟨Z932,Z5748,Z932,Z932⟩,⟨(R u98 Z1860 98),Z7396,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u119 Z2893 119),(R Z3991 u8 8)⟩⟩,⟨⟨⟨Z189,Z4922,Z189,Z189⟩,⟨(R Z1224 u8 8),Z6356,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2361 109),Z7565,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3195⟩,⟨⟨(R Z616 u108 108),(R Z5108 u87 87),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1470,Z6771,Z1470,Z1470⟩,⟨(R u121 Z2516 121),Z7795,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩,⟨⟨Z787,Z5436,Z787,Z787⟩,⟨Z1634,Z7301,Z1634,Z1634⟩,Z2696,Z3691⟩,⟨⟨Z1007,(R Z5783 u36 36),Z1007,Z1007⟩,⟨Z2056,Z7431,Z2056,Z2056⟩,(R u121 Z2932 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u71 Z385 71),Z4959,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6490,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2406 u45 45),Z7663,(R Z2406 u45 45),(R Z2406 u45 45)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u6 Z673 6),Z5168,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1514,Z6794,Z1514,Z1514⟩,⟨(R u98 Z2579 98),Z7843,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3446⟩,⟨⟨Z817,(R (R Z5543 u36 36) u87 87),Z817,Z817⟩,⟨Z1656,Z7335,Z1656,Z1656⟩,Z2794,Z3757⟩,⟨⟨Z1038,Z5849,Z1038,Z1038⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7464,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 Z2955 57),(R (R Z4803 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4868 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u6 Z1115 6),Z6000,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u44 Z2239 44),Z7511,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z5042,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u91 Z1384 91),Z6605,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2445,Z7707,Z2445,Z2445⟩,Z3278⟩,⟨⟨Z707,(R Z5317 u36 36),Z707,Z707⟩,⟨Z1549,Z6836,Z1549,Z1549⟩,Z2651,Z3564⟩,⟨⟨Z898,(R Z5714 u36 36),Z898,Z898⟩,⟨(R (R Z1813 u97 97) u103 103),Z7372,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2876,Z3860⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z4905,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R (R (R Z1174 u7 7) u21 21) u55 55),Z6270,(R (R (R Z1174 u7 7) u21 21) u55 55),(R (R (R Z1174 u7 7) u21 21) u55 55)⟩,⟨(R u109 Z2325 109),Z7542,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u121 (R u109 Z3150 109) 121)⟩,⟨⟨(R u44 Z572 44),Z5084,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1422 91),Z6674,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2475,Z7772,Z2475,Z2475⟩,Z3311⟩,⟨⟨(R u71 Z761 71),Z5393,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1606,Z6873,Z1606,Z1606⟩,Z2678,Z3615⟩,⟨⟨(R u27 Z941 27),Z5752,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z7403,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,Z2897,(R (R Z4737 u8 8) u87 87)⟩⟩,⟨⟨⟨Z193,Z4939,Z193,Z193⟩,⟨Z1241,Z6372,Z1241,Z1241⟩,⟨Z2371,Z7638,Z2371,Z2371⟩,Z3200⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5125,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u85 Z1487 85),Z6776,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2542,Z7807,Z2542,Z2542⟩,Z3372⟩,⟨⟨(R Z799 u8 8),Z5460,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1642,Z7306,Z1642,Z1642⟩,(R u37 Z2708 37),Z3727⟩,⟨⟨Z1022,Z5793,Z1022,Z1022⟩,⟨(R (R Z2060 u102 102) u103 103),Z7438,(R (R Z2060 u102 102) u103 103),(R (R Z2060 u102 102) u103 103)⟩,(R u121 Z2937 121),(R Z4762 u8 8)⟩⟩,⟨⟨⟨(R u71 Z389 71),Z4995,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1307,Z6502,Z1307,Z1307⟩,⟨Z2415,Z7674,Z2415,Z2415⟩,(R u119 Z3257 119)⟩,⟨⟨(R u10 Z678 10),Z5176,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1518,Z6800,Z1518,Z1518⟩,(R u98 Z2586 98),Z3469⟩,⟨⟨Z822,Z5591,Z822,Z822⟩,⟨(R u98 Z1752 98),Z7340,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R Z2802 u102 102) u117 117),Z3792⟩,⟨⟨(R u85 Z1073 85),Z5853,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2170,Z7475,Z2170,Z2170⟩,(R u121 Z2976 121),(R Z4810 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4852 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),Z5869,(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117)⟩,⟨(R Z2219 u108 108),Z7482,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z405 u70 70),(R Z5014 u36 36),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R Z1354 u74 74),Z6515,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2433 u103 103),Z7681,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3267⟩,⟨⟨(R u10 Z683 10),Z5188,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1526,Z6820,Z1526,Z1526⟩,(R Z2620 u55 55),Z3486⟩,⟨⟨Z827,(R Z5613 u36 36),Z827,Z827⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7348,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u119 (R (R Z2854 u87 87) u117 117) 119),Z3814⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4880 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1128 85),Z6020,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7518,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3100⟩,⟨⟨(R u27 Z531 27),Z5051,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z6612,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2450,Z7719,Z2450,Z2450⟩,Z3283⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z5366,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u27 Z1559 27),Z6852,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2660,Z3579⟩,⟨⟨(R Z909 u2 2),Z5735,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u98 Z1847 98),Z7384,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u119 Z2886 119),Z3874⟩⟩,⟨⟨⟨Z179,Z4912,Z179,Z179⟩,⟨Z1206,Z6284,Z1206,Z1206⟩,⟨(R (R Z2351 u38 38) u45 45),Z7554,(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,Z3173⟩,⟨⟨(R u44 Z584 44),Z5091,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1427 91),Z6697,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2483 u108 108),Z7784,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3317⟩,⟨⟨Z773,Z5404,Z773,Z773⟩,⟨Z1621,Z6880,Z1621,Z1621⟩,Z2686,Z3644⟩,⟨⟨Z989,(R Z5770 u36 36),Z989,Z989⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7410,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2902,(R Z4742 u8 8)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4945,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1250 u87 87),Z6461,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2389,Z7654,Z2389,Z2389⟩,Z3205⟩,⟨⟨(R u109 Z648 109),Z5145,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1505,Z6784,Z1505,Z1505⟩,⟨Z2568,Z7814,Z2568,Z2568⟩,Z3380⟩,⟨⟨Z808,Z5478,Z808,Z808⟩,⟨Z1649,Z7314,Z1649,Z1649⟩,Z2771,Z3746⟩,⟨⟨Z1030,Z5824,Z1030,Z1030⟩,⟨(R u121 Z2100 121),Z7455,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2944 121),(R (R Z4789 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4858 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5966,Z1108,Z1108⟩,⟨(R u44 Z2226 44),Z7501,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u1 Z424 1),Z5022,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1358 u74 74),Z6570,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2438,Z7697,Z2438,Z2438⟩,Z3271⟩,⟨⟨Z687,(R Z5198 u36 36),Z687,Z687⟩,⟨Z1534,Z6825,Z1534,Z1534⟩,(R u119 Z2627 119),Z3495⟩,⟨⟨(R u1 Z833 1),Z5656,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1765,Z7362,Z1765,Z1765⟩,Z2859,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4898 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,Z6236,Z1136,Z1136⟩,⟨(R u109 (R u101 Z2310 101) 109),Z7533,(R u109 (R u101 Z2310 101) 109),(R u109 (R u101 Z2310 101) 109)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z548 91),Z5069,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,Z6617,Z1394,Z1394⟩,⟨(R u44 Z2454 44),Z7724,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3293⟩,⟨⟨Z734,(R Z5377 u36 36),Z734,Z734⟩,⟨(R u27 Z1572 27),Z6858,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2670 u36 36),Z3596⟩,⟨⟨Z922,Z5741,Z922,Z922⟩,⟨Z1854,Z7389,Z1854,Z1854⟩,(R u119 Z2890 119),Z3882⟩⟩,⟨⟨⟨Z186,Z4917,Z186,Z186⟩,⟨Z1216,Z6320,Z1216,Z1216⟩,⟨(R u109 Z2356 109),Z7560,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3181⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5100,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1446,Z6767,Z1446,Z1446⟩,⟨(R Z2487 u108 108),Z7790,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3341⟩,⟨⟨Z781,Z5412,Z781,Z781⟩,⟨Z1628,Z7296,Z1628,Z1628⟩,Z2692,Z3661⟩,⟨⟨Z1001,(R Z5776 u36 36),Z1001,Z1001⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7428,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2911,(R Z4748 u8 8)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),Z4949,(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6476,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2403 u45 45),Z7659,(R Z2403 u45 45),(R Z2403 u45 45)⟩,Z3210⟩,⟨⟨(R Z665 u69 69),(R Z5153 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1511,Z6789,Z1511,Z1511⟩,⟨Z2574,Z7836,Z2574,Z2574⟩,Z3420⟩,⟨⟨Z812,Z5492,Z812,Z812⟩,⟨Z1653,Z7319,Z1653,Z1653⟩,(R Z2779 u38 38),Z3753⟩,⟨⟨Z1035,Z5840,Z1035,Z1035⟩,⟨(R u44 Z2118 44),Z7460,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u57 Z2950 57),(R Z4795 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4865 u8 8) u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1112 6),Z5984,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u44 Z2233 44),Z7507,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z472 10),Z5038,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1380 91),Z6584,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2442 44),Z7702,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3275⟩,⟨⟨(R u6 Z691 6),Z5221,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1542,Z6831,Z1542,Z1542⟩,Z2647,Z3546⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5710 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1791,Z7367,Z1791,Z1791⟩,Z2873,Z3837⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4902 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1171 u7 7) u21 21) u55 55),Z6260,(R (R (R Z1171 u7 7) u21 21) u55 55),(R (R (R Z1171 u7 7) u21 21) u55 55)⟩,⟨(R u109 (R u101 Z2317 101) 109),Z7538,(R u109 (R u101 Z2317 101) 109),(R u109 (R u101 Z2317 101) 109)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z557 91),Z5080,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z6653,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2469,Z7731,Z2469,Z2469⟩,Z3298⟩,⟨⟨(R u71 Z755 71),Z5383,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1591 91),Z6869,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2675,Z3603⟩,⟨⟨Z933,Z5749,Z933,Z933⟩,⟨Z1863,Z7399,Z1863,Z1863⟩,(R u119 Z2894 119),(R Z4733 u8 8)⟩⟩,⟨⟨⟨Z190,Z4930,Z190,Z190⟩,⟨(R Z1225 u8 8),Z6368,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 Z2362 109),Z7634,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3196⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z5111 u87 87),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u85 Z1475 85),Z6773,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u121 Z2529 121),Z7803,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3355⟩,⟨⟨Z789,Z5439,Z789,Z789⟩,⟨Z1635,Z7302,Z1635,Z1635⟩,Z2698,Z3692⟩,⟨⟨Z1008,(R Z5784 u36 36),Z1008,Z1008⟩,⟨Z2057,Z7433,Z2057,Z2057⟩,(R u121 Z2933 121),(R (R Z4758 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u71 Z386 71),Z4962,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6492,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u109 Z2409 109),Z7664,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u119 Z3239 119)⟩,⟨⟨Z674,Z5170,Z674,Z674⟩,⟨Z1515,Z6795,Z1515,Z1515⟩,⟨(R u98 Z2581 98),Z7845,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3447⟩,⟨⟨Z818,(R (R Z5544 u36 36) u87 87),Z818,Z818⟩,⟨Z1657,Z7337,Z1657,Z1657⟩,Z2797,Z3775⟩,⟨⟨Z1039,Z5850,Z1039,Z1039⟩,⟨(R u98 Z2148 98),Z7465,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2973 121),(R Z4805 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4869 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1122 85),Z6006,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 Z2242 44),Z7513,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3074⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z5043,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u91 Z1385 91),Z6606,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2446 44),Z7708,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3279⟩,⟨⟨Z713,Z5323,Z713,Z713⟩,⟨Z1550,Z6838,Z1550,Z1550⟩,Z2652,Z3566⟩,⟨⟨Z901,Z5718,Z901,Z901⟩,⟨(R (R Z1814 u97 97) u103 103),Z7373,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2877,Z3861⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z4907 u87 87),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1201,Z6272,Z1201,Z1201⟩,⟨Z2329,Z7543,Z2329,Z2329⟩,Z3158⟩,⟨⟨(R u10 Z576 10),Z5085,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1423 91),Z6676,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2476,Z7773,Z2476,Z2476⟩,Z3313⟩,⟨⟨(R u71 Z764 71),Z5394,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1608,Z6874,Z1608,Z1608⟩,Z2679,Z3616⟩,⟨⟨(R u27 Z954 27),(R Z5761 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1959 37),Z7405,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2898,(R Z4738 u8 8)⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z4941,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1243,Z6384,Z1243,Z1243⟩,⟨Z2374,Z7639,Z2374,Z2374⟩,Z3201⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5136,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1496,Z6778,Z1496,Z1496⟩,⟨Z2545,Z7808,Z2545,Z2545⟩,Z3373⟩,⟨⟨(R Z801 u8 8),Z5462,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1644,Z7308,Z1644,Z1644⟩,Z2753,Z3729⟩,⟨⟨Z1025,Z5798,Z1025,Z1025⟩,⟨(R (R Z2061 u102 102) u103 103),Z7439,(R (R Z2061 u102 102) u103 103),(R (R Z2061 u102 102) u103 103)⟩,(R u121 Z2939 121),(R Z4764 u8 8)⟩⟩,⟨⟨⟨Z396,Z5005,Z396,Z396⟩,⟨Z1318,Z6503,Z1318,Z1318⟩,⟨Z2418,Z7675,Z2418,Z2418⟩,Z3260⟩,⟨⟨(R u6 Z679 6),Z5177,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1519,Z6801,Z1519,Z1519⟩,(R u98 Z2587 98),Z3470⟩,⟨⟨Z823,Z5596,Z823,Z823⟩,⟨(R u98 Z1753 98),Z7342,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R (R Z2803 u102 102) u117 117),Z3794⟩,⟨⟨(R (R u85 (R Z1089 u69 69) 85) u87 87),Z5854,(R (R u85 (R Z1089 u69 69) 85) u87 87),(R (R u85 (R Z1089 u69 69) 85) u87 87)⟩,⟨(R u44 Z2175 44),Z7476,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2977 121),(R Z4811 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4855 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,Z5870,Z1095,Z1095⟩,⟨(R Z2220 u108 108),Z7483,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z406,(R Z5017 u36 36),Z406,Z406⟩,⟨Z1355,Z6516,Z1355,Z1355⟩,⟨Z2435,Z7682,Z2435,Z2435⟩,Z3268⟩,⟨⟨(R u10 Z684 10),Z5190,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1528,Z6821,Z1528,Z1528⟩,(R u119 Z2621 119),Z3489⟩,⟨⟨Z828,Z5636,Z828,Z828⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7349,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119),Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4881 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1130 85),Z6026,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7519,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z541 91),Z5058,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z6613,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2451,Z7720,Z2451,Z2451⟩,Z3284⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z5374 u36 36),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u27 Z1564 27),Z6853,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2662,Z3589⟩,⟨⟨Z910,Z5736,Z910,Z910⟩,⟨(R u98 Z1848 98),Z7385,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u119 Z2887 119),Z3875⟩⟩,⟨⟨⟨Z182,Z4913,Z182,Z182⟩,⟨Z1208,Z6296,Z1208,Z1208⟩,⟨(R (R Z2353 u38 38) u45 45),Z7556,(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,Z3174⟩,⟨⟨(R u44 Z585 44),Z5095,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1428 91),Z6699,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2484 u108 108),Z7786,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3319⟩,⟨⟨Z777,Z5405,Z777,Z777⟩,⟨Z1622,Z6882,Z1622,Z1622⟩,Z2688,Z3645⟩,⟨⟨Z992,(R Z5771 u36 36),Z992,Z992⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7423,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2903,(R Z4743 u8 8)⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u87 87),Z4946,(R (R u71 (R Z347 u69 69) 71) u87 87),(R (R u71 (R Z347 u69 69) 71) u87 87)⟩,⟨(R Z1251 u87 87),Z6463,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2390,Z7655,Z2390,Z2390⟩,Z3207⟩,⟨⟨(R u109 Z654 109),Z5146,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1507,Z6785,Z1507,Z1507⟩,⟨(R u98 Z2570 98),Z7816,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3413⟩,⟨⟨Z809,Z5485,Z809,Z809⟩,⟨Z1650,Z7315,Z1650,Z1650⟩,(R Z2776 u38 38),Z3749⟩,⟨⟨Z1032,Z5829,Z1032,Z1032⟩,⟨(R u121 (R u109 Z2102 109) 121),Z7456,(R u121 (R u109 Z2102 109) 121),(R u121 (R u109 Z2102 109) 121)⟩,(R u121 Z2945 121),(R Z4790 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4860 u8 8) u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1109 6),Z5968,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u44 Z2227 44),Z7503,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z455 u74 74),Z5026,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1377 27),Z6572,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2439,Z7699,Z2439,Z2439⟩,Z3272⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z5209,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1535,Z6826,Z1535,Z1535⟩,(R u119 Z2632 119),Z3536⟩,⟨⟨(R Z852 u21 21),Z5661,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R Z1786 u36 36),Z7364,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2870,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4899 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1139,Z6240,Z1139,Z1139⟩,⟨(R u109 (R u101 Z2311 101) 109),Z7534,(R u109 (R u101 Z2311 101) 109),(R u109 (R u101 Z2311 101) 109)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z550 91),(R Z5074 u87 87),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z6618,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2455,Z7726,Z2455,Z2455⟩,Z3294⟩,⟨⟨(R Z749 u7 7),(R Z5378 u36 36),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u91 Z1580 91),Z6859,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2672 u36 36),Z3598⟩,⟨⟨Z924,Z5745,Z924,Z924⟩,⟨(R u98 Z1856 98),Z7391,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u119 Z2891 119),Z3883⟩⟩,⟨⟨⟨Z187,Z4918,Z187,Z187⟩,⟨Z1219,Z6336,Z1219,Z1219⟩,⟨(R u109 Z2358 109),Z7561,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3183⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5101,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1447,Z6768,Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z7791,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3351⟩,⟨⟨Z783,Z5413,Z783,Z783⟩,⟨Z1629,Z7298,Z1629,Z1629⟩,Z2693,Z3689⟩,⟨⟨Z1002,(R Z5779 u36 36),Z1002,Z1002⟩,⟨Z2054,Z7429,Z2054,Z2054⟩,(R u57 Z2929 57),(R Z4749 u8 8)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),Z4957,(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6480,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2404 u45 45),Z7661,(R Z2404 u45 45),(R Z2404 u45 45)⟩,Z3211⟩,⟨⟨Z671,(R Z5155 u36 36),Z671,Z671⟩,⟨Z1512,Z6790,Z1512,Z1512⟩,⟨(R u98 Z2577 98),Z7837,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3441⟩,⟨⟨Z814,Z5495,Z814,Z814⟩,⟨Z1654,Z7332,Z1654,Z1654⟩,Z2790,Z3754⟩,⟨⟨Z1036,Z5847,Z1036,Z1036⟩,⟨(R u10 Z2124 10),Z7462,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u57 Z2951 57),(R Z4796 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4866 u8 8) u36 36),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1113,Z5994,Z1113,Z1113⟩,⟨(R u44 Z2235 44),Z7508,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z475 10),Z5039,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1381 91),Z6588,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2443,Z7704,Z2443,Z2443⟩,Z3276⟩,⟨⟨Z700,Z5261,Z700,Z700⟩,⟨Z1543,Z6833,Z1543,Z1543⟩,Z2648,Z3547⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5712 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1811,Z7369,Z1811,Z1811⟩,Z2874,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4903 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1172 u7 7) u21 21) u55 55),Z6262,(R (R (R Z1172 u7 7) u21 21) u55 55),(R (R (R Z1172 u7 7) u21 21) u55 55)⟩,⟨(R u109 (R u101 Z2320 101) 109),Z7540,(R u109 (R u101 Z2320 101) 109),(R u109 (R u101 Z2320 101) 109)⟩,(R u121 (R u109 Z3143 109) 121)⟩,⟨⟨(R u91 Z558 91),Z5081,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),Z6655,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2470,Z7770,Z2470,Z2470⟩,Z3300⟩,⟨⟨(R u71 Z758 71),Z5387,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1592 91),Z6870,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2676,Z3613⟩,⟨⟨Z934,Z5750,Z934,Z934⟩,⟨(R Z1869 u108 108),Z7400,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u119 Z2895 119),(R Z4735 u8 8)⟩⟩,⟨⟨⟨Z191,Z4937,Z191,Z191⟩,⟨(R Z1227 u8 8),Z6369,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2367,Z7635,Z2367,Z2367⟩,Z3198⟩,⟨⟨Z618,Z5115,Z618,Z618⟩,⟨(R u85 Z1481 85),Z6774,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7804,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3357⟩,⟨⟨Z796,Z5441,Z796,Z796⟩,⟨Z1640,Z7303,Z1640,Z1640⟩,Z2699,Z3694⟩,⟨⟨Z1018,(R Z5786 u36 36),Z1018,Z1018⟩,⟨(R (R Z2058 u102 102) u103 103),Z7435,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2934 121),(R Z4759 u8 8)⟩⟩,⟨⟨⟨(R u71 Z387 71),Z4963,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6500,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u109 Z2411 109),Z7666,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u119 Z3245 119)⟩,⟨⟨Z675,Z5174,Z675,Z675⟩,⟨Z1516,Z6797,Z1516,Z1516⟩,⟨(R u98 Z2583 98),Z7847,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3449⟩,⟨⟨Z819,(R (R Z5548 u36 36) u87 87),Z819,Z819⟩,⟨Z1658,Z7338,Z1658,Z1658⟩,(R (R Z2800 u102 102) u117 117),Z3776⟩,⟨⟨Z1040,Z5851,Z1040,Z1040⟩,⟨(R u98 Z2160 98),Z7467,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2974 121),(R Z4806 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4873 u8 8),Z88,Z88⟩,⟨(R u85 Z1123 85),Z6008,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7514,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3089⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z5044,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u91 Z1387 91),Z6607,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2447 44),Z7709,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3280⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z5333 u87 87),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1552,Z6848,Z1552,Z1552⟩,Z2654,Z3572⟩,⟨⟨(R Z904 u2 2),Z5732,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1815 u97 97),Z7374,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2878,Z3866⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4908,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1202,Z6276,Z1202,Z1202⟩,⟨Z2341,Z7545,Z2341,Z2341⟩,Z3161⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5088 u87 87),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1424 91),Z6677,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2477,Z7775,Z2477,Z2477⟩,Z3314⟩,⟨⟨(R u71 Z765 71),Z5399,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1614,Z6875,Z1614,Z1614⟩,Z2680,Z3617⟩,⟨⟨(R u91 Z971 91),(R Z5764 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),Z7406,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2899,(R Z4739 u8 8)⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R Z4942 u36 36),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1244,Z6386,Z1244,Z1244⟩,⟨(R Z2381 u102 102),Z7640,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3202⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z5138 u36 36),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1500,Z6779,Z1500,Z1500⟩,⟨Z2554,Z7809,Z2554,Z2554⟩,Z3375⟩,⟨⟨(R Z803 u8 8),(R Z5466 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1646,Z7309,Z1646,Z1646⟩,Z2755,Z3742⟩,⟨⟨Z1026,Z5799,Z1026,Z1026⟩,⟨(R u57 Z2067 57),Z7441,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2940 121),(R Z4765 u8 8)⟩⟩,⟨⟨⟨Z397,Z5010,Z397,Z397⟩,⟨(R u10 Z1324 10),Z6504,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u109 Z2421 109),Z7677,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3264⟩,⟨⟨(R u6 Z680 6),Z5179,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1520,Z6802,Z1520,Z1520⟩,Z2589,Z3471⟩,⟨⟨Z824,(R Z5598 u36 36),Z824,Z824⟩,⟨(R u98 Z1754 98),Z7344,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R (R Z2804 u102 102) u117 117),Z3799⟩,⟨⟨(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),Z5857,(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117)⟩,⟨Z2207,Z7478,Z2207,Z2207⟩,(R u121 Z2978 121),(R (R Z4849 u8 8) u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27905 ok27905)
