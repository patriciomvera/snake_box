import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s37113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 129749754937412) (lf 57349)) (node (lf 29140078370853) (lf 139654083887115) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726115) (lf 8707556835206096961550) (lf 15906726115) (lf 15906726115))) (node (node (lf 5436219425) (lf 3424633) (lf 5436219425) (lf 5436219425)) (node (lf 1351139265060642852) (lf 8486367050803601473564) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 1744981) (lf 1062947927880466446) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 8707583860102396117012) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715631349909) (lf 1134993975838007326) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098979476296319124) (lf 1080989266169593896) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16846119067) (lf 108863664537670) (lf 16846119067) (lf 16846119067)) (node (lf 69827243663455) (lf 1062934181703090202) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 88521357615255) (lf 954870335869190202) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389140509) (lf 8412670159695316156468) (lf 8389140509) (lf 8389140509)) (node (lf 141302345490653) (lf 1153009474933358624) (lf 141302345490653) (lf 141302345490653)) (node (lf 3408145) (lf 90165322743844) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597603) (lf 3490133) (lf 1153042459476590672) (lf 1597603)) (node (lf 125905692598437) (lf 9298023787849274884120) (lf 125905692598437) (lf 125905692598437)) (node (lf 745551) (lf 98416223944724) (lf 745551) (lf 745551)) (node (lf 139104396091621) (lf 8117306060842591354894) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29138736029715) (lf 3309953) (lf 29138736029715) (lf 29138736029715)) (node (lf 11142112670088899641358) (lf 9150611967044938924060) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232641372183) (lf 1112485875721568288) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040503) (lf 792714905660030996) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957989897410068490) (lf 1135014319756378152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564823) (lf 7084387488397454164012) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 122057804071006) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841377) (lf 7305649331493499338784) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 7010483411371519295630) (lf 1116999922857476160) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 1080969476167958586) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 96766419386416) (lf 15504007331) (lf 15504007331)) (node (lf 3277083) (lf 9445723847825856102436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 15503515811) (lf 1080950782456741916) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 108861047365702) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 78072708104206) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136348821) (lf 1135014318682636312) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477613) (lf 8264952079822667284510) (lf 4362477613) (lf 4362477613)) (node (lf 15101255833) (lf 891811143516471332) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 1153002877057892372) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 1135001672419401772) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526453) (lf 8486529189186280128556) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 78074721714190) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358904033) (lf 990879885126303776) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6509830173) (lf 131955624009812) (lf 6509830173) (lf 6509830173)) (node (lf 8657575985) (lf 1080980472223924296) (lf 8657575985) (lf 8657575985)) (node (lf 134155788370084) (lf 122055186694224) (lf 134155788370084) (lf 134155788370084)) (node (lf 3211569) (lf 9445624775231123537968) (lf 3211569) (lf 3211569)))) (node (node (node (lf 112161730035853) (lf 3342701) (lf 112161730035853) (lf 112161730035853)) (node (lf 828759099802173604) (lf 7084324429206577840156) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731143) (lf 140749501988992) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 9445723835731228196878) (lf 2023651) (lf 2023651))) (node (node (lf 14429708439) (lf 1116999920441557020) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880040) (lf 9371981904228622581790) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1117015867253227672) (lf 1062947930162167856) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 114852675792889672658419804) (lf 8117306067439661121562) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 720662262378037388) (lf 1144021519413788718) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126004372998078618) (lf 9371981913024715604014) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371950412022486253726) (lf 84671791136794) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9482770506746634698944) (lf 990879886334459936) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 864779649745649816) (lf 1135030264486920288) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1153027619828400288) (lf 1144046260170244168) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8121016361) (lf 6493920524759159963662) (lf 8121016361) (lf 8121016361)) (node (lf 3277117) (lf 990900775847247940) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 1062958370958999622) (lf 90119)) (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 9372081021903331885156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056427) (lf 6493974567954688507918) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 11611185293) (lf 8486403079600620503068) (lf 11611185293) (lf 11611185293)) (node (lf 51132995510293) (lf 98416223354900) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 738671708118220820) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393365) (lf 878297596123529256) (lf 12416393365) (lf 12416393365)) (node (lf 466967) (lf 9371981909726180720680) (lf 466967) (lf 466967)) (node (lf 51133398294557) (lf 135804450734160) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138711704186634616894) (lf 8191246166121964421146) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357582479) (lf 1035935129162006586) (lf 88521357582479) (lf 88521357582479)) (node (lf 8388976669) (lf 8486511179185817124916) (lf 8388976669) (lf 8388976669)) (node (lf 141302345490593) (lf 90169349373988) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227925) (lf 90167336009764) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 129749754937424) (lf 4630814725)) (node (lf 1026915284316102818) (lf 8486511163792654336024) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99740291233317385855844362) (lf 98417029251104) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 139104127590573) (lf 7305703364793423233038) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 878297595049787416) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702671) (lf 1117024659453181980) (lf 11879702671) (lf 11879702671)) (node (lf 14967038163) (lf 1112497970349654048) (lf 14967038163) (lf 14967038163)) (node (lf 2089207) (lf 990873288056537108) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776339) (lf 878300894926897196) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023575) (lf 1080969475228434476) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 1153057310131617900) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023611969) (lf 8707601881097975398432) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140627843072142) (lf 963880284506996808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 9298167921729048674362) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 120955675050052) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522847) (lf 891809487940780080) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13490266247) (lf 3514795) (lf 13490266247) (lf 13490266247)) (node (lf 8486285992611741450374) (lf 6641584557038233780252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241755205) (lf 9396215888) (lf 6241755205) (lf 6241755205)) (node (lf 140753663525040) (lf 8191246159524894654478) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 954862087519248530) (lf 878296495806578716) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751783085) (lf 9371756724247253647390) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101239497) (lf 1062947929356861476) (lf 15101239497) (lf 15101239497)) (node (lf 16980598971) (lf 1062930883302752276) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241394717) (lf 878300895061114926) (lf 6241394717) (lf 6241394717)) (node (lf 12953526441) (lf 9371981911925203976236) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 738671712144752660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224751841) (lf 1153009474127560736) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6510092321) (lf 1008923977362178134) (lf 6510092321) (lf 6510092321)) (node (lf 106115691323553) (lf 1080987069293789256) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024071) (lf 999920072951316572) (lf 6913024071) (lf 6913024071)) (node (lf 3424565) (lf 96764405874736) (lf 3424565) (lf 3424565)))) (node (node (node (lf 3154370575) (lf 3260783) (lf 3154370575) (lf 3154370575)) (node (lf 12550774947) (lf 9150368772665060474908) (lf 12550774947) (lf 12550774947)) (node (lf 7449731087) (lf 806234502782550030) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 5903651739295679725588) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768341) (lf 878296495940796446) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482931) (lf 8412490009113151242280) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 135802974158916) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719085) (lf 792718201376342042) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990878240020267148) (lf 954870335466537012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389140539) (lf 8264979113515059462196) (lf 8389140539) (lf 8389140539)) (node (lf 53332690051105) (lf 999883789067599898) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195139) (lf 9445732852826087604256) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453079192) (lf 131956696973379) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1728707) (lf 1144046260975550548) (lf 1728707) (lf 1728707)) (node (lf 6778593321) (lf 8117234003248553295886) (lf 6778593321) (lf 6778593321)) (node (lf 3375425) (lf 120952453726276) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3293515) (lf 8707854103567829532742) (lf 286739)) (node (lf 88255274414894044026257412) (lf 6641602569237720039448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 1135043461646352504) (lf 4899528773) (lf 4899528773)) (node (lf 68726792478765) (lf 8117288046444081840142) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577765) (lf 8412670146501176623132) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 1112518860265586708) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 738671710131486740) (lf 16980549861) (lf 16980549861))) (node (node (lf 1515673) (lf 900827139132686376) (lf 1515673) (lf 1515673)) (node (lf 1564857) (lf 1080959579623637036) (lf 1564857) (lf 1564857)) (node (lf 105180088500219139439820828) (lf 135805524607056) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141304358756543) (lf 1062934181703188506) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122608365609119) (lf 1144021520219095098) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658900736126092673052) (lf 1080989266974900276) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 17248821409) (lf 90169349619748) (lf 17248821409) (lf 17248821409)) (node (lf 3375385) (lf 891802893555384356) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 9445732885811436437596) (lf 4765048839)) (node (lf 1368103) (lf 1080990364607496216) (lf 1368103) (lf 1368103)) (node (lf 1925325) (lf 98418102992944) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 8707655914397899292686) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 83418980840616371454885892) (lf 900827138058944536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226767) (lf 6641602572536254922782) (lf 12819226767) (lf 12819226767)) (node (lf 14967038103) (lf 1112511164489383968) (lf 14967038103) (lf 14967038103)) (node (lf 13872528070710259515448) (lf 1153002877057794068) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 981886983952629915) (lf 954870334929666092) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639449) (lf 8412616112101741101100) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 738668413609869326) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926620958785) (lf 792721500716531744) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 2214846489) (lf 131954818703432) (lf 2214846489) (lf 2214846489)) (node (lf 12819325087) (lf 9298113881832055013440) (lf 12819325087) (lf 12819325087)) (node (lf 7852564517) (lf 140746884644932) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 1062946276330995760) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13423149190) (lf 3228009) (lf 13423149190) (lf 13423149190)) (node (lf 3825541157) (lf 8264898035527627112476) (lf 3825541157) (lf 3825541157)) (node (lf 14832738445) (lf 122057804316766) (lf 14832738445) (lf 14832738445)) (node (lf 958515) (lf 990869989521752078) (lf 958515) (lf 958515))) (node (node (lf 5838675991) (lf 878307490923020316) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607919) (lf 8486403080700132130846) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295834777) (lf 891811144321777712) (lf 14295834777) (lf 14295834777)) (node (lf 9372081034554964132026) (lf 720660608143589402) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506840682651) (lf 954870335063883822) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 9372062976718496792620) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 81373256351764) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224555201) (lf 891800694532128800) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 123705863954589) (lf 1117010368419266646) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197695665) (lf 9150611991234194735176) (lf 141300197695665) (lf 141300197695665)) (node (lf 135255434215590) (lf 122055186825310) (lf 135255434215590) (lf 135255434215590)) (node (lf 3408183) (lf 990888682427482160) (lf 3408183) (lf 3408183)))) (node (node (node (lf 95668115988614) (lf 3359091) (lf 95668115988614) (lf 95668115988614)) (node (lf 128655344124076) (lf 7896017197248293535772) (lf 128655344124076) (lf 128655344124076)) (node (lf 122059683840142) (lf 1112497969141694478) (lf 122059683840142) (lf 122059683840142)) (node (lf 9224480056518695862450) (lf 693635711844433940) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1261038683667218452) (lf 878307491057238046) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1482805) (lf 8412616109902717845544) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 129754385449028) (lf 14967087323) (lf 14967087323)) (node (lf 9445872513900345131228) (lf 8191147086930162090010) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52229017165851) (lf 1035935128759353396) (lf 52229017165851) (lf 52229017165851)) (node (lf 3959791645) (lf 8265006135112823734324) (lf 3959791645) (lf 3959791645)) (node (lf 70925010313297) (lf 792721504743063584) (lf 70925010313297) (lf 70925010313297)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))) (node (node (lf 6644080675) (lf 1144039662764933220) (lf 6644080675) (lf 6644080675)) (node (lf 97926090784102505085681668) (lf 1080989269927690336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621361843396739112) (lf 9445399576558056931342) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3522881) (lf 140746078945348) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1062958371093446726) (lf 1335431)) (node (lf 125905424130211) (lf 9150395792063801491480) (lf 125905424130211) (lf 125905424130211)) (node (lf 647245) (lf 98415821291534) (lf 647245) (lf 647245)) (node (lf 13429720636300764741676) (lf 6493992582353198022670) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 98416626352154) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 792714903646765076) (lf 16443547829) (lf 16443547829))) (node (node (lf 85231410240267290920763402) (lf 1026927928699289640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564851) (lf 8412526040109193527340) (lf 1564851) (lf 1564851)) (node (lf 123709890978005) (lf 1062970470351863900) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153061708849987774) (lf 990876587799576602) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122606218076303) (lf 1008913531800387648) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 9298194940028278063156) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 96766419140656) (lf 15504023779) (lf 15504023779)) (node (lf 3522841) (lf 90167336108068) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1630343) (lf 3211615) (lf 1630343) (lf 1630343)) (node (lf 11342766243) (lf 6346391615862070296604) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 9396215876) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 78070694838286) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626131) (lf 1026927927625547800) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719405) (lf 9371720695450234617886) (lf 3288719405) (lf 3288719405)) (node (lf 16711868629) (lf 135800424349728) (lf 16711868629) (lf 16711868629)) (node (lf 1153058410315284664) (lf 990873288056635412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143888236565) (lf 1035935128222482476) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 9371846803936382615596) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701915) (lf 78074721468430) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304359002337) (lf 792721502729797664) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6509830175) (lf 963886881576763476) (lf 6509830175) (lf 6509830175)) (node (lf 17114325151) (lf 1080990367291850816) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 1062958373106712646) (lf 130307497681061) (lf 130307497681061)) (node (lf 3391789) (lf 8117459201921619902512) (lf 3391789) (lf 3391789)))) (node (node (node (lf 221195) (lf 3195245) (lf 221195) (lf 221195)) (node (lf 101716705222821) (lf 9150341751067296202780) (lf 101716705222821) (lf 101716705222821)) (node (lf 6376005711) (lf 9396142131) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1152999578523009038) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 1008913529384468508) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607913) (lf 1080987066475216926) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950489) (lf 990888681219186736) (lf 16711950489) (lf 16711950489)) (node (lf 8658067565) (lf 6493992588950267789338) (lf 8658067565) (lf 8658067565))) (node (node (lf 88521223348365) (lf 1035935128356700206) (lf 88521223348365) (lf 88521223348365)) (node (lf 8254873627) (lf 9371846805035894243374) (lf 8254873627) (lf 8254873627)) (node (lf 8265145767599913156766) (lf 81373256597524) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141303419248833) (lf 87968312852512) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 106113677893785) (lf 1035951072684589152) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231119024) (lf 9298194951023394340936) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121016421) (lf 140746884644974) (lf 8121016421) (lf 8121016421)) (node (lf 3391803) (lf 9445732861622180626480) (lf 3391803) (lf 3391803)))) (node (node (node (lf 927837191354310790) (lf 3539315) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288703013) (lf 7084387479601361141788) (lf 3288703013) (lf 3288703013)) (node (lf 5839167571) (lf 135799216144398) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 7305631310497920057364) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 1026927928028200990) (lf 10268893333) (lf 10268893333)) (node (lf 93091568007182266614972436) (lf 9371846801737359360040) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070931) (lf 108863664291910) (lf 14967070931) (lf 14967070931)) (node (lf 1139548161054703836) (lf 891797393312874522) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 34636696870927) (lf 1144013269854871604) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362510365) (lf 9371810779537410097204) (lf 4362510365) (lf 4362510365)) (node (lf 12987084341976450695200) (lf 990879888347725856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244303) (lf 8707655926492527198244) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 1144040762276560998) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1117024664016584800) (lf 1630279) (lf 1630279)) (node (lf 7315742819) (lf 693632412504244238) (lf 7315742819) (lf 7315742819)) (node (lf 3227973) (lf 1153042459476590660) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 1153051255569743940) (lf 90117)) (node (lf 55528357437477) (lf 139654084452478) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 1117024664285020260) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 693632415322816526) (lf 16846266603) (lf 16846266603))) (node (node (lf 149536802865166) (lf 3449251) (lf 149536802865166) (lf 149536802865166)) (node (lf 11879686309) (lf 1080969474154692636) (lf 11879686309) (lf 11879686309)) (node (lf 51132995625029) (lf 1112518859862933518) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 720657311621971988) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 1135014319085289502) (lf 10805780629) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 9150611973642008690728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 120952453726259) (lf 1810525) (lf 1810525)) (node (lf 69826438225983) (lf 84669777870874) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521357615247) (lf 963877535123947578) (lf 88521357615247) (lf 88521357615247)) (node (lf 3557138461) (lf 9298113875234985246772) (lf 3557138461) (lf 3557138461)) (node (lf 123710025212065) (lf 792723703766319140) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440913) (lf 990882084149559332) (lf 3440913) (lf 3440913)))) (node (node (node (lf 106663500726406) (lf 3359063) (lf 1062971565098647632) (lf 106663500726406)) (node (lf 125906229469349) (lf 1080973871932833816) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 135799619289108) (lf 876623) (lf 876623)) (node (lf 132507057823949) (lf 8191093037137563779086) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004497941) (lf 878287699444989976) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142328850567662002214) (lf 9298185919634883772444) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12618104422856248672278) (lf 98417028661280) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974951) (lf 9445525680646158417940) (lf 974951) (lf 974951))) (node (node (lf 87421711769747) (lf 1144021519011135528) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023615) (lf 9297996777246626889772) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 1153057309192093790) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841345) (lf 738678305187987488) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8191075032088930599054) (lf 1135014321366990912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 9298023806540972556346) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 1153018271026380848) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293467) (lf 8707863092075386617892) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 11745419399) (lf 9150296715071022415900) (lf 11745419399) (lf 11745419399)) (node (lf 5436448837) (lf 135802974732358) (lf 5436448837) (lf 5436448837)) (node (lf 141303419347121) (lf 1152999578522910734) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 810733705035423890) (lf 1144021517937393688) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362477609) (lf 8412526032412612132894) (lf 4362477609) (lf 4362477609)) (node (lf 16711868617) (lf 90165322604580) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 8191345242015231868948) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241361947) (lf 1135014320024813612) (lf 6241361947) (lf 6241361947)) (node (lf 12416622761) (lf 1080989266438029356) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 1152999579328708622) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358904001) (lf 999887084515262496) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 4362346521) (lf 1117009268907638868) (lf 4362346521) (lf 4362346521)) (node (lf 8657575969) (lf 9371900862525073948744) (lf 8657575969) (lf 8657575969)) (node (lf 1099008066820260004) (lf 129751768203344) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244337) (lf 990888681219424304) (lf 3244337) (lf 3244337)))) (node (node (node (lf 112161730035853) (lf 3162479) (lf 112161730035853) (lf 112161730035853)) (node (lf 11745468579) (lf 9297933718055750565916) (lf 11745468579) (lf 11745468579)) (node (lf 5302181903) (lf 140754065391744) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 8707863079980758712334) (lf 2023635) (lf 2023635))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564863656) (lf 1135039058096914462) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1117010369560772760) (lf 1112518862144634928) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224768237) (lf 8191093043734633545754) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8117288054694580748428) (lf 878304193998700596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362559541) (lf 1135039059170656302) (lf 4362559541) (lf 4362559541)) (node (lf 1843297) (lf 891797398010511386) (lf 1843297) (lf 1843297)) (node (lf 9482770504547611443392) (lf 9445723845626832846880) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1008894837821505688) (lf 1144037463741677664) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 565315) (lf 9372081006510169096264) (lf 565315) (lf 565315)) (node (lf 6912811049) (lf 666610814739972110) (lf 6912811049) (lf 6912811049)) (node (lf 3309885) (lf 999907975236206660) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 108859033780294) (lf 155655)) (node (lf 88255274414894044227608610) (lf 7084252369413516525592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 1117024664419237990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 720654010268516366) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 1080973872201269276) (lf 15906218149) (lf 15906218149)) (node (lf 64327135043605) (lf 98416223453204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 8117306064141126238228) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 878300894658461736) (lf 12416458905) (lf 12416458905)) (node (lf 516119) (lf 1117024660258488360) (lf 516119) (lf 516119)) (node (lf 68725987057749) (lf 122057803939920) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138711701987074490430) (lf 8707755000186771390490) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122606352326807) (lf 131954483085370) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658630516849915559964) (lf 1080987067951611956) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 17248821469) (lf 990882087370981412) (lf 17248821469) (lf 17248821469)) (node (lf 3277077) (lf 891802891542118436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3539287) (lf 1153051255569743952) (lf 1105927)) (node (lf 1026919682362613922) (lf 1080987066072563736) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1695949) (lf 135800424595488) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 792711605111881742) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83417800140907063963435012) (lf 878300893584719896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524477583) (lf 1135039057962696732) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134471) (lf 98417028759584) (lf 14430134471) (lf 14430134471)) (node (lf 2023655) (lf 999880487445495828) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 878304193461829676) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 9150449846254446313516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265136760400524181660) (lf 666610819571810318) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889590881) (lf 738678307201253408) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8191210140077751713934) (lf 1008916280780783688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 1080989267377553466) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 122055186694212) (lf 7315693637) (lf 7315693637)) (node (lf 3326241) (lf 96762392510512) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13490266265) (lf 3539297) (lf 13490266265) (lf 13490266265)) (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 7315497029) (lf 16577036368) (lf 7315497029) (lf 7315497029)) (node (lf 17181843632) (lf 8707754993589701623822) (lf 17181843632) (lf 17181843632))) (node (node (lf 954862087519273109) (lf 878297595318222876) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 132503030849709) (lf 8265006123018195828766) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950549) (lf 98417297440804) (lf 16711950549) (lf 16711950549)) (node (lf 17114816747) (lf 6051252716781923729434) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241361941) (lf 878304193596047406) (lf 6241361941) (lf 6241361941)) (node (lf 12953526425) (lf 1135039059036438572) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 792714907673296916) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224751809) (lf 891800692518862880) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 87046201075363972919820312) (lf 1026938375871692886) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197744817) (lf 9371954905720602493000) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 1062970467734618204) (lf 7449927751) (lf 7449927751)) (node (lf 3506485) (lf 1153018270220681264) (lf 3506485) (lf 3506485)))) (node (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15772115117) (lf 6862999529118679597084) (lf 15772115117) (lf 15772115117)) (node (lf 14966972615) (lf 806241099852414990) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 6051225691885624573972) (lf 1859795) (lf 1859795))) (node (node (lf 31338296188949) (lf 878297595452440606) (lf 31338296188949) (lf 31338296188949)) (node (lf 1532083) (lf 8264952085320225423400) (lf 1532083) (lf 1532083)) (node (lf 6376087635) (lf 12013142084) (lf 6376087635) (lf 6376087635)) (node (lf 141304224719069) (lf 7305703371390492999706) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489035404) (lf 963877534721294388) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3959857197) (lf 9297996781644673400884) (lf 3959857197) (lf 3959857197)) (node (lf 70925010329681) (lf 1062934183850901530) (lf 70925010329681) (lf 70925010329681)) (node (lf 3227907) (lf 1062937480372518944) (lf 3227907) (lf 3227907))) (node (node (lf 1008911880453062808) (lf 131956697751652) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1859779) (lf 9298276022413756923988) (lf 1859779) (lf 1859779)) (node (lf 8120770601) (lf 8191020979543525720078) (lf 8120770601) (lf 8120770601)) (node (lf 3408193) (lf 122052099571780) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 990900777055387718) (lf 548883)) (node (lf 88255274414894044227608580) (lf 8486276976612030644248) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416071) (lf 1144050660901109880) (lf 5436416071) (lf 5436416071)) (node (lf 68726792429613) (lf 8191075022739054264334) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577741) (lf 8486457122796149047324) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 98416223698964) (lf 14295916693) (lf 14295916693)) (node (lf 16980549845) (lf 9445471637450629873684) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 954870334661230632) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 6862999537914772619308) (lf 1515687) (lf 1515687)) (node (lf 105181121531399715726917660) (lf 12013387856) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153061709118619870) (lf 84669777969178) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 87421577519247) (lf 900827140743299136) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 9298185932829023305780) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 1153011673956614180) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408153) (lf 990882084149657636) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1171591) (lf 3293533) (lf 1062970465721352284) (lf 1171591)) (node (lf 3154452519) (lf 1135039057694261272) (lf 3154452519) (lf 3154452519)) (node (lf 1695939) (lf 135801498337328) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 792711607125147662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840616371656237060) (lf 954870333587488792) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 855780697969049742) (lf 8264916051025648255006) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430036119) (lf 1062947929088426016) (lf 14430036119) (lf 14430036119)) (node (lf 17249018101) (lf 891794095449096212) (lf 17249018101) (lf 17249018101))) (node (node (lf 981886983818403986) (lf 963877534184423468) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639541) (lf 8486403088396713525292) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 792711609138413582) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14167680482238421270592) (lf 8117360113933724549152) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 35736342749209) (lf 1117002671837872200) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 1080987068756918336) (lf 17114325179) (lf 17114325179)) (node (lf 6778560549) (lf 108861047046214) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 96764405776432) (lf 3260709) (lf 3260709)))) (node (node (node (lf 109962438312070) (lf 3309929) (lf 109962438312070) (lf 109962438312070)) (node (lf 97318121824421) (lf 8412471988117571960860) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480269) (lf 135804585345118) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 999877188910710798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 900827138327379996) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766697) (lf 9371846796239801221150) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711852185) (lf 1112497971423395888) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 8117288053041151606810) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 963877534318641198) (lf 86322065875085) (lf 86322065875085)) (node (lf 9150449853405299277976) (lf 9372080991117006307372) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 990873291277959188) (lf 140202699579551) (lf 140202699579551)) (node (lf 141303956250849) (lf 990879885126402080) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 106113677910169) (lf 1135024766928781398) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695649) (lf 9371972920119112007752) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108012517094375590) (lf 1153043559793819742) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424567) (lf 9445723854422925869104) (lf 3424567) (lf 3424567)))) (node (node (node (lf 113260302033030) (lf 3391859) (lf 113260302033030) (lf 113260302033030)) (node (lf 128655344107682) (lf 8264952078723155656732) (lf 128655344107682) (lf 128655344107682)) (node (lf 6510223439) (lf 78070694699022) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 6051252713483388846100) (lf 2007157) (lf 2007157))) (node (node (lf 1261038684137005078) (lf 900827138461597726) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 3825639445) (lf 8486403086197690269736) (lf 3825639445) (lf 3825639445)) (node (lf 14832853203) (lf 135805524607044) (lf 14832853203) (lf 14832853203)) (node (lf 1153060609606975724) (lf 8707655920994969059354) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 52229017165839) (lf 131954483036212) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389091373) (lf 8486367063997741006900) (lf 8389091373) (lf 8389091373)) (node (lf 53332555735073) (lf 87970326020128) (lf 53332555735073) (lf 53332555735073)) (node (lf 3383707) (lf 792723699739787300) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 131956831969382) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 9371972933313251541088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621361843262521384) (lf 5903651735997144842254) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3547567) (lf 999920069864292420) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3260753) (lf 999920069864292432) (lf 1597575)) (node (lf 99517413499043) (lf 7822284261949826400280) (lf 99517413499043) (lf 99517413499043)) (node (lf 745549) (lf 78074721787918) (lf 745549) (lf 745549)) (node (lf 13429788191944845393964) (lf 738668408778031118) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 61027123601455) (lf 8412724189696705167388) (lf 61027123601455) (lf 61027123601455)) (node (lf 1098999269653364884) (lf 806234503990509600) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 8117360107336654782484) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590831888008332066826) (lf 1035935127954047016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 8486313016404165951532) (lf 1466535) (lf 1466535)) (node (lf 139103053766869) (lf 1112518865097424988) (lf 139103053766869) (lf 139103053766869)) (node (lf 1148555360443547838) (lf 999883787054333978) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 122608365592731) (lf 1026927930309902400) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 1135039059573309492) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 990888684440748080) (lf 15772459235) (lf 15772459235)) (node (lf 3162395) (lf 8191345250811324891172) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10134610055) (lf 3277151) (lf 10134610055) (lf 10134610055)) (node (lf 11745435815) (lf 6641539521041959993372) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 16577036356) (lf 1925315) (lf 1925315)) (node (lf 13503584176538450182222) (lf 990869989521653774) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 99516339658901) (lf 1035935126880305176) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719401) (lf 6641611579735509680158) (lf 3288719401) (lf 3288719401)) (node (lf 14430150809) (lf 806241101328810020) (lf 14430150809) (lf 14430150809)) (node (lf 2056315) (lf 999880487445594132) (lf 2056315) (lf 2056315))) (node (node (lf 2214830107) (lf 131952938606636) (lf 2214830107) (lf 2214830107)) (node (lf 3825541145) (lf 8412724198492798189612) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 990869992743075854) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002305) (lf 9445525687243228184608) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 53330676293663) (lf 1008922877850550356) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 1117024661869101120) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 108861047291974) (lf 134706081079461) (lf 134706081079461)) (node (lf 3440941) (lf 8191246178216592326704) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11544002701) (lf 3244397) (lf 11544002701) (lf 11544002701)) (node (lf 11879653541) (lf 9297915703657241051164) (lf 11879653541) (lf 11879653541)) (node (lf 7449747535) (lf 12013633646) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 8191345238716696985614) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 1026927927893983260) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544936) (lf 9298167906335885885470) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711753881) (lf 990890336124108848) (lf 16711753881) (lf 16711753881)) (node (lf 8658067549) (lf 738675005847797786) (lf 8658067549) (lf 8658067549))) (node (node (lf 121506840682645) (lf 131954482987054) (lf 121506840682645) (lf 121506840682645)) (node (lf 11585104751532957909018) (lf 1080987067548958766) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194654) (lf 720660612170121242) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9482770506747171700960) (lf 1153009474127659040) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 123705863938201) (lf 131956428505099) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231119008) (lf 9371981927318366765128) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6913040457) (lf 5682263785514463297550) (lf 6913040457) (lf 6913040457)) (node (lf 3440955) (lf 1062946276465541168) (lf 3440955) (lf 3440955)))) (node (node (node (lf 3288604687) (lf 3252619) (lf 3288604687) (lf 3288604687)) (node (lf 59926672416805) (lf 9297996768450533867548) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 990869989521514510) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 720657309608706068) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 1035935127282958366) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 9298113868637915480104) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 135802974240838) (lf 16846151899) (lf 16846151899)) (node (lf 1153060609204256988) (lf 84667764604954) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 52228882915343) (lf 1144021519816441908) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389140533) (lf 8412616116499787612212) (lf 8389140533) (lf 8389140533)) (node (lf 12987084341976450596896) (lf 999887087602483232) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260687) (lf 792723701753053220) (lf 3260687) (lf 3260687))) (node (node (lf 1859747) (lf 136355549569144) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 1135039062526099552) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255283307) (lf 7305604285601620901902) (lf 8255283307) (lf 8255283307)) (node (lf 3260741) (lf 1062971565098647620) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 990900775847329862) (lf 155653)) (node (lf 55528894308389) (lf 1135043458626453624) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 1135039062794535012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941739) (lf 9445426598155821203470) (lf 1941739) (lf 1941739))) (node (node (lf 149538950479904) (lf 3506553) (lf 149538950479904) (lf 149538950479904)) (node (lf 11879686285) (lf 9298023790048298139676) (lf 11879686285) (lf 11879686285)) (node (lf 46734814781461) (lf 98415821045774) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 6493992585651732906004) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1144021518340046878) (lf 12416393365) (lf 12416393365)) (node (lf 1098977826827436180) (lf 1080990365681238056) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057755) (lf 120958292295760) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138711704186634747998) (lf 1153006175592677402) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 105014166282395) (lf 1008913531397734458) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389042221) (lf 8412679166894570913844) (lf 8389042221) (lf 8389042221)) (node (lf 17248821471) (lf 90169349275684) (lf 17248821471) (lf 17248821471)) (node (lf 3178773) (lf 999889283538518052) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 122053173428304) (lf 2483200005)) (node (lf 125906229502117) (lf 9371846792941266337816) (lf 125906229502117) (lf 125906229502117)) (node (lf 647179) (lf 98416626597914) (lf 647179) (lf 647179)) (node (lf 132507057823917) (lf 8707601871202370748430) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190542357) (lf 878288798956634136) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 1080990364875931676) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 135800424005664) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974935) (lf 891794094777991188) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 878297596391964716) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 8265006130714777223212) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 135805524623468) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023808609) (lf 8117306070738196004896) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191210140627843104918) (lf 1144021520621748288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 9371846811632964010042) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 108861046964292) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 999889284612472868) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11342651527) (lf 3440993) (lf 11342651527) (lf 11342651527)) (node (lf 15503581351) (lf 9371657643955939688476) (lf 15503581351) (lf 15503581351)) (node (lf 6241787981) (lf 9395896371) (lf 6241787981) (lf 6241787981)) (node (lf 17181843692) (lf 891790796914212878) (lf 17181843692) (lf 17181843692))) (node (node (lf 954848893111279762) (lf 878288799225069596) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11215908654132681343016) (lf 8486313008707584557086) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430052505) (lf 90167940087844) (lf 14430052505) (lf 14430052505)) (node (lf 17114833147) (lf 990873289264693268) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830101) (lf 1144008871808360492) (lf 2214830101) (lf 2214830101)) (node (lf 12416622745) (lf 9150611975841031946284) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 693635715870965780) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358772929) (lf 1062937480237973536) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6509830169) (lf 1135023667417153620) (lf 6509830169) (lf 6509830169)) (node (lf 70922862469153) (lf 9371909869724328706120) (lf 70922862469153) (lf 70922862469153)) (node (lf 134156258156708) (lf 9396142160) (lf 134156258156708) (lf 134156258156708)) (node (lf 3309873) (lf 999895880608383024) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (node (lf 12550791341) (lf 9371720694350722990108) (lf 12550791341) (lf 12550791341)) (node (lf 7449862223) (lf 806232303759261710) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1062927584767868942) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 1144021518205829148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 1144046257351671838) (lf 434227) (lf 434227)) (node (lf 1117015867253129368) (lf 135801498091568) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224768221) (lf 8707601877799440515098) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 990879889489084564) (lf 878307492533633076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362559533) (lf 7084387492795500675124) (lf 4362559533) (lf 4362559533)) (node (lf 53332690051153) (lf 84671791235098) (lf 53332690051153) (lf 53332690051153)) (node (lf 9482761497348356702400) (lf 8707863089876363362336) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8265006124671624773784) (lf 1035953271707844708) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 581699) (lf 1080989269122383956) (lf 581699) (lf 581699)) (node (lf 8121000009) (lf 7305577264003856629774) (lf 8121000009) (lf 8121000009)) (node (lf 3326269) (lf 1062958370958917700) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 286727) (lf 3244363) (lf 1153030364848586822) (lf 286727)) (node (lf 88255274378863047984037892) (lf 6641539518842936737816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1135039062928752742) (lf 1646665) (lf 1646665)) (node (lf 68726792478821) (lf 7305631307199385174030) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5570207763) (lf 3391869) (lf 5570207763) (lf 5570207763)) (node (lf 15906218125) (lf 9150485866255372320796) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262509879316) (lf 135799618797588) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114389) (lf 8191093040436098662420) (lf 16712114389) (lf 16712114389))) (node (node (lf 1319065) (lf 878304193193394216) (lf 1319065) (lf 1319065)) (node (lf 93696104730989123072213014) (lf 1135039058768003112) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555767837) (lf 135804584968272) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358985951) (lf 990876586591518746) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 105014166282383) (lf 1116999922454822970) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126495391772) (lf 9298167918430513791028) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 15101304993) (lf 999889286625738788) (lf 15101304993) (lf 15101304993)) (node (lf 3293461) (lf 8117459195324550135844) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764852231) (lf 3178845) (lf 140746079191120) (lf 4764852231)) (node (lf 1026919682631049378) (lf 9298167903037351002136) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679555) (lf 98417297686564) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167084) (lf 8117360104038119899150) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 83418980732527781374738436) (lf 878304192119652376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015240155279) (lf 1144046257217454108) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134423) (lf 135800424103968) (lf 14430134423) (lf 14430134423)) (node (lf 2023639) (lf 1062930883168206868) (lf 2023639) (lf 2023639))) (node (node (lf 837756402579759250) (lf 878307491996762156) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 9298023798844391161900) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 693632417336082446) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889590849) (lf 792721499911225376) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1318945) (lf 1026930679290298440) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 8486403099391829803072) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 129751768203332) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 990888681219326000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11275534470) (lf 3178857) (lf 11275534470) (lf 11275534470)) (node (lf 3288670247) (lf 7379454319987958022172) (lf 3288670247) (lf 3288670247)) (node (lf 7315628109) (lf 120958292688988) (lf 7315628109) (lf 7315628109)) (node (lf 140753663525040) (lf 891790798927478798) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1237015) (lf 878300893853155356) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 9298023791147809767454) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239449) (lf 98418102403120) (lf 15101239449) (lf 15101239449)) (node (lf 17114816699) (lf 6493974574551758274586) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521223397525) (lf 878307492130979886) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 1144046258291195948) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 81373256253460) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224686305) (lf 8117459193125526880288) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88521357631641) (lf 1035945575126450262) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744801) (lf 8486529204579442917448) (lf 141300197744801) (lf 141300197744801)) (node (lf 6912794663) (lf 120955675197532) (lf 6912794663) (lf 6912794663)) (node (lf 3522869) (lf 8191345257408394657840) (lf 3522869) (lf 3522869)))) (node (node (node (lf 96217938911367) (lf 3309935) (lf 96217938911367) (lf 96217938911367)) (node (lf 102266259734690) (lf 7084360458003596869660) (lf 102266259734690) (lf 102266259734690)) (node (lf 13893165199) (lf 98415820701710) (lf 13893165199) (lf 13893165199)) (node (lf 1859763) (lf 6493947549655459119124) (lf 1859763) (lf 1859763))) (node (node (lf 1261025489527685140) (lf 878300893987373086) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1466531) (lf 8486313014205142695976) (lf 1466531) (lf 1466531)) (node (lf 8255168603) (lf 16576544836) (lf 8255168603) (lf 8255168603)) (node (lf 141304224653533) (lf 792718202181648410) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 1008913530995081268) (lf 1302559) (lf 1302559)) (node (lf 3959857181) (lf 9371783757939645825076) (lf 3959857181) (lf 3959857181)) (node (lf 53332689952801) (lf 84671791480858) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 1153009474127904800) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1117018065000661092) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 1080990368768245846) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361843396968520) (lf 8707529813608332689422) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3440961) (lf 129749620490308) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 8707863110767084290118) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 7084360455804573614104) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436416069) (lf 1144052859924365436) (lf 5436416069) (lf 5436416069)) (node (lf 13429788191944845590604) (lf 8707583856803861233678) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 806241100657721370) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 792714902841458708) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673615379) (lf 963877533915988008) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515671) (lf 7084360466799689891884) (lf 1515671) (lf 1515671)) (node (lf 105181121517887267174711324) (lf 16576790608) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1153061709118619838) (lf 1153006175592775706) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 122606218076311) (lf 954870336271843392) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592315) (lf 9371972909123995729972) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 96766419042352) (lf 6913040483) (lf 6913040483)) (node (lf 3424537) (lf 999889283538616356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1237127) (lf 3342685) (lf 1062971565232980062) (lf 1237127)) (node (lf 6912548903) (lf 1144046256949018648) (lf 6912548903) (lf 6912548903)) (node (lf 1794255) (lf 9395798067) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 9445525677347623534606) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 86321931657363) (lf 963877532842246168) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 8412490003615593103390) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 1112518861070893088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 8117459186528457113620) (lf 16712114361) (lf 16712114361))) (node (node (lf 981886983952621714) (lf 1008913530458210348) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543145) (lf 1080973873275011116) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 78074721370126) (lf 1826911) (lf 1826911)) (node (lf 141304359002361) (lf 8191147090228696973344) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 53328528793625) (lf 1135017070347386952) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 9298167925027583557696) (lf 12819226783) (lf 12819226783)) (node (lf 59930162274341) (lf 990900779068653638) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309861) (lf 1153018270220582960) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13423149208) (lf 3342697) (lf 13423149208) (lf 13423149208)) (node (lf 11342766245) (lf 8486258964412544385052) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 129754385711212) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 1062927584633421838) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 954870333855924252) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 9298113863140357341214) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950537) (lf 98418102501424) (lf 16711950537) (lf 16711950537)) (node (lf 8389615725) (lf 8707583863400931000346) (lf 8389615725) (lf 8389615725))) (node (node (lf 121506572230805) (lf 1008913530592428078) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 1080966176827719726) (lf 1531963) (lf 1531963)) (node (lf 140202699514015) (lf 999880490532716564) (lf 140202699514015) (lf 140202699514015)) (node (lf 141303956250817) (lf 999887084515360800) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 123705863954585) (lf 1144031966183538774) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197630113) (lf 1080990367828721736) (lf 141300197630113) (lf 141300197630113)) (node (lf 135255433986214) (lf 129751768219756) (lf 135255433986214) (lf 135255433986214)) (node (lf 3506487) (lf 8707863098672456384560) (lf 3506487) (lf 3506487)))) (node (node (node (lf 113261375774854) (lf 3424627) (lf 113261375774854) (lf 113261375774854)) (node (lf 128655344124066) (lf 9297969746852769595420) (lf 128655344124066) (lf 128655344124066)) (node (lf 6510223433) (lf 98415820800014) (lf 6510223433) (lf 6510223433)) (node (lf 8389599349) (lf 6493974571253223391252) (lf 8389599349) (lf 8389599349))) (node (node (lf 1261038684137005076) (lf 954870333990141982) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 31339638464533) (lf 1080973873006575656) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846135515) (lf 12013387844) (lf 16846135515) (lf 16846135515)) (node (lf 1153060609606975708) (lf 792718204194914330) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52231030448159) (lf 1116999922052169780) (lf 52231030448159) (lf 52231030448159)) (node (lf 8389091357) (lf 1080969475765305396) (lf 8389091357) (lf 8389091357)) (node (lf 70925010313249) (lf 891800696545394720) (lf 70925010313249) (lf 70925010313249)) (node (lf 3162383) (lf 8117360116132747804708) (lf 3162383) (lf 3162383))) (node (node (lf 1351843) (lf 1117019164512288870) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 1080990369439334496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 6051225688587089690638) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 1062970465587003460) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335443) (lf 3293521) (lf 1062970465587003472) (lf 1335443)) (node (lf 125906229436579) (lf 8412580072309605793816) (lf 125906229436579) (lf 125906229436579)) (node (lf 876621) (lf 135799216635918) (lf 876621) (lf 876621)) (node (lf 110016824868412175078228012) (lf 7305649321597894688782) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7748434236364146507923) (lf 3211649) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 9150593952646429409308) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 1112479278651703328) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 8191147083631627206676) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85232590957989897477251082) (lf 131954482937896) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 9297969755648862617644) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 120958292443228) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 6493992592248802672672) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 1035935129564659776) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 1144046258828066868) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 999895883695505456) (lf 15369789603) (lf 15369789603)) (node (lf 3195163) (lf 8707854084876131860516) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 108861046964275) (lf 1925339) (lf 1925339)) (node (lf 13503516619794991923246) (lf 999877188910612494) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525703317) (lf 131954482806808) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477615) (lf 1080959578684112926) (lf 4362477615) (lf 4362477615)) (node (lf 15101255881) (lf 1112485875990003748) (lf 15101255881) (lf 15101255881)) (node (lf 8523849851) (lf 1062930883168305172) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521691) (lf 131954482970668) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 1080987067414741036) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 999877191997833230) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358969585) (lf 891800691847757856) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 2214830105) (lf 1026937276360065108) (lf 2214830105) (lf 2214830105)) (node (lf 8657575993) (lf 1135039060378615872) (lf 8657575993) (lf 8657575993)) (node (lf 134156258156770) (lf 1153030365654286406) (lf 134156258156770) (lf 134156258156770)) (node (lf 3440943) (lf 8707755012281399296048) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13691486349) (lf 3260781) (lf 13691486349) (lf 13691486349)) (node (lf 12416524453) (lf 6641602571436743295004) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 9396215918) (lf 5436465167) (lf 5436465167)) (node (lf 2007219) (lf 8707854072781503954958) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1035935127148740636) (lf 14429642899) (lf 14429642899)) (node (lf 1080961229026328744) (lf 1080989265498505246) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117015867253227720) (lf 990888683031461936) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389566573) (lf 7305649328194964455450) (lf 8389566573) (lf 8389566573))) (node (node (lf 121506840682637) (lf 1116999921649516590) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325083) (lf 1080989266572247086) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161129118) (lf 738675010679635994) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9482770506747171700928) (lf 8191345248612301635616) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 123708011454621) (lf 131956429316192) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231053472) (lf 1117024662405972040) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6913040425) (lf 5903624714399380570126) (lf 6913040425) (lf 6913040425)) (node (lf 3522875) (lf 9445795912016963928112) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5436088335) (lf 3375481) (lf 5436088335) (lf 5436088335)) (node (lf 7315267629) (lf 7822284264148849655836) (lf 7315267629) (lf 7315267629)) (node (lf 14430134419) (lf 990869991333789710) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 8117288049742616723476) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253527) (lf 131954482855966) (lf 1253527) (lf 1253527)) (node (lf 828761849185206420) (lf 1080987067146305576) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967070875) (lf 1112511167039520838) (lf 14967070875) (lf 14967070875)) (node (lf 2089087) (lf 990876586591420442) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798350) (lf 878307492936286266) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362444829) (lf 8486403092794760036404) (lf 4362444829) (lf 4362444829)) (node (lf 12987084341976316379168) (lf 1062937482385784864) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3293455) (lf 9445525689442251440164) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 138554572242955) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 1144046261780856928) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960547) (lf 693632413309550606) (lf 7449960547) (lf 7449960547)) (node (lf 3293509) (lf 122053173428292) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 999907975236288582) (lf 286725)) (node (lf 55528894341157) (lf 1144050657881211000) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1144046262049292388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925347) (lf 6051252710184853962766) (lf 1925347) (lf 1925347))) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 8412616103305648078876) (lf 15906250925) (lf 15906250925)) (node (lf 64327672045637) (lf 806241100255068180) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 738671707312914452) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253525) (lf 878296496611885096) (lf 1253525) (lf 1253525)) (node (lf 516153) (lf 9150620980841263448104) (lf 516153) (lf 516153)) (node (lf 68725718605909) (lf 120954265763920) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138711704186634747966) (lf 891797393983979546) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606352326811) (lf 1026927929907249210) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389042205) (lf 8412724202890844700724) (lf 8389042205) (lf 8389042205)) (node (lf 15101321377) (lf 891802895568650276) (lf 15101321377) (lf 15101321377)) (node (lf 3195157) (lf 1062939679261229092) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 1153043558988234832) (lf 4630683653)) (node (lf 810742502202319010) (lf 1080981568514342936) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 876635) (lf 135800021942298) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 792711604306575374) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 878296495538143256) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 9150620974244193681436) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248573974) (lf 891811143248035872) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2040055) (lf 81369229721620) (lf 2040055) (lf 2040055))) (node (node (lf 102814874558611) (lf 810742495423397932) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023591) (lf 8486367059599694495788) (lf 2023591) (lf 2023591)) (node (lf 139103053652125) (lf 1153051258992459884) (lf 139103053652125) (lf 139103053652125)) (node (lf 70927023808577) (lf 8191093047033168429088) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140627843104910) (lf 954873085252239432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 1080987068354265146) (lf 12953575611) (lf 12953575611)) (node (lf 6778806341) (lf 9395896388) (lf 6778806341) (lf 6778806341)) (node (lf 3440927) (lf 1062939679395774500) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490135175) (lf 3490145) (lf 13490135175) (lf 13490135175)) (node (lf 15503515783) (lf 6420223628153316507676) (lf 15503515783) (lf 15503515783)) (node (lf 7315529805) (lf 12013633616) (lf 7315529805) (lf 7315529805)) (node (lf 16175169712) (lf 8117459183229922230286) (lf 16175169712) (lf 16175169712))) (node (node (lf 954862087250813074) (lf 878294296783290396) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 97318524526761) (lf 1080962877219045406) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868569) (lf 135800692539428) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 999880488519450644) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521685) (lf 1144021519279570988) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 1080990365949673516) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 720657313635237908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224751857) (lf 87968312754208) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 53330676293657) (lf 1144030866671910996) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268019740704) (lf 8486511190180933402696) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 140746884644944) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 1062946276331094064) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2080497671) (lf 3244399) (lf 2080497671) (lf 2080497671)) (node (lf 15772016813) (lf 8412499009715336232988) (lf 15772016813) (lf 15772016813)) (node (lf 6375989263) (lf 1112477078420455438) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 9445795893325266255886) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 878294296917508126) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 9372080983420424912926) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 108863664209988) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180253) (lf 9445471640749164757018) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084556) (lf 900827139937992756) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362559517) (lf 7822257255745224917044) (lf 4362559517) (lf 4362559517)) (node (lf 70925010329693) (lf 990876589812842522) (lf 70925010329693) (lf 70925010329693)) (node (lf 3162371) (lf 999887085589217312) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453079196) (lf 131956696973323) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630403) (lf 9298185950421209350228) (lf 1630403) (lf 1630403)) (node (lf 8120999977) (lf 666610815545278478) (lf 8120999977) (lf 8120999977)) (node (lf 3350935) (lf 1153030364848504900) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3260747) (lf 8191345269503022563398) (lf 548871)) (node (lf 88255274414891845003001860) (lf 9297870665461944008728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 1144046262183510118) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930565189677) (lf 720654011073822734) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 9371846795140289593372) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308434414017740820) (lf 1062947928283119636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114357) (lf 8707601874500905631764) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416458905) (lf 878307491728326696) (lf 12416458905) (lf 12416458905)) (node (lf 1515699) (lf 1144046258022760488) (lf 1515699) (lf 1515699)) (node (lf 105181121531399715726983244) (lf 129754385449040) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304358985919) (lf 999883785980477466) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 122606352326799) (lf 1135014320964337722) (lf 122606352326799) (lf 122606352326799)) (node (lf 11658900736126495326236) (lf 8486529193584326639668) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 141302345474209) (lf 1062939681409040420) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326229) (lf 8707755005684329529380) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764917767) (lf 3195229) (lf 999920070938050652) (lf 4764917767)) (node (lf 1026919682631073957) (lf 1080989265095852056) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1794253) (lf 135800693030948) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 8191147080333092323342) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83418980840616371656237074) (lf 878307490654584856) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11745419407) (lf 9298275991627431346204) (lf 11745419407) (lf 11745419407)) (node (lf 14967038151) (lf 990879885126164512) (lf 14967038151) (lf 14967038151)) (node (lf 2039929) (lf 81371242987540) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615122) (lf 900827139401121836) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543157) (lf 9371810775139363586092) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 720654015100354574) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889394241) (lf 7305703374689027883040) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 2214846493) (lf 1035937878545055816) (lf 2214846493) (lf 2214846493)) (node (lf 12819325103) (lf 9371846814931498893376) (lf 12819325103) (lf 12819325103)) (node (lf 7852564549) (lf 9396142148) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 999895880608284720) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13423018118) (lf 3211625) (lf 13423018118) (lf 13423018118)) (node (lf 3288670245) (lf 7822176177757792567324) (lf 3288670245) (lf 3288670245)) (node (lf 15906611405) (lf 135804451127388) (lf 15906611405) (lf 15906611405)) (node (lf 958547) (lf 9445624756539425865742) (lf 958547) (lf 958547))) (node (node (lf 2080579607) (lf 878304192388087836) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849705) (lf 9371810767442782191646) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711852233) (lf 135801497747504) (lf 16711852233) (lf 16711852233)) (node (lf 16846119099) (lf 720660607338283034) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223397517) (lf 900827139535339566) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 9298276000423524368428) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 891794099475628052) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224686273) (lf 8707755003485306273824) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 106113677910173) (lf 131955758227542) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 1080989268317077576) (lf 106115288670369) (lf 106115288670369)) (node (lf 135255434215622) (lf 1062971567246245982) (lf 135255434215622) (lf 135255434215622)) (node (lf 3359031) (lf 8707854091473201627184) (lf 3359031) (lf 3359031)))) (node (node (node (lf 113811198828687) (lf 3342703) (lf 113811198828687) (lf 113811198828687)) (node (lf 128654538801314) (lf 7822230220953321111580) (lf 128654538801314) (lf 128654538801314)) (node (lf 14966972559) (lf 891811142040076302) (lf 14966972559) (lf 14966972559)) (node (lf 1728691) (lf 693635711039127572) (lf 1728691) (lf 1728691))) (node (node (lf 10330428900450345598996) (lf 878304192522305566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466515) (lf 9297969753449839362088) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 135804450734148) (lf 6376087579) (lf 6376087579)) (node (lf 139104664527069) (lf 8117360110635189665818) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022454287) (lf 1026927929504596020) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389091381) (lf 7822284277342989189172) (lf 8389091381) (lf 8389091381)) (node (lf 70925010329633) (lf 738678309214519328) (lf 70925010329633) (lf 70925010329633)) (node (lf 3514795) (lf 792723698934480932) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 1135032463510175844) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904130) (lf 1144046261109768278) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1621351947657871400) (lf 666610817558544398) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3506497) (lf 7382630468) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 999907976310145094) (lf 1204359)) (node (lf 99517145063587) (lf 8486313005409049673752) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646791) (lf 78074721230862) (lf 1646791) (lf 1646791)) (node (lf 13429788191944845590572) (lf 720654013087088654) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693858444) (lf 9298113862040845713436) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443482325) (lf 135800021450778) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 7305703368091958116372) (lf 16443547861) (lf 16443547861))) (node (node (lf 50031738740763) (lf 1008913530189774888) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023609) (lf 8264952087519248678956) (lf 2023609) (lf 2023609)) (node (lf 105181121531399715324264476) (lf 1112511168515915868) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 9445881521099733975230) (lf 8707854079378573721626) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014032031887) (lf 963877535526600768) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 9150620987438333214772) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 891809492638416944) (lf 7181492323) (lf 7181492323)) (node (lf 3490073) (lf 1062939679261327396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1368199) (lf 3162463) (lf 9445795937305731367006) (lf 1368199)) (node (lf 6912598055) (lf 6198817663272125448220) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 12013633604) (lf 1925327) (lf 1925327)) (node (lf 69826438324327) (lf 891790796243107854) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516071190675) (lf 1008913529116033048) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189365801) (lf 9297933719155262193694) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150857) (lf 98417029005344) (lf 14430150857) (lf 14430150857)) (node (lf 17249018041) (lf 8707754996888236507156) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 1026927928967725100) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 9150485875051465343020) (lf 4362543129) (lf 4362543129)) (node (lf 53332690034775) (lf 891790800940744718) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304359002353) (lf 8707655924293503942688) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 4362346527) (lf 1144024269602144328) (lf 4362346527) (lf 4362346527)) (node (lf 17114325167) (lf 1080989267780206656) (lf 17114325167) (lf 17114325167)) (node (lf 64328208785445) (lf 999907978323411014) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326245) (lf 891809488611885104) (lf 3326245) (lf 3326245)))) (node (node (node (lf 122891) (lf 3178861) (lf 122891) (lf 122891)) (node (lf 11879653543) (lf 1080956280014962716) (lf 11879653543) (lf 11879653543)) (node (lf 5436465223) (lf 135805524869228) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 78072708202510) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 963877533110681628) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607917) (lf 8486511167091189219358) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101141145) (lf 135801497845808) (lf 15101141145) (lf 15101141145)) (node (lf 70926889492573) (lf 720660610156855322) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230797) (lf 1026927929101942830) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341787) (lf 1080969475362652206) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161194702) (lf 1062930885316018196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141303956119745) (lf 1062937480238071840) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 123708011454623) (lf 1026943873429831776) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194036617376) (lf 9150620998433449492552) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108012517094375590) (lf 1153051256375214188) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3522871) (lf 999895881682239536) (lf 3522871) (lf 3522871)))) (node (node (node (lf 113261375897743) (lf 3506547) (lf 113261375897743) (lf 113261375897743)) (node (lf 1417261) (lf 9371756723147742019612) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292552) (lf 78073312182286) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121131109) (lf 720657308803399700) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 1008913529518686238) (lf 10268893333) (lf 10268893333)) (node (lf 3557072917) (lf 9150485872852442087464) (lf 3557072917) (lf 3557072917)) (node (lf 14832853147) (lf 16576790596) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609606910172) (lf 9445525683944693301274) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 17044242358287) (lf 1135014320561684532) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362510381) (lf 9298023803242437673012) (lf 4362510381) (lf 4362510381)) (node (lf 70925010214945) (lf 87970326118432) (lf 70925010214945) (lf 70925010214945)) (node (lf 3211535) (lf 8191147092427720228900) (lf 3211535) (lf 3211535))) (node (node (lf 15235063971) (lf 1135033563021803622) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943859833552900) (lf 9298194964217533874272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 6493947546356924235790) (lf 7449976939) (lf 7449976939)) (node (lf 3195205) (lf 120953661784132) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 120953661784144) (lf 1597587)) (node (lf 99517413531813) (lf 1080969473886257176) (lf 99517413531813) (lf 99517413531813)) (node (lf 647235) (lf 81373256114196) (lf 647235) (lf 647235)) (node (lf 13429788191944442740780) (lf 738668409583337486) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1220629) (lf 3277185) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 1080989265364287516) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641470535) (lf 806241101060374560) (lf 52232641470535) (lf 52232641470535)) (node (lf 991351) (lf 8707655917696434176020) (lf 991351) (lf 991351))) (node (node (lf 85232590957988797898440714) (lf 1116999921246863400) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 9371756731943835041836) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 1112518865231642718) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841401) (lf 738678304382681120) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122608365592719) (lf 131954483134528) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 8265006138411358617658) (lf 8523341883) (lf 8523341883)) (node (lf 15772475619) (lf 1062946278478807088) (lf 15772475619) (lf 15772475619)) (node (lf 3244315) (lf 990882085357715492) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355835527) (lf 3342687) (lf 13355835527) (lf 13355835527)) (node (lf 11745419427) (lf 8412426952121298173980) (lf 11745419427) (lf 11745419427)) (node (lf 1053962173398220994) (lf 108863664783430) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503584176538449985582) (lf 1062927584633323534) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117110136316053) (lf 1116999920173121560) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703017) (lf 7896017198347805163550) (lf 3288703017) (lf 3288703017)) (node (lf 16711950551) (lf 98417297096740) (lf 16711950551) (lf 16711950551)) (node (lf 8389615723) (lf 81371243085844) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378261) (lf 1116999921515298860) (lf 1946378261) (lf 1946378261)) (node (lf 8120639513) (lf 9298167914032467279916) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 1062927586781134862) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358969537) (lf 87966299488288) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 4362346525) (lf 1035944475614822484) (lf 4362346525) (lf 4362346525)) (node (lf 4362477601) (lf 1144046259633373248) (lf 4362477601) (lf 4362477601)) (node (lf 129757741858980) (lf 120955675050064) (lf 129757741858980) (lf 129757741858980)) (node (lf 3178801) (lf 891809490625151024) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13691617421) (lf 3309933) (lf 13691617421) (lf 13691617421)) (node (lf 12416589993) (lf 6862963500321660567580) (lf 12416589993) (lf 12416589993)) (node (lf 6375989319) (lf 16577036398) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 990869990729809934) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 131954482839580) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564880044) (lf 1080990365010149406) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1008923978503880856) (lf 1112511165563125808) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389501021) (lf 738675006653104154) (lf 8389501021) (lf 8389501021))) (node (node (lf 121506572181645) (lf 1135014320159031342) (lf 121506572181645) (lf 121506572181645)) (node (lf 16845856923) (lf 1080990366083891246) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918370892693662) (lf 792718206208180250) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9482770506747171569856) (lf 8707854082677108604960) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 123708011454617) (lf 1117015865977405536) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 1135039060915486792) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121016393) (lf 6051198666989325418510) (lf 8121016393) (lf 8121016393)) (node (lf 3178813) (lf 108857020432452) (lf 3178813) (lf 3178813)))) (node (node (node (lf 5436219407) (lf 3408249) (lf 5436219407) (lf 5436219407)) (node (lf 7315234853) (lf 8265006121918684200988) (lf 7315234853) (lf 7315234853)) (node (lf 8043744303020015894674) (lf 1112510063769780238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 8191075026037589147668) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780629) (lf 1116999920575774750) (lf 10805780629) (lf 10805780629)) (node (lf 1098979476296319140) (lf 8486529186987256873000) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569883) (lf 1112518863621029958) (lf 14698569883) (lf 14698569883)) (node (lf 70927023726687) (lf 999883785980379162) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 86441664369572614550765582) (lf 900827140340645946) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8389140525) (lf 9371846808334429126708) (lf 8389140525) (lf 8389140525)) (node (lf 15101321437) (lf 87970326364192) (lf 15101321437) (lf 15101321437)) (node (lf 3326223) (lf 891802890871013412) (lf 3326223) (lf 3326223))) (node (node (lf 24741763391523) (lf 138554572824700) (lf 24741763391523) (lf 24741763391523)) (node (lf 98530627489893313900199942) (lf 1080990369707769956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255299691) (lf 8117261024846317568014) (lf 8255299691) (lf 8255299691)) (node (lf 3162439) (lf 1153043558988234820) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p37113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457413e86d91bf64034228845509e21604294852f090204dc0ae815f02ae3d2c7598f07077e022c8ad8033224a45240b6805f053243ac3cd88890f7e1e14162824b009a0a240738f8b05ee02ba80cc47308b644fc80986df203144fe80b9087227d457e01980508f571f9c3d5515da0121b7c8025017a02e36ca8a0c18f2249405e22d8dba9bf74504438c45b08b2405a40fc871103d11ce2398dfb22b73914234900aa2b313f4098515783f609d28aac6590cca1be28a8c6890df145361448062a28f0fac33851458512423a898c1f5044d37ee6fd847308aa44c48a28f4b028a05248a35143829e450c02e5131a29a44c28a4c03300e944c6896913108e63c1c0cc9140a26344b4239913122a20efc8a4515386960f5a8a4c455006601d41da829902da108c20c8cfb201233e48a0861b033a215c42c888911161e6c3e090eb058a3acc12582af229145462398f4aa29f159c2894dfb9bf64536239912d031e45028a5c2fb018d44be88781e89bf737ec8979150a293452c0264dfb88aa00cc0398dfb2292216444587c110ae22243cd914d229e45466db84651b75453e0cc8d62a29b1154019807300ea0ed414c816d21d635d461f8c431a9e0efc6dd82af058a11941258db7009a06748a5c1050655452621184190c3636e28a2d14503063c1c0a1813f228f401483a8eb2a28b04dc8438073200a005c0a1805d1e0e450e217812ea1d7109421090eaa283401c232900aa27703fc027513583ea44d2898c27d201144be8978199227635d2897c1371aea44ec0a284fd2112353a6fdc27d1b7111ce211841908ba116c22c9131225e05b48a08e4b1c92186c42b885d111221ac3cd883108e6020469b8e0d030e37ec8a18137028601742288e46a287109421084190236144c0458e4720ea37928a0d12f08b2116c89f818f202d44fe22d80811ea144f624c852aa27704ec6b1482f911620ba89cc85d226f419428951358512089a899c4f10ab944c613e9018a25f116c22e8e4d225b1154892512b8292144a894c0930df5449e24c80c4a24b00cc039508788a2421a891c6ad0d521582890c42f0856447e35686a90aad447621882af03f209ba88dc42d0856105c83f51198b5616cc7d3485390a60fca3d0c86b0f41445e0fa8274a22b07d411451138c3644462af8832a21f0f341e9832aa21b10b4885c2ef05da008a884c24b00a51f1641e87c4a20f113c302843e90bf06240c6832a8abf20f442f455b8abe10d42ad50a78d520ecc85347178d521c5a882c6c90de5440e17480bb068a0c02880c315062206aa409c813085143fe3fb8816a1fb0eb41ec50fb89b2013a87cc34b21ef0d2402650f591162162879c49902c143c61d6874307bd224e18a83110341224644988908d731a9c1a886b8a1df13bc0bd811aa1db07741ee50eb8116046a3fbc88b0fed43a63ff8856a1cf20dc44488148f93041c02745d391061f2211ec23d0ba5153e354854f0e2e0c8425a50e58d4e1ae2851c6a72145438e08681e4a1c3124433850df87560f7a86ec10d009d436e3538351214542ee34890baa1b30d241d682d907b1433605f852a9047433441147cd8296359a3b8c7710f99435e35486c50e254356447881ea1a735d46b9840f1aed434686080f0a19f0ba41a0869506014336449887ca1970d041ec50c98c4e1bda863c7ed1103220c44050c58d221bd2861c0f321831dbc442430585d20c1285fc6c50de542f61748341060142ee31086f2a1731f1c43f41a7893203220d1c1a30642069a85bc6950de942d636286f48fe31dc43f850b3821a01323cac8830f2942c604f80eea1531a9c34590a906261ae2857c6a70d1e0d1c35c4871911e1e4a3b9c77310e2194a856d0990f2142ae3e38792a15316642e947c7911e1f1a853c6cd0e2d1f3e3b987cf0619414e18690530f2142963ca88830fd9428e34486b8a14319a41954797821a014a3b7c76f0f2d427e17586a90d9a19c217fc2e905fd0c0e1748302a13b3ec436b8faca137041c02950999126208a84bc6c50e294256302908ea1271634848c10302b607aa847c1f504dd42363fd878b90d61e2a37dc4f7025d0bf617482fc8def1bec32b86f68fd31a4c37c45c5872e0f1c18690530fd116fe35582410b4217421f0c5bf0cb217121eec3e106220f72845cbbb18221c8c6095089812604ba843c15d00b9421634b85bca107056402e5081817a01721e8c3d107960caa83fc4af0809214e3fe85ef0edb1db4429507d852a41ee229805ea0f3216c3fcc87b0ff141de18f83d8894f1a94253507588a2057c02e5073861a1ef444187d2880f0f9c203507186920d3c0f4506f851e017a836c23d0ba941ae12285990ba14116039807500a2013c07083b5069e4112834c44b0b561862833c34107b541964358830a0c70f8c22585b500520fca830c0ff0185417e3fe87b5907a1ed282ec029049e16cc106505b869e098282cc34b07bd415e44788728fff22243ff505580320142829c8930f9d414612d8050a08f0ee436290468eeb22243ba504f81f60caa826c8890f35412e3ce888b0eed1ec643d87b0908f2124423504988f2128a823c6a90aa21ce438b50458d5608f4195504387661b341b042198432008a820c39903760f1a81fc6a9207b09142eb503b9816177458550398bb62f7210ac2150045286619783371431) (ReplayFast.packedGroup 6 0xfc21fac3e307e90fde1f183f687df0f8c1f743f387c60fca1adc2e706b5128e35284a290e31a9482446b18d3e1ac2252c6a509491c2635087088e171a8438547058d421c12383c6a10e0d048602c81208233016408c411f80b2047a08ec05902390ff61f283fc88030f9420048498bb240e208dc05902350be617282f880d7015c03543ff87ca0ffa3f9c14d225110963f98424901b00e488d47f388ae21c23eec7f30fb91ea63f987a88f331fcc3cc47e7910620323e8c8830fa11f963f387e48f6f1f9c3db47a58fce1e923c7c7e70f1d1dfe3f3877e9013222c4044015911600523d7c88b0f5d20a64248828904321244104873911e21ca435c88f11191f6644787d88f73223c3dc483d907a22823f1c83d0fc5218e435889e8ed721ec3b5485190f62142401c87b10051f4e44487d28ecf22243b348379112218a408c889106d194e43c8652901f21dc329480d90ea194a214c80f0851202e40684289013202c21447d5902210a23e9c80908510c363ea830c8fa31f4c18647698fa20c3200ac76900291dae3b580148ecf1d9c00a51958896465211ec6ab0479425e3549096a1b31d0c86c506b8d5641aa836c6ab20d9102e1f3840a8e271aa43894a198672286238dc6a90e351c56354871488ff0fa423f47198d521c6204ec2ef01390c061748300a07b1aac81e45d78d56175a2e7c6ab0b9d174635585d08bab1aac2ea440987ce1022202c3e70809168e1f585a2896b1ab425a51cb8e8e436a84ac28b2129472601f846d238f0aa403a51c58a9221a441dc86b107509a600e82690265470e141908ea38300e407f91bf882e013a8dec2fb018546ee1138699217937ee27a8dfaa37307d401151b784be095c0c291b583020caa8d9c039082e43728d8c10b04be01328d2c0ff22ea097c12b885f234a07828d7c16d00e146b621584350a5546ae0c186fb03ce005c04b83c9079e01c48d4c2ab065521b641e886ca34f1bfc31f51a590be0f24166832b007601c28d1c10d03d546862289190a32f03fc8cb519f879e466e01a919aa33b078c0f5804d0322062c1e7919b806e0caa8cbd1970189449e0ad9126a33317dc31f45ed8b9617b28cbc017009946561f99193a0f218628c8c28500c1463e36f8512a0af0c3432990570fa1463634886f8a3170d041a580c2a3130d0c061518783260caa6fdc4f30ce110966fd845f0849405e80b8d768faf0c343f987d6a2a31d848a887628f3b222c3ce5185a30a050c0a48ed0a30b3d4c09d8f0ca3070d241eb51578c0e455a8c0c3e9087d37fe6ff81430296376a6ffcde9027e37fa821c2eb2085107e4cc89a50e4a268220cc0270842107c20c84890a2a0fc4418c83110d61fea8bfc34903d545f66e481431ad144a60c19128a2f71b7c30d517985620caa8bbc0c702d145d6019804c86c30bac1d88360a2e745cc09d81491acd45ce6bc81431ab545c627d84c30aad40b6211842108321b7c816447385d60d82057c47308c2118c22b80af1cad45be08681e8a2cf056408181e2a2830a24896c1f504e502be057912d08e544f60f381e322730d2c1ec512d88c2117c22b845522824092875c57f227940b689c861a959b1adc3af487390e6194a057c473015e459a212c461204902be239845721d602bc239846108c6115c56684251cad1f860a980930191109689684570332109409d81491e191096896819902da10923cdc29904960b12212c3bf04fa118422b84250846108420c901f1e261b7c30d885710ba2224435879b0fc220c4816811b0722145404382f122db12048b5c107018d44b6230846308ae44b472b5165803208a2566d16b08e502be239846308be115c22a842308324594228916d015e409c8118e531eaa1b6413e861b10ae22243cd912502da2b3409b813b028a3c3c75d84f70126126409985310192441634a9104959b114422f845722e102be2bf80ae94432b340d88a20a2db162c057501782763592057c47308c2118c22b80af1cae405c8b3c45f08c2115c8125017a02e459a8b4d04d0fbd459e22b90eb88c240a280bd16508ae1154211841904fa45ac80b861b10ae22243cd912502da0664875907522dd43ae83a902d88c2115c78990eb1d7d405e23084570db240b2057c47308c2115c814847308c2118c22b80af22ce395c2288419084609f430d885711121e6c22f845708aa45b46858d0d1eaa45a437586e522e604dc09d81451e1e3aec27b852b092a405c338517388a211548b95171a0ea45c475d516988ae117c7aa845108aa45a48b9d0751d7644940b6917180ba43ac0ab8f0ea2db1064211827d0c36215c444879b08c2115c8b6916aa2df04ec0a28e70a2db115483a8ebf224a05140b6819921d63c4a8b5c46108ae3d62057c47308c2118c22b8e5722ce1b4c239846108be115c0579024a2d304dc09d852f09ee3c3a057c45104fa118422b845508461064278852f0a523d6409b815f02ae12041df8ebf1e26022c0199125229205b402f829921d61e6c44488570f7e1e1430c82c50496013414480e71f320814057516788e6459623084571b89458e2889161905e205a42cc8591116205a3c3c88b0f0d0c8619083d68f1321ec3c4515d804e36928adc881108944fe3cd88890fe9209e4418826a03307d4115501787d6181c21f45818c12181c338447388e61b4c80b90192012)) (q (ReplayFast.packedGroup 6 0x24491e5359830644929abc44307e14d5600e827284d7005c27b8157087e04cc1358062a6a7013c02880d5111147c68f89148a6a313bc8ff51a387aa16448d152c588a64b129a7c2f9215603c231ad0af044d18b631684310c694d3612285d0a69708ec130534981e615ec9a3c799109506d606781b501e5188e31185bc8e0f0e8c3835345874e11ca9a1c1dd07b5491601f9244a6831af4383533f8e6e4cf61db909697af19e40778bd1a1821ac25e6c6950d9211cc18883af212a0bfa57bc0a701dd2bce092836095e32f3457b8af30bb22bc25e6cbd10bce17845e64bd197ae17745e850e788b211dc87385448e2f1b1438b514f89ce453a99dc7a510a94bb61f292eca673159423b53378d9209ca99ac28f00c54cce1dc871aa66315c423b53138b164c4a282c5050c294c8e0a7932280c3148c03052c98fa6215c30d5089a5924222997c18f03d146ae0a891aaa65b054427b852aa657057c03153298922125c301532782a64222992c2ad0556413a991c18703c54c8625880e4a4cf05340c390888d8f18d431786c724cd4c7e237818f00e54c760c381e6a6370f540f5531987aa0b8a98bc7d310294c563db8860a5db44a42fb92eca6271bb4294531188ee4c3e4018818a61b13a4404521b8116486a8cac3e323294b9e34c92e6a617097412a821501220caa984c6c908e54c1e20687c8a60709ec9815305820e45d2981c5f725f24aea980d05f041902e601180b904594bee14292faa5ff48541f952fda35206760ce8072a5f70aa402f80750862006413752f98abe1f5297bc46f00e54bd601485b507ed4bce00c804ea5e307d493252ef8072105c3e452ed9006202a975c4b308094ba60a9805ca1d713c40af90eaa5cf089417f52e5a24a0ed48a4419f88de067c89252e382ca0172970c41710f14b5e22492d707e121e6236803910f14b7e01c83e7082e21d296ec45125b7055c02e52d98892122491b92d79062485a96ac06b053209c2969c11122f146562d59194a5a3167c20552cf8a5e14ac34986c70ce14b36045929aa5971b341d98714a5930ec40995237804e48da963c46f03324492962c29300bd4b0e8328428a58321b43be52bf850a017a95ec8030f3d4aee2da92b2a56b00cc8d4888925694ae62bf8528a56f0aa40388193032e222419592b5820a45d2959c5f70c314ac601991c6a55f044407e832aa55b190c31852ab81ce013a954c4650fa546a603991a900e91e3e3c78834a54f18141459254a54b044418052a383ea0a2c11452a1806641228bcc2af22f146a61da91a8a53f00cc82852178ad2485a94ec0930265087610e80228fbb1f74329529b82e24a66277811aa297162c29441098212452a894c4612251461e0cb9186a52f11e4251848d21aa2092446c10711194a560aa888c8087010c195529381264a4624c928f820e0312946c4a908fd47460fa91d0a51707ec2d1528984de09cc11d83af05654a1e2b3850ea50b114c14a8062a507114c1468060a5031e243cf527f8692098293ec2a504dd49ee028801924bd49e604980c3042e008a93bc0c30d36031293ac6c906c149ce0c7846f224949c624c80caa4df16340f1526d8b1e14ba935c5cb168d49a623085cb07f9180e30192678c0219c292ac44f24a9499606180c50d360bfa931c699060949860fd85c0a4bf089c11485bb0601497632186ed0c61496e28d8632a4b3179452c52578b4a0fca92ac62f0c661bb4325521388c2484a280c50106be04ca929c4f509ee11ca928c605050e09ba925c44f0b7616e4925524f8dce19c28c0c6ef0dce37ec8c08670a49b060c8f0524b9bf614bc29586e721c149262299247851a017a91bc449246d21e62038879080949162368074a48700e486e5241882248e291fc033039a06340c4923d9112013291dc44f0dda18aa91cc5b307e548de24483f0a46b0d0c180523386861a6c18052318eca1d8c917c6c50e3548b61d986cd0e3548ae4398792a45316642e85227885610dc317522580e600ec19552238f1602c2910c7a10851487e019825b216548761549094a43713bc40987a502354866274811ea42f139c288504f8216413a909c5b30822484a90ac7ff0fe9484e1f985cb0fea1ffc2005211875e11ca907c1fb0ce1483634986f4a4170b34137520989e211ac8835207851e016a902c08b0282046a901c6cf06c1480619580df81b6037c01151ff8116046a8fec15d08a201828fdc6970935184622686d70c3d18362448027089a1e7c82687f9105a475430685148c1f1224013844d0c22183c28a883123a947e600b804ea3ef412c03551f58072008a8f9c26f04e207b41aa876b0f3e047a8f8c42b00b947be0868054a3db466c02651eb8512016a8f4c28500b5479e09b805aa3cb053c02d51e387aa07a28f0c14d2111477e2738812a3bb17d414c91c2a3b70f3c8ecc4c903d5475e0a6888ca3ab12241fb51d381f622228e8c2830451473e436863c80274134274811b00261f4a8e6c4e9233f022c08f51298b96100288dc4010c7a20164368804a1df096c171507f81fe412612d804ca08b0f248cf503981fe0132450c10b03d5227e21b826e911f11b401f8078911b024c062488b8bee0a7431f488984ae097c195488388da00fc039487b80720f9c8dc485387c6214a43cc033208921de02c90ee90eb11ac83f43f187c6) (q (ReplayFast.packedGroup 6 0x14f407a40bf8d3602fc9525457867e4f4aa2ac499060150be1cf942ea8a7220435854518cea1ac2a27c0e10355513626980c2a87719eca1d544b8682512634a82fea88f02ec0b054458e62010e33d8042a887096c1145441876e1c62a1fc723287b1af4384543ba18e010aa1cc76f0369429685280eca6ef4ddc02654378dce5012a1ac58303c950ce3618708a8630d0c34c8223060550be361853f0e1150b61d583daa8570d1c1805429868e1a3c17f54258d36030485e480b8ff2202a87ec34d0e7e43f2a11c183029e450c02e8017085601ca9bfc3b526fd508612282b2a8271c440c8855ca09705ec43b904b2725500e1e086db0e65019e033864680c7055c031408f811e033c08d53df8512017a902c46d007e220c202816d093a151a8d4c34505f920360408f4480cf019c7f6880d08263f92406d20500ce10344068cf119e611b401f84050966015408891a8a65f00fc40e940310da109c31d5325895e4f7a902ce3f00ce10347f6880d00aa04348cec07d1e8909b61ae826c80cf3fb46788cf31b5a5084a128817105e1e74992932f1c7e01f47a290871fea11148f48137029e05647808ead09d2022c902851310ee019c36d8ffb20060a142c2810d23394e1e2229386a64b504c71f8fed101a33c46798033009a4c94a118f44a64b504c9928e3ea827509440a87ff2826105c7f29001284f00b489454259fda36b4a109413265e38fc03e8f45210e3fd4222847723d2158c2b88137029e05648018f011d5a105c08691e3011613a47f2900102da046c01692bd2251508e2b68ffb08de044407e91a8a65f4bec6d653259b5a33c46798563265e4c9401991f1039a01c2a10c45b2001507e2188272a83b4584289541b8876008aa09c80d1fda504c8f78f44a62f4c5c23b52fb850a4beaa09c07d22be38fa997cfed265e3fec2b5941320063fd41ea815d03d54cbe0c7932f08de0b4403b5417803216fc20351fd8072101a2ccc5990b9d20367f68dad19e633c4a0b8f45059e0b548fe94111c7e117412f825b05b2421c02d8ff5026e053c0ac82fd1e023ab4086880d28361034209804f00723f92406d4171e8a0b548438ff500b605640a78f01021a3ab402f8cf319e20b3ca088e3f08ba158c406857128263f948018ffb005a4672a0dc4e908ee205c417879d0a264734369835506e62c8a8fec4451fea47f46d6541981ce158c0f454179fda0b54167807d1c7e36b48a4842b00bd5056274816f0239504e2b28feca82300cc12f825710be01c28cec4e923c605b48ce904b2409503e0c281e0901b15944068ffaa81b002c08d4181812e0604097540b86860bf2a04c25503e6089aa03c09101ee031aa02c5bb0b7219c2a01c46d103a205443688110a9215140b6849d00f2102c14c85c70c8150060e88882a7ff116c22c8ffca7fb0ccc17c53fb88b6110c91b90ff26614fe624e84dea25b0a2c89652fb80be10ac97d53f789d204f408d53f5829215a48c7c4e7089a463a9f9c03322924fc6972937ea7df07d413653ed8b564f929f5c3f11062143a9f4c07303d200ec01e910ea7cf0b4482781e8a7cb1ff42af8614a7c713c4989c44f26252bde278910686130cc457b40f581a621c2076c0f5061203b2382c6bd0e09010e19986b08083010402153e185ee2dd29efc4f108d6155a9ebc01d018d406680c8296942b0f0c50a448d88f2123250dc3ad27b528561e08f3694174f5c50580a501462dba505ca0b142a02a450d45958b2a415a9eec03f08da10129edc34b07b54f66133843ea17342e417c537388c64dca9ebca0b14da029c53e53d5811621da9e9c6790d614f4628f86930de14f3e2a883b90e314f369e68e1b0b5638929e6c5b30b5a38fa9e5c69f067e033c3e84a6186fa0e0c1b88b6494bf297c5908a5d06c62982590ca5f06ce0db458a4b138896110c6e141a785d20bbc0d34a5f94be2c4c1bc8b20a52f321c17b8cba96474a5c5968b1d06c62c8a94bd29716420dbc58a529786d20dec589461f8a7a4a5a30bc617083a187a9e4d19b00454f1e60e807f18954f161278b00a78716f414585c0a7834ec461853bf804e4eda9dec7a110354eee12782f704254ee617b8de2a76f112c2d5841507e54ed6359876497a32f4407953b3a27e046a9d8cc4700fe30629d7cda700fe34d29d6c3f32757417c10953a98d5a4e9e35384e0a74b037401153a395e64d140f453a19a5601fc6a8539f9b3e34fc03f8dc2a73b09e46c7539b81b6008a9ccc4971bf51dc63b88652a72f14ec4385395912221029c9c02d08c601aa9abcfeb02f638e2585c02726ad2bd65858af4a7231784552538f88ba38a265fc5ab0b5a32fa585d38f161617a4601538f8bd617945804bdda336014a57acaf5179e179c5ee538d8bee116c3e9538b82da12742a553898fee48da9c3c4e708b22022299c02d080114b6296842f0a654e161ae835f0e294e0e3648af2a703013c028823b20b54dfe027805104764aba9bed0650a2d4dee37f8548a6f3114495f537783224dd60c588888df7054437d5373805a0ffa8cec16d0322062c0358889053246740e782daa6e30b549b7c2cf04dd4db68e680b106de14529b5c6df0a294da62749204a6cf18141395365906214529b1c7e510694d863d28834a6bf06440f4410182020f3c0f5535d87e220c4288535b81fe0f241e792652336) (ReplayFast.packedGroup 6 0x11bca91537f96be1fe440c844326fe548e0408fd50ada531c7ed537f96be1fe440c8443006611bc8a495230c8e41b40408fbd19c23f6c9bf85cb298e012c0e28a30aa4711bc8a4819f00660abc02692af010233825afc44316be4494215805f2a463d3c92082891e51548e892864708de548c83680811f7a3f6c2e58bd515be012c0d88a30aa47191c221930501023f5474f856d004e54941f94b5f888600cca918cb31e6e3d3c9208f291ed6191c2e5952b20da27cc8dc80db2a360eac1da8bb9057a2d7aa95cf4f24823ca49828e81246e53e47af5523aa4602047de552988de067c01d951aaa4f00a491c55238102110c9208f791fb6172c67086472a463f542b69501102e20543ce87ff2912000400583f32a4a097412a906d230e2f54779804b253606f451855258066457c02684d709b62bf42f38bf8aa473384019846f033e00ec8a493f32a360134982951109b63a7c1228c0b004e2c142f383f2aa43085c10f80232a3f10b402f5511809a4abc17482ed0cba19b42de822aa5935444964551d81ee0244062551b84ba0954195551981aa0caaa8ad2af145d5446a8894fd1b2e115c6b88cd12a320a646d085f70b9618f443288670fee200ca8a551980663684221807508de3674a808817102a1fdc3ff9515a76e0004a445511a9fa5444a8a55178ffe44a2a8accd10b56110c0408d751ade541c2e58d7eaa27008c0489178aa2353f42218cd1010235d422b85ab2a220a646bf85f70b9618f4432886721ea214495982bf0bdd5446019950f83ea04a603a8433086e11bc011827500e2036c094550d804e0fcaa85c1f5211e089c1148607281d54262fb9192aa0f00a41278852aa0b070c5d9550389020fbaa80c4590ada11da2a9c5530ebd53d612e94f4a9fb0f9ca7292e0a9bb11b4a6e4cd199a21aac356840d00661024a7e841119f553fe2af92bb1a2953f635686ab081a00cc204840f19520204669517b84fa45eaa73c41529cd47fe09c91fea8d713a4a7e52c99afa02046cf4cd1a8d63344019910b07ce33e62088cf899a3103c9648cd10102329a964c03307ce442a430c5f725911f963f28860a9fb04f4288406388a2018a981c3e3260553ee41693f4a9f311449ef54f7a71a2052a7ac2fb044d53ce2af861c8a8f05c42778546a9e3016427792212599444e9fa86df2225485e0a39216a9df024c0a980c4a42f122490b54ed89ee04c2a74c58b2731531602c94c4a95f13f4a57546b881a53a4215843308da11bc20a94e722be51ac019804f00be0d3c144938104c201c4192831f03f206940918022a9d70eac1eb4129876204a40d254e9881a4fcaa73c4111b654e6629793990a595396019910aa9c710d42158531099214baa70c3ab05bd06760b594af02cd00ee01d819ca9bf10bc21e8630a9bb1aac356803f0815536e0c18130a9b3105ca6bc10d29a55356156818d00e1534ea4a8054a9a348dc89f9368a99f16cc7cf4d238aca15c469154cd81fe45d2a65c2cf28214eee30282870c5d3d4622d84571ea13db62a8855309c103e604880f901c93d9e7b6856b1ecd3da62b285711ed14ad6a4a9245055a0aac441846d07ce00cc9dd91752216041495a94a50d56102aa4ac25f248a0ab4155888308da0f9c019910b294a102c35585bf29295326227862b087a14a2a45c42b2915531e22d8476a98b13bc3e954c3a542044497e54c189d2139c78754bf820e45d412f92fd88de00cc97e54bd89de05c408e54bb8c0a0aa413854b985de0bac09950318ada15dc81854b784ba0132a5ac03322754846139921104dd52ce217843d0c6552c60108226a95f024c09a54ad885610dc31954ab8656489401d80910866008aa54c69905fd529e32b86650b81489642f9224a94b1ab4070832aa9470d04a1654a18c0a09cc8969260a93f1bfc5a451a788ca469aa4ec41528ed526e9ed82e2a933172ca4bc6ff181d5256019939b1111524e34885c0a923041c95053bb81ee45d2980c02926014d3e01293ba96430cc49a7401380b2004a135c45104d529865308b20a71b111c9c64bd7867e2f5aa2fc45b2661484e01492128c1b109c306460f884e183aa0ac13d2829504e2c49412a6870d049a152418052490295dc44b2575475601391d4a87f0eaca2f5433873650fa299c4630a654ff61cf9432a5eb19ec9fe528d88964bd227cc4f9251943ae22890eaa39b05048e651938896464c1f9532b88a24caa896c60522594a2e303928aa91f1a54881548d8d161ae2a45c4370c6152262089128a90f43fc1f9529382aa4a4a904c3e72411521627b81510a5d520e1d482b2a9030a6484a547f89ce151aa3ec56726f551ee0a6818528ba0e9c0f2540f8d3216f243ac3e710e9474e89d80ff029a474c822940ea3af03fc8eb54798b0614aa84dc41721354aee13d92baa57313c495c54778886116c9209475a1fe11da96cc14725b1474ea3a804f23a60142a3ac037006a413c4448054a1bb00cc86e54738b96214aa37d46f28e30aa4a08546f806642caa36c5cb17fd51ae019805d23e210ac9f8546988d610faa33c40f20c5519621a8072a8c7139c289514787d2451a966c13925991f0e3d887c2a4cf13f493352038c0a09ba095c12b24054c0698083f2a553139c9545461882644a2a2fc1d327b5463e2b2938d105a463aa2ec0930259516e2588558a8b3)))) (q (q (ReplayFast.packedGroup 6 0x373c22c8c5518ae00cc221810d21ba4b4c02684171b96095412e8db90aca217c23b80711baa41b4323881d102a0a642e5886d0ffe2b7c320854307f94b4e9398dcf18aa315c019858d021a4374026841704aa09746dc885f224a01c40f48dd520da191c21983a90b96546c56f8bf503ea14f401180dd17d94b26019858d021a078c026818d0312546a94ec44b07e6212e83c861c8f530244011417f87823d6a047d2370ff641943c587f5209a12242258141011613a4a6891cd015a144428a808f073a1b5c0bf857b0f52212a8dec5f708c21f4a88ec5f708c2202288ac75907b943e62c5852e9f7f09f4672c6df10c133461d687188927124c6684cdfa6c60e4266bc15300b5334e91b8489028e4df43fd4cd1812a13e2663c1f70b4532f6375852899730164a9c4c9d878a1bfc3994bb784fa1b7c5aec5f70c352b76144911484cf054c94e419f99a2067c1338c4b1a22335c56e8cc720c653fc3fe4267833e537435486ad19a2110c964826719c63284669845719ca17dc56e8cbd20c600a42da87f92326206413b950108ee017c66f8563085610bc2ab4add8cbe2b72133c65f04ce020465c85f7192a327456ec28923d6017c2158431224a2bcc8a04267810232d20cfccd104ce067c6cc8fc71f923dec7b988798bee16d40149534833f099c668819f10f2191c7bd83e10b562d7456e8f592a463c8a56ec2af056200cc4f5910b1f7e2edc56e81b12a293efe13e8b42976f27ac885826300460efc06d8bb721f20caa5aec5ab006601c45ae82bd0b562d745db83ab07ae0aec1a48b009ef700cc14481f500be4474215842d25ca44948a4802301b63deca8392d300992d7ea8d9510820b04148de487984ce2d7c20b8c4710f12d7e1338db3033e33445af8dc4856f172c15b4bab88be112c2e582b70002000c01392ed1aa2139c2778dbf1aca126494a4b5f88c2112c2d585cb056e0004a44880121ea09f495942b78b5617dc22583f32326214c3fe82b7239d067e1338cd11b86343c970819f047f40a47cb900907c2191c12785b30b962ffc8368b00833f40247ab90290c8e172c0cf902329f2407496c8ebd020e4c1412e906d1462070c0d88bb929d62b7a0cfcd0f006611bc963819f2a5244948a493f31e220134982951102da135c26284d11d7a08fca688fbf2039099e66894fd25922d7c1338bab2a6e54ac78e553989d24e32a9bc0290b6a3ce42fb953584fe464aa95ccd129fa4b245af826717563cbc22b8443006601942d58f390c8e17dc2e580830f061e54a958f352a62041c73a80272a674edc3fe87f50ff221b43ff88190c760ff429d8476aa630134125906d10a628c401380ecaa57327c019846f258e067ca94912522924fcc766804d260a54440b684d7098a134473a823f29a23efc79954f7a9ee11daa91c5f7192954263fe855f0c2d2eae5d5811101fa5424a91803300e253aca95521b80b2486aa96c5b5260154ae1f085ab0c8e54aaa84cbab2a5a00cc08880fd056254229cdc2bf10a52eae019804d27360f8432385ab2a6208ec5d58260aa6316ac1f0803300e254ac1a494eaaa5f51d4831539b8066013412e82552a5a0ac47bd828903ea017c215842d27364492a96d149086e4512a95cb5d057a2edaa91c03307c2191c2d589eb221645e2a84c2af1ef52eae1a48343176e2e441608b4304ca0d8c5d55507847609747bd52d3868a44d2911c5b52a113dee19582892a0d3dc604b8022992b00a42da827b2325099e04082671ee232540838f710886548c1f085ab1ef64b4c40b87f720c60fcc0138e849ef7041c07e845100ba017c0ab827724463dec21a86d30c8e437c5e75523820e3dc422194f925a6205c40a87ff0fee4edc00080271d2e5224750552184422f3a86fc4d709a214a27bdc4430c2e216c2af87f9103a0fcca8080271d393dc622b84591f7532560408267088632541f085ab21be4b4c40b88150fee1ffc83183f31ee20004a448f7aa1bf00cc0268647145e07140e181b117e22edc56e858b0692437a64ac44329f24b4c40b879d0fee16ac1f983ef000a009c2409521192a10ac9ef552185de0ba40638c86a5a711dca8085731f993256892816d25ca00cc026825d04aa461ca8d80db2a42031c74d93f71cd9099e237914904ce044464a823b04c253e4a954c9584ce457c26884c509ae041c088846f224a05b48a4803b258e548ca9692d3192a336ca688c86aa5b0f842379149007600cc22884f10a52155c8bc933f221616ac4f5552388de45240cf8033055e54427dfc45109e201742948557291e425c362822b0dd616f48a3859b087d099e133845b08ae3efa133c46f229200cc026823b224a05b4963844304ce54ac1f08261069216ac50e8477102e1e743fb9063276e3b64a918f74943b07240e28a1caa5700cca94865d0cd219b48858cdb2a4b16f437c85ab0dbe27ba133c46f22921144278857f00be099c323843f117a07144ee5523800a4fdaa83d10d00bd4dfe10f940aa4474b940d2912496bf4b24a7e8cd116bd3d963fd82f70116488a5afc44316be1fd43fc904d0ffe20649bf8f371e9e115c23b95071eca15947af845120ea0174740813702ae3b54277808b023614f49348f6aaa0f3d3c659803308de00ec8a49523009a54a479485b32a0e172c7b5552399664b4a9bfcb5f0ff22064221937f224a) (ReplayFast.packedGroup 6 0x4e542bc42638222529211fc60904dd067e1a0832a831f0a5c5a1408f8b664c02001c003201e067a036c4652989000e047806d047e112c0cf8bab0006508c8438eed1e1a3c4c83c8e712106040c0ac9167085633fc0f0859117ca01da047c059033e2eac0368883047e112c00183e3210e023c0c784e904c602bc0a186df04fa21847cc90630ff6419428a85130912158c8b38ebe84c7112c1f18f731f923edc83191bd0fe9063e7c9901f2a463f0a047c11300b2067c5d5823f0896000c0d683e300ca098c27481430dbe07d48f5828902b2017c68b94ab0862009c04794d11de2063c13992110a7e183c91686c916a5098e8438d091ef501b611f819f1756000c0c1806d1dda060c22590871e1a3c4c2fb8c951dbe41e47c88e70831f0f8c91b814b0832202a036c19f031e05b411f844b1756000c1f19087274e5344a88806d1f8a3dcc7e484651f7501b6274816d29a201640c7844b07c64c0c8418159085610b402d827702861b7c8a4806d04c6008c043811b0f3e1fe48318f9527663e62981c44b1d763a2475f8465260554462748059031e112c1f186df1f2252ae74c8ebb1d7e09f49d9c46510c14e9e02c844b07c63f0c80d901f09de17dc2328c9510263e4c3d293611f223ae29b0c08b027e046a985d3b307e144be0ac80c2847f2eac8978883000634447e38f7b047d4b4e0198070a25f000c0cf8bab210e4074a118f1102da0634a688ebd225e01b40cf815900b6420c2168103000634446878fc7009a4704985823ea25f05648f84bab800636646e18bab033d41e62fb923720f245ea5d5d273021a43746e084171b662eac6e24003833e403c001501590b24d849b45013a222185a807c40d21b93eee02c84ef0bee4b4a7c8c15923d53c2632b92109de348dc41888589dbb05b44414d29a0c616d413f8d289a3705640f54cff80e6005c061834103c12166274848902821442426c591225d048642c84768007067c001812119fe110c0d68065006649cc0869087284643740268647082e092c83694ab0b560f845ff8a2f01061e0c3ca80ed004e0fcc3fc88191a3646e44264d1b9f72172c7e8484d9f760f8c7788fd7197216ac2e5884d0bdd33fe2218ce31fb649cc8438fd521ba3f3c2b28417298e3ef440b87f724823dec7bc4121824233fc22183e324e6421ca1190dd082e52ac68d8f092372205c40a87f720c63e4465c8edc9e13404ca918f8c9a37403c9d38f0899ff110c939908721ba105c80a8cff202246e440b87f72a4e3dec7c741218242346aa67c7a5023d339613e8ce49a2f017c2159423031e161c98f80191a2d339602c84e919c9345e02f842f0862157413986cd2421156e35686a90ab504861fc8443006649cc086908728460134125864720da52ac68b812123723e9e40b90f51e3316ac771c27d0dbe185a090c1211e32548c770412187c6016427781210bee4e3442b827d20d1048627784570886533c7cf9063005209eca9687fd0fea1fe400680110abe1ed482687ff10320ffc30b821308ee14f41b781209a2f345c7d393a70bee325477154ab9ef60a240fa865f00be10c490853a788860f8c7d385f71972215c8bd4fa79f4a3c5e83185b504f634a636f95089a2f40bc68b85ab0b963dec1f08bfe9a4b087c0654d1f8da612042964d1b9a3e191c1fc8033021a013483690871e2e1aa46928d1b0b9615945fa8c0f0b221bfc6944f17a846421c7d38f16a06b172c4f94f1788863c5c8dc88170fee49047bd8ee49f4f0fe48369087088640d48dc88170fee48dc9208f7b1d1e3e9c0ac85cb02862a9281ad0330b963dec1f093a71f39347e32383f9006649cc08690351a3e01342e5906d1ef60f847d193a78b662ffa001c41500054ce62e585ee8007067c2218003021a00cc0d6806501061e0c3ca9339082e437299ccd971b42367c32385ab0b9654c2969c80b20c54b2636f81430a2546e622c9338a12f1cec84b47c182a2078a272c7f707dd0ff605f83010d2a14b204bc10b296d000e001809707fa09f414b84e4812f067c08683fd24e6110c86e8417015e46e404b87c1189e314c2b2827d0dbe16ac23b929190b2185a3e0c033009a097412a885f00e20ac40fa94aa812f067c08691b921ba105c3e08096a3731974334866d29ca549462640978066013412e82550496110c42f912500e210cc04b856308ee205c40e87f70eda16ac9db85ef004e353c2e58d5897cb0ea41ec409783c607a40b483a90656025c8dc47c18d5a195433086630d4e313c61185bd0936138424485ab0b2219345f2400387fa000c14b827d07fa13961f085ab0c8e2d0a15bc6a709c9000e0cf858d021a0ff493990dd082e02bc001815b252212640d38091012a4b2425a93a68007437420b844325a60adc0008003004e308c6108d4f259205446ac8d4509de4bb215bc27d21ba105ca8887c1187e0adc62d551198860adc62f47c180660434026825d04aa092c2c6885f00e207a414c83bb058a1f04a3ac7f7276d4b4e9398d551b6e009c15b8dd087fb067c1fe8d8f25a649cc6e78dcb0aca116422195111aae47046dc9475248154469398dcf1b96541e2b2845929ff110ca3a9236a6fb206423b52d387fa067c086858d052e4b4c0ad94cd212612641a4852d25c3512406552d39b1e09e46ab82f707c2093c2d98b1928162ba21fec19f24e6)) (q (ReplayFast.packedGroup 6 0x23c13b92c500661154236846f041a51dc982889f04b636446c48d6f1b1a1ea422195010c860b3c40e881500e221b4408816d2b49227e1069305049600cc962947708de11b422a808f04ee07f43d48643059e01c40b695a700525624acd47a9a60a095c12f80330866442c3d482ad29c201c2106c46f08da10ac22a92c50066539c106824b04b646bc44f8d911b1235246c38d6f1b1a009c2e5950110a60aa440e88150b4a01c44368811277605b432195a4a35f11b4106906d08de11540478277258a00cc2218a131b8a36cc2e594970c860b3c8d795a6a92f37046e2948b0dda371c86b9496913f00a4106824b258a11b4a73889f2b3737146d9921d8b6651ca44fc89f258a11b4a73846f08aa190cac4489f841a096c0478277244e522c34885c10b3a227a599d2af2541083615492c508da539c2378455011e09dc019807105ba05b432195a72b462ccc90e8d89041a2d22599d2c508da539c2378d91041a2cca90ed2c508da539c22a846f006601c40b6808f04ee0b7432195a72b362054408881d10da568c90e95a59b0e35bc6c68d930b9615b437f95a4ab4f106c20e84431aee37146d98dc11b8e172c37f856f238b471431d55a3a9ce1154ad18d771b8a36cc6e08dc72a4e172c37f856f0ffa1fd443688112b4b18ec2138548ab471154ac4d59b29c7205c3fb9526811f4ac40478033260a095ca7182ad2601538e047930504be041ca488437006601c41439251297600740fd958707625624a4dd309295951de95a94e6a60310cc885825b04be0b1c16787a8811f4ac404792c508da539a3d9c78b0f6546b66e2840f1b75023e90e808e9acf15cc2b28d7a811f4b140478a130066359c6b78d491b12362c170857308de3bc403981991ab9359e9588029011e4b14236846f16662d249808d67235a1594a3b8d4ea60300a46bd8dc91b6e15cca3b51ad8052359c96c856528ee35d26b3c0291af22d146da4b499aee35446e092d91b7d2d1e6bc94f11acd2cce6bf8d591b9a4b646e84a13888611246df42e19ade35246c592d91b19023e90e808e841b4a7c95084d109ae0a4412d844f086a46b486f9313291e08bc31082e12935023e962803325620aa48e48605050e4944a5d8455086a11bc038955903da07e42df922d076205b45998029011e106c2218d771b8a312c6d98dc10b66172c9578a13009a071412595a304192cce6c88d871b1a172c5a38b490c861bfc6c9408f855249442df8b33006601c414394bb03da4ac42379301024a538c04786ed05b650fc02653018762069406a804d04964c042d294ad0dce11caad1c7ad0f6a20443fe854907ea1bfc24093131b8d5686a9387f910325402047c24b011d567e20b94d2ab3b116c22c8dd0ab3711dcacd95010aee374aacdcd812aaa35eaaccc0291ac6356c6b68d691aca2d162b69476968346a402a42e180660ab403883ab05c12ba65a08ae90bc22d129d5d5270b664eaaacbc56528ed565601994d52542557c82751e3821a16448f155938dfe15acac8c58d17f9563e1ea858f03d51ea6219922729161a442e086610b3a1ea4195558d8b161bb43b0558ba7b60132ac4c271024a4992ac3c5c10d321a5c9eb4b37806601c40e982da913f4ac4154889e966700cc03a8437253e0a1caac95871666195433086a70b822cdc2ec8b30ab0f00cc038828729760ec49a950318ae640c2ac2c5752035428632f90a0892b125404a80c4a13700e484d5583a5fe509a8ddc25b03ea46ecaa04253854e094a549ca4f1526178454a5581805a484aaa1c25b22ca08bc82482f12a8555fe248847eaa2b0f5416f425989e25452129c25904a60caa136c2a704d9024604881aaa83348dc3fd90650f161224a68808b10b205b4a0c80acaacf096cab3557da2ca412299bd337242155ee36295798d121bd2a3cc4f102b651e2abbc79901dd55d636d914eaae705c46fe4c7198de31c4338553f887a14c29adc0ff2a7e4d6aab8c1f904e9145e36d8516aadf024cab6c14d018555ae0b793f6aad303dc8f65567809a4114171537b88d213bc0bd937aa7930a0c9e451cf8b96473c3fe53c984b6557caa081f5044e53d434c85bd0cc20fac332859b242209bc04982a72791559614c9148aac70aac15692aeaac350a40634f7b85de3deaaafc2e905da089a0cfc2e9033d557621b91c2a4af1fdc92b555b8db20f0c1c84cf9882a33e2aacc2eb05da09d2aabc6d92a612d7636c8b5ca53b16d494e55558ad611daaa9c1872a2955462da8618aa9f119c3e9554da15e08aaaa5c4891701552616981ea81671fec3c580b2a54b1a64952554780721022aa2d50907e5550e07380b2aa8307d41419442aa7f4114824553d82b64ecaa9dc5f70c2954e6273850ea5c3040c0ad849925c24ecaa9bc28304e554d60ad9196aa6316d4a849062aa5b0a6416d552b881a54a612d91eeaa4b1a9c3548762aa47413c0f55515895e11ac2ac55118b6a1872870c49721c1536e01f8404a98b43fca6354638ad2518a834c5f720d152ae0a894eca6d71224273936aa767163424c852c83cb040c2c6815b0a5a0794a2580caa74f054427b94daa24f040c893539588be5312981c3e10b56063a7ddc5f7232907de1f581f700453dee17480c69a2f104480544ed8bfe13b43e94cff848a175226ec4b509b9325627b813497571a442e144198e12) (q (ReplayFast.packedGroup 6 0x52ea3dbc03329aa03fc89d94cd234a2224a08923f059a03e425e81e88f5317bc3db8854883700ec6b98193256a00cc4288d610f9252fc982840d1b5641b420d85f70f5236b220dc4ef1b4e15b40b885cb08c22ccc6d8841b055a11146d68da90c86162c5fa441b87ca106ca634851832600cc9828257256d1ea60838033055201c414394bb0762525a20dd3951029064ea378192855b111c6d34193a5f6064a155c4472a01064e01d8193055649146d242ab8076064c15582ad255e567c6d241938f5209dc428803b07f2118458985cb055235cc01d8dad006601c40b6807508de00ec6a68193083610742228da9126e36c46d58b338ada1bfc8e2483f8f4a20fa3d4d1c91626214401d80331a9a36946d685cb055201d40c984451b5200ec2378dab050e52ec8d78937245a16fca4f8db0832700ec019807508de36ac0388d730f52205c3ce92cd1ac2065c0c98889006601c40cb828705ba0b6c321958a962700ec6d34937886e10ac92e489f88264ce2428c85104fe00ec6c24851a39200ec6d39223088e214495988678b5a3612428c4470abe20746d58d730f5354042098da48a0f24a4102893688ab00940a282f70155098e17b8210811f35340128d84807700eca4892fb011d048e28383ee811f00eca3b812318b6317c01d8033055201c41318123006636440478dd5055201d42378dd11b8a418c3fc8819089654046bf4263a47e4692091c03b256a023ca3b8b13024653341258263024600eca66825f256a4b8404783e120da49cc589947708aa375c6178c2d1b0e532c2e585ab17fd11566c78db91b9e372c01495968247023c589803b28ee4ad4982824b0246098e6c48dc30b5636cc0149472824700ec982825f0496023c5899477256a048c1318c2f185a361c6b792fd0b9616ac6c685ef2a02214440c4263a446116c01d9477011e2c4c83187f9103211dc3fe87b5058e09dc3fa85b5005217dc982825704be092c95a83e3006611546b392b1055204a421b807103da0bb41389187041e0ec4acc82f1065601b4a0384991b91048e01d930504be023c58994771b1e315462b92fd166d00ee43392a10076481c837842b02460734892403b90ce4a8413187a90076371444f810d1afd227e13187a900763564013808f1baa4edc3fc88190896316c62f88672a02530c6e8486784c61ea401d92fb1b211ea6206929f22be5254170c41508223e2a01dd2fb0076487c01d82631a9236249398d8d08ca009c0478d8f0bee112ca6c8d870b9654ca117c86510ce1fdc40183f3000244a201dd2fb0075048e019906f253e4a84215842f221a0b84837842b22920aac950912501aa4b94019910d051e096c903808f034a048c0fb811116be195418085bd045d0b86a6184d7223d00ee131808f1626324401d8d891896311c6a8929f2542009c2d583f30ffa157ca9d86d32ac600cc03a842b086a11bc86f8b488077098c17082ab055a00ec6118c211666352201dc2e1055a0aac14c808f162632441318033004e227c237803b1ad61ea4950804d185e30b444447a988b617dc08891cf0f51227e013889f04b635bc8d68d8c913f01345a393b71f761fe413b8819113e540462992ae968f30ac61492ae85c3098c0198075086e0b848e18d4885c300cc0478b13192201d4219910b08de10d4215807104c62d1c0cb819305c2096c617888885c3009c21b85f726a2470c170535180a2013426884d7086a10ac29486d327da4eda5a3c02708b617dc1f193b70b561ff43fc855f103254eca6386d30ac6359c5a381610a5d2d1e5a38dc8a39f473c9db51adaa0251d440b4c91811e098c6c78c5518ae4a84ab180332aba01d2131d2fb04c5323e6488c8f065546ae20a8411201141fe237803a9ad700cc1f394dd2b3e442c95742639ad63564131907f081a535c8d6507fa4e637440478dd50066418c3fa904d055201c40b681831ada13bc9b042639ad6316c6e2907f081a46b42368883248a536ca6982ab055a098a83fcd6b1afe023c6ea844b20c61fe440c9501244637426b5c08f162635ac83f94d929cd35ae83f8d6b1baf53640868033055201c40c492b1086e55642da94d50052013491e824b28e6310a6b5d07f24e6023c6e18c551aae315c6e7845b2a4e1fd43fc904d1032531caaa91b90ac6375c6e591e3021a46acac7816d1ad604dc9a85301a5be539a83fd07f2392539a83fd07f244711bc958507f8052023c83f8dc304fe3eea83fc08f10f22cde6be95a11b9d0b1e0149222811f00cc962808f29aa51c4163907f299a30bc616825f04ae4c02163c08f28e22cdc163844329252cde9628d9118be2cdaa49d2c51b12312c59bd2a104b60a44aca82ab166d0b1ea38808f258a536408694e7254235246178c2d1b0e009c2e594930066023ca6a824b04be095ca0894cb10a6489416385a5244d4c06a0893012449525e9588287297646bc0fd9587293551c604792c52926525c62f8c5b28e1525ea49825704be023c962810d292e110c5098c4b188e1634a08885f059a07a2a4bc08f29264b14a4a94e7049600a415486052ab2504490e8c428cc319842e05493806642cc04753bb85ee2e52613cc27184a0caa8d7c2a924a12d161f5842d087618c4a49862e913f557c616408f811e4ac23d4cc43187e4bf222ac029188630ac5a28c52841b1e7441c8548811f) (ReplayFast.packedGroup 6 0x536e1d583d8a9b3161c27e9552a9af01f471a485990b23ed2921d21507e9216642c8fd31b4611449218e35248e000a921d2431e76534e03e8fcaa993060c937c10d24dd490e42c8fd3210e368a42ccfcb10b23f649218f3b082a4b62921c8591fb21594a6994c9081e490c7e054c990b23f6427394bf89121124013814b26b9216642c814b297d216679d94c9246e1fec8328fcb00fa15cc71a8859258e3bdaa5fd4d71f9652fc6d1810d23f2535477b81872285535e6d1840d0b0e0434a6b54d38912009c0a584e7081a1124a6954d7a9aa4c8c77b54d5a46e1fec832878b0fea41342448449004e13a4045936ca97f103ca5f54d3a6ba15947e554cb892e4ae2a64d2df1f82103c7e554c5803a04d2a61c05500a200dc95754bfa5be3f02a5dd4bb1c6a01f46d18fb5081e3cec7b28ea321060564229805b1fba09dca5ec6df2a613d960a18029246e12247b254bb9b46327c7da549f8d2e126c3359084a9370d0ca2452178476485aa2ac34728a9525e1748343065548be1db922ea92b087ca1452718e7a4e1a936c7ed0f2a03b404f830096cb0e141b98b6496d70d941bf837716d5422e938908b24da2efa80ac449202922862c888a0a4e31bf49384c8f889e323a8e2c411238921662248858a927111c9594ef188923bc20f2c49903c946e622291b8a113073ca754f698ae63da2135c01b04d5222e234888a8d0f024c84442f98d0e0be26b5c4ff1ad5106e221841aa92307d4a9b40f9806a03e28eac44923a932ae6148caa9a1f0c7468751f380b247ca8c7c445231d4cbe232932ea5db118497652cf887a4b3aa32c4c10ac14936019818328ca493268dc1031a3551de02a91f924ca087c06148a187a622828dec3e5237951d683e8cb2a8e705648f4547182b2481aa37c15900b551a62fb92f92565517e21b862a87a300dc01a83d0a8970d54896541183ea4cda091c5ab0bee112c1f190f50fee2024091953aa7db061c0b453b3a37643ba9cad427100a4e362e585f708c218f29c3c3b70e294d9e81e82450cda0caa9b0c01700a14d461d483b503d149c6845926d24e14d2e1da82b2a4db1c9c93652718e3e2ef2936c72d1829485e1da94a4a40b0b341a48be4a34336940168d34a2f716ac2d98d8ea1f30b3c9a54f7b88a6329a693c449242d346627b81550a55332611d910e991f1bb49364c818dda43e262ad4a90c553146849815b0f6e512c9d94c4d9bf64c4a61fc4fd07ce51a2618d4a70c552f262fb8a79889a45ea2d0c1870df5090612085a10bad29860fa951285f30cc405382f894bf297c5308a7914d60d945364a7986ee0dac53c40d781aa035c03945a38c02168a511ca23099a2f22613c075076a01ca06ec47d01ba0272612c157234130866148cea98330a0c9114b8385d644b25b7c43300e92d9e01f846d080d1ede0ad810324e10c7618e8b67183230a417682eb05d20bbc019927318a21edc61080ff22763dec061802302b610cc62691250aca13240e7896d130a0d8c4cc47b798520c745b38c1924e63144613845900661edc6128cf1011604fc5b7840d08ea103c61f8883240a05b441c879d02352dbe18e8cf1004e2d9c60c803b1862315422182eb225a3194616827705ee093c9d54b67863a3154032929f27810c766788c29190201fc84393290cd2197418d8319061e19bc18e82eb05d2126c6358c8f19c23464950848919921be417b8b8316ce1b6c1b48d2707aa2dba640cc6b19e2320497d8002a653056483052fd85d20bbc07f956c99e333c46358c36a0c30ba41779060994713f417582ef1945309e18d8319061e0c7417584e709de31349d38c26a25f0ba4177912ea56f0bb4174822a996f114c8414cb38076000a653c14f00b9328e0c3813498d31814aac47b785d60bbc3db4c6585da0bac9b34c2998ca31a40408c2898cb31a415a808100fe328c6328c6b0005326e17582e9190b25cc638c363131531ae30282ed05d60a341394c6998e231a403e8ca318e231a403e8c6b18524a8464d92c5196647d465394670ffa157c2da844704fe4acc65b4c71807631aa634cc6b0cda19a432e82ed0cde0bac60c92c5254247d46408c6918e231b42078c8504ee4ad6a0f805e990b0b1c64252b185d60bbc64a52a1851e488a131c02504c54a7e17682eb050e4d9a92ec135025a13dc0b5522384b6557a8fac2ed05de0f9c8fa4c6b98d6488c618523f893248fa542ca8506de29e291fc1071ef5488e6668c9fa492000a635cc6b00fa327a910c0c5068a032290fc44f0d8e1bbc31651cf8012003c9c6459f8b3e17428e4c6990ce1409e8108569204d0ab622582ac9ad712ac6b551c59f7641a4000951710ad46b683685990b7e08a237ac6c90de9469621a8530a30f1b6c289515f89de4884a5e510d888a4e1c40b91b89baf02cc1f84d6b813655fa1fec34507f932462218573298a48da62bc64316912d7e04d84f89693162c376844f29924ca43154b47888a517a106c171259a13bc1064b33828a0bdc13f86d916652cde09281669667556c3f28616962748849b441938d2a0c1201dc03b2542043401d80330552543a01dc19300764bec61d4937903611da42ac46f15ed064e01d819325f636ba0c9c1930066442c21992b08f6f060c03984350269064e97d81928837111c2228ff48327064c3db92b50076106c6d24851850e))))) (q (q (q (ReplayFast.packedGroup 6 0x15e2022c345043601dc096809d026204d4ac48047068a0984022804b0446085c05f819f0bca2384011419f91b6008a05fc8d30045011e546812d026204d403b819f07560c8c5ea9589017e0ba426e88490a5a07dc52982710982011c0388a4308fe291c52d8a37149e1cac2858069037239848878e1088ff179c5518a67147e2a44285806908fd290e54a8aaf14d2290c52c850b08ff0aec71641f7825a2a3404e819f064640eca5d8a4d008e0d1434c94a9017e0ba4a3c81f7087210ec262847e949b04b4098813500ee48a452644dd825a04c409a8077068a137454e94a889bb01dc0968131026a2bd452a83451a8a2a3481d958909ae1d6c26e4a9d844648a452a4a8d820e433a10dc68f0435196e10f826089bb040c1ee421b820e0c0209ac1d9288d04c6096809d2b1202fc0988451026a0764a47910301760f7432d868f2352162c95c914b08721374011821b00bd137601c804709b904d6098845120ea04d2543c33d27a504c6ac48131021a0f72098c107026129365268a8c9487290c0348a6894a7294c2f4925894a72a842f58a5282630d1409682e9033e0c8c8878131013a46a418086590d1e1a6409a842d153a016c10f805100722a1a54ec0470046086c02d4135a29a46a2098c0bb02c904b60cf83ab20765624a5d80bf025a10c421e8131026a0764a4780bb07ba46a48a58c9515fe4d8426b8a9c825b067c1d58bd5297604b42178e6d026904b681d958915e204b25ffc5690aca3cc257fc21f00bd2bc605d91a922061a6434781d907ba2a743ac84d70b16325402f821f15e92a7605d91a922061a3ca4780bf0eb6294464a907d0c8d2a6e7aa8f3500fe384a543c5d715e1294627b85289093077c88a44c195fe2a1a138ca9d1536179c528412d97aa52ec0cf83ab28ba445c8d44077833e0eacac494bb068a04dc03b81df07ba1d643ab827128ba04b409883010982005c21a86590d32135c20285d710922ffa138c345017e52ecac48bd500ee077c1ee87590ea209c48f39537068a4b9cac4807703be0f743ac8757043e135c57a4271826e45cca9f91a504e2445c14b51a5a4764b9c22786309ddf10ac8d24077820e01da1fecf331ea601fc7084077ab1204dc0cf83ab17aa52ec1fe8077026e55b40968eef02615666a898dbe9ddf10f4736c01d04e901de02e842b085e01dc0988dff9cda3bbc6ff959900fe3ae2acccdff027e01fc7864eef9d3604fc7774e6dab2e37fc03f814b028639b2acbc14b028639c2acac1431abd563e215842f0ab9067e1a29589033d2f56ac483450752067e1eb8bd5033d562e0e983ab034902de1d48243033d02761a280b70139506e15281f9283609d2ac4c107068a0c0434c9541235155fe228906eaadb04dc1fe87ccaac7350403e8d7eaabf10b421c852aaa7f10c4a9f555d8a8603d29f7c28327dd4e462df954695531a9c354875a94af1b6c36c8ff494ab2aa49c88a56949b29342ef85eb14a9293652685e1151111fe23f955b8da219c2aacc6210b7940ee35483ad033d35161808659082e175a553c3e70bad2a365468a590bc62a9a5eac65502060c02424c8492ab22f5264ac0bb02d5300e81d89fa980301f469a4b079b8601f469f4b0382d632540b047cd8f9a35140a18d528f9b04fc3e64aff949a179c5464af195fe2bc204ec3010cb6027257fcaff0bb617a42f28b0695ff2bfc2ef85e316052bfe57f85eb18012ffe5e78bff0bbe300aaacc5e51815554e21d802104e940ee2f3891c96032c0481d8c02807b07e401e8128a97752eca9bc107235152ee1d3810d068a0f5c0fa8283020e52eaa99cc2b0292313aa8bc6c92689544e6cd807f1a75543e9d78d94a9ef00f403854e1889a36a2a6bc27d1b59101e2628407096952ee1a283010d32510aa3cc21d295151de22394f6a53b32e442b9492a31301548fc918928ed45062e58bf4a26f1264a3c44ff8c0a0a2c89681f50c5e18c42dd85b9266e1b248a3867109fe10fa839c7d5262e1f4c2af87f50c2a142c1f74bcd8d922f343794fdd843e526a7ecc289228210c402f46cb8d961c4a7e9c2f7000d3f2e11d82b29f831a6c1164fb5a0e60a82516c6ed0a590ade08691ef04be095c51681910316529415b8888945b04342ad81e9208a013a109c5230ded082e3028270800f084c003820a8d9f1b3c9084a0f941e06e40d88a2c941f2b6c0e28a0e9efb2e341b18bb49e77112c8318ef70ff6109c89b4ef780524a72751c6570cca170a5b1cb6300d22b8a510ca21036e070c5074e35889a535a580ce35160217645824e358bce17845ff4da39b463ca42d98f449b4716ac2d68f1e90b33f2c7da8da310b2327c71a48599b4621647518fd300fa3cec6d18fdd1fb22164751926702b23bdca708fc1297647ac7be54e19fba4b7c7ec4937a0ca24daa69c18b0322546a7eec8591d46534c79d8fdd23823f02a69d4e129a638d2a70cfdd29fa3f02a6bc4e7237a53ea7e9d0751fa53f767ee88591d46368c7e5950f1e7601f471a94e120ea054c7e98ef72976535c7da550f902e368c8438fb51fa6103c8dc4fdd90b23a8c6d18fb52a1e3cec0ac8fcb0fee3f72a6bcf7d1b463f2ca3a94d6aa1f543c6d14fdda506016c7ee946705123df2a87c8591d4641d47e9882f27ea49247ee54e1a506000c7da44958f6e12640ad858d2a3a125425a90af09c1) (ReplayFast.packedGroup 6 0x289616b83dc81a7034c65f875517c120a63a58cbe8cb31d5435c461f837201a470743df874e46a2179c0d10611034e3458bd30d1e2dfc3468bc30d122f8c32b86b30d6a0bcc5128659175e0e141b7838716722e9454783a715e60f6c8f38ad3035a2be4069820519290bce3478b7f0d122f8c179837b175d0bce3468bc30d1e2dfc91d8ad30d122f8c35984d91796142c2638bc50ce6034c30f80a9151e516441486a505ca0f7c0ec8b5907420bcc1c2830d167208cc61b8af8a4771acc32c943f175d19663448be30d1e0dec5bf40d3819e034c51284c717890f7e8578b7f0d4e0ea41a68cbf0cba1964346868b178648ec57c82cd04760f7c1958261209e06b406681fd192a289291dcbd30bba4d345ed518d8c52463291ac1c301d9488e3f891f4a43b14943f4520388b651da900c0d1192947d615e8397078d479e1a482d307b146a60ec9152a34b0d2416983d6a2c70d041eb515b87520b241eb514d89e214ba88bc04108154456352830d1052129a839cd4d1ae604e46b04a698d4629a2023c0470d6129a611b8a68848309042eb83eb004541462ba8516a0270354ac54c579fea16b47c14b2f8dda113c321829118ae18c4a6f85bb0c0612449894b2b96562cba7b2c4e9028609fc8098512994708ec6514ce18e361d7a5a8c24f24392d3e2d68616965b0c5418881a896572d3c596871f16552d3e3938723169d2cbe5a98b2f0e5a2d42605c28903ea338456e43f987f2172c2cc8c0a9da310b4828842d1a5e017c7b28e091da241cc70a8e0b20c61ff42af92bb1c2d43a61eb915321ed42b621d802121570e9c1d48274a0e734bc833c28d2a3d3de67078f791c1210b4828d2bf1a5d3de68288ed11c163de4703802908863b542168d2f05860b0402f93ad051a38541bd9530a0a3382c7bc85b31c0d40ee00d80509ef334bc144951e9ecb0a247034ed587ce38341f58ed51c2d3b5e37186e9228d3b562e785cb13393b4e1d390669da3382c1f38e0d081e383a28ac7fb20ca1ff42af814b0dbe1454767c4270c293b3627386d7250d3b2e0fc82af240539b634a8300880f022c2748489246e1fd43fd904d0f1641949b640bb817646a206cc0d9080d39a61d581a89be710548ca4d5b87c611148394d45859601d215bc587056d106612d841920aa015411386992205348609787cc9a3b4cdc3184d018e7e1c5267cc2b51e8a33e40018e1499f301fc7ab4cf580fe3852670d2350459069661381a48a0b3b442828ece8c1f11148b184768a0b356c2828ecd00fe327c6f945059da233d4768803b1be6356c9628ed519c23b2c2d6844719f239a422e80571d9e0f8ca9387fd0fea1fe42af881908ee340413b805f00b6114409b8ed30c1e14143e94d019ab64b1476a8ce11d963b3c1638ed699f33b3c67c8ce11d96356c96290751daa34a47694cf99da233d620a8ece99c333846ad4ce78072105c8284ce1a40e41bc2288cdb82ca4b149e44cd59002495caa04ccd80ae553a098c7210261332e860804299831cd438b48238cf2557441186b0997f0d348724cbb8cf211e443943b5876a4802651c3b52a31326623c80a7091d325617c90ab061113ee27d85569927071423a9348990f071c1cd872901de1c24448879098df034407943a58a860e94aae943d18db20a444c4c6b8d1e50aa62dc68f068e0c0a071c0e3274930de16983dc81e303440784c2d81a211e405384a5215a03c260cc6cb21ae18c2030c605051a01843184bff88ba116c6a04a9d8bee11a44094a91850a2ad2176c66d05da0bac548828518592a46548866d253e343c61b8c4717fe2a725cdc2f717352a4667a8a910cda344c6148c191946332c64c8c5b23ea4ca48438d01192634742078f6495232a446898cf51a42316c8fa9329210e34046498d1d081e541a61bcc190cd92a466148d12841b1bfc106466d8cda32ec1758fd9152119b654881fd0cda19746358ce1199a170c2da8c371852335261bcccd03fa197433782e9210e4ca466d8c8709364a5caa54a9199aa0c743058a9127812abe0eb807295432a8413b8c650c8e4a7c5508aaf04ee0bb41758c2c955f2abc6878bff154130b6a0f92be97ff09fc6164aaf954209dc9114aa1954200ec5578aa1188e0a145578c4705da0bac95a4aff97aa43a4a494aaf955e2bfc5508a9d863a17dc3058a9c955f2a8457f92a123ea0c7465f949310ae216c3ff87f9155e2f546738cf920c633025eac02d28c12bfe689831d18522a8460c8ccb18b6421c8fa8d1d1a021b7c67a840f2a612bd60b481e295e315a4a3f4aaf98da47146374aa195420c7430586469543191c6358c46953b19b432e8c370b7a10548ca8029185a096c95b4a8d951a4ec254ac5df13d92a466598ccc951b32cc61b4a698742033c3e74a679e6a2ffc7994a5b80fa34ca52cc3e9085a14bc24d4a559a8e34ac03e8d5094a71b448a34a4f885a18c42e14a4d89ae0142523c3a905a20f7a059c02723aa12240594a439ac236a40a08d4c947f0eac1d492d2946f2224a61484983a601ca20cc25b083114b6001939e89bb3de42d58f6e8983000c7d8447f80fa34c220cd16500a109c66158c330102312a10dcd791b7e01f469d41f7885a10ec319413583be1d641ef41318d7a14fc1d28418825b000c7164045868a5624022831f013b04341eb40778a7e0e94a1e4047a2b6)) (q (ReplayFast.packedGroup 6 0x173c4f955bb96de10ec1f5802107ce09bc2e782cd2b5627ca5b7c3dd2b76006ca878b6f240a42caaddc4ff18c2421c37b8a5713fd56aead5947713d61a2c65f55b9924226d42f489eeab6f27ac30989fea07b0fac1f383130692175ca3f4aaf955e40f44f1871f13c140f6392872b14112abe5028a070e42277a283c01b08662aba15fc2bf1259080e1f583e7207908062838201040625baadad09f04e556cead98a090e522782ad9c72f0e46278aad8c72f0e622812a3cd479140a1cc44f055af922e1ca448e933f124556b65038723140955e6353843b085a0fac21986c9230255e2ad4cc611346268438f872b134a4f3c4cc55a780d2389aad2c3c107863cb2ad1c91d0692267aa8cd48d2a31547e3958998a8f31cb439789dea16f1b2485b4b6f80362dba856d0ad07b1428e1d3827489ff547c27f5077862641da674c3eb07ce27e411e892298070fac1f3899d047a243a49cc3eb07ce173a363c3eb07ce279411e89188d6b006c85944ff89fe24e41f583e713e608f42eb8313063e428c60195a307b2267a27fd51f0d6a1b1cad384fe8e2b088413044ffaa3e33a435a86c728ee24e430589eb13f6267c1a4871519e213fa38acc61087610b431889ff04421c7ca53826114060c7c38a44ff8c522d1421684fea8ef51e44fd46c7a1460d344cf46b5aa3e3184ad486a7215e51dc85195a50d6a1b1cad589eb123a18a42f189ff13621cbc26a89dcab57177448e55a9aa3e568cad3c5d913f5568ead189faab4b0d4485155a38776182c63083e90d5e1c9c9f589eb140618a435486c5168a33c4a0255a18d521b148a3559f934217644cd559b940a0dec4ba558b86f625baac4d0352adb0dec4b3503593de176c4da4a95a06a2a544d650358bb640d2aaac1cf00b903c64b789bd1172272c19880f0aa9f029c74340f1814e03c2aa5cd9504f23612a9fc9b3136a1c7c4db551f9272192a9c2caf9129933de1f38fb30b963ea249cc02119ee24e416792509273547c67b93850c4218941f383eb0b9e3184a8c953f288e24e42f0954aa88f511c490554b940a0dfc4d0553f80420b44928551f99ee4e14310862507ce0fac2e780212a3e4942a9bc4d7009954661f580212a31547e63083eb00420b3c16894372a3318d434585c0a70b33dc1f383eb0b9e318421d80212a322794a8f81f7266e09bc1399385059e0b444fc891b133a1ca439385e913b227d426a89aeaa3f0b5c16a8627133a246ca1b89f70bd21cbc4d784d513b1546621d842d2a320a1c319551999ee318421d80210c4e09bc16782d1267e535448c899b13e217842f1872913da26b426a89d6a9ab006c2ed85d90bba244448f94c589b6013281ac5d9136533de15a82ed085a0a1c5a28ce909ff10cc27f4ce987ce0fac2e78ce9206a33daa61c021215e52eea468226a8ff27ec4f994798bc22472363c42d07d60fa4a5885c10d8d428e21d842d21464394345862aa8ef0c3c32e90e4a86f50dc4fb4939927e24e42f08906a8cb172c5e95447921e1cb448f543793ea1cb44ce542ba55e4122a0fc99313661cb44da53eb93fe27ec396899ea7634ec44ee53bd850e18c29d8c9ff0e5627ea9d6c96d0e5225ea9d2c57513314e5e501872313fd3ac600d804e9cb310e421994650ab9318672c8c611b023ac2833c6950455351600d84331a8936067a48d43007621640408d809e9301f46c04eb19b8e3966216805f050a3ac48338c611eb63d2442c800300f639629b6d2c507b94d8634d8304a69b25949a4c36f12f93d267f88eb19e923ac29a3d34706ca0da44a15347925a0dcc4d15329a56a24b41b58964a56b0d941b18928a01b22bc1b288a69f432a141ff4f49a0ce0ad463080811e92000c773c07f1da131866308ee71b6131866308859085a4afc1f38dbd1f42110c6308859003642cc01d825b1a86364c01692131bb13e866e38ee798c23ac642c842d257d3a4e29a84b4993f515c19f80d121853186216801b08660f9c6308ff11fce36c4209807f210e329c02e90831c863fe478281371d6201cc98f808b02da3ffc94c93bd237131861f3801b216610b4773824b003610cc1f38443082a01fc64f8c631b7a31846a18073184e0624a8d8e93005216cc42985cb1bb1327e15a842d210e329c8418c9f26513b9e6e3900d210e329c02e90830822408478a813729aa3b02749c42d1b26421c653805d21063e847738137256a3a4a994cdf11cc24adc70252bb8b56145295bc13f29a94ad60138406a5431a442de50d191a225f41ba89a2950b034419f90d10d61086e6df8d790436020401d8d9a94f72a141b1837b14f54a7e9a380eca52f53141395159830e4562943c4812571145e2b88516a4b314a4060852e85df12642278493286e4ae204dc2ef0136501292bc3130602502291dc02d2911446e5098dc11b7e3544273856709124faa852c4592aa9334e2248cd296b32d640a481451aa54156224936523a913e687084f89ee30cdc85283c69947170414885bc986f224ca164be38c4e1d1c37b4bd388c2446a5e5c34f19452f1636286890e6a1bca5e1c53b11224264a1e830b272d2ebe292920c974b0d2416c90f096ff01fc02680331a5d2d666a3814b1af12ce636486f895f3257c396895c903f097402a9055068a089a247c0351ee103c623c80f1103e123a569c1c501e52a3e33a872b0d61) (q (ReplayFast.packedGroup 6 0x81407895b1097230845b784ff18c20084115822d1042193439883eb07ce08f429195f32ba920863e580f1004208b411582052b6212e46108c61087610b441085230a4a57c44ef86c52bea4e1c16a95a5265a570a410c0f10f9600841158205045a2dbc27f8c610c9b19349f547cb840a56c425c8c2116de13fc630869d0f96511c410872d127250dc4a185dd13d9250e1f5940e9043318410284ff184212e4ad8869d0f9603c481a8943050656923e5c4ff18c208145b78c21097256c434e93eb00ce03c4111821f2a9e1cb44f68613127d081607884ff00420814324d54d098f0fac4104205ab62318421d83eb00420fa412584c72bd64e5c10294950d1e56d2102c4c72b62092caf580f1040a579c3e544c781e256c425c8c61087210b48e590af0d72081434682d50a521634ad24205804252ec11640f181e250a407895b1097230845b784ff18c210ec01082050e5a1c9c34e84c70c92282234ec69d18c1081607895b10972308427f8c61040a1a762918695217e57c2102cc6109fe2dbcad880f10972308405d868527d6019c502940b1932056c30995a505aa24fa078cb6f09fe3184ad3820527d6019c07886d9140903c6ad380f10b4a081461084b918c256c4a3c85210d3a0fac1f4872d0e4e25dc504909f06c6263a102d5a72b6212e46108c610a460814afcc9dd2beb1cc44fd420598c256c4ad38c210972148c29280f109fe57d439889752bf2081410395ef127e0b5414b815d2b4957e6af8842d07860d8c78f898d265a410aafac9df2bea179c48b55f7876609d2afac3eb07ce08f4af9c5d913b157c6af889e30e4e277aaf8c7310e52281aaf7c9170e62247aaf6c9170e52248aaf5d0db123957a6501872913b9569ead38689184212e429195b109fe3184af486690de557a634486a7228e2f1436493ad06c62614af2c7291321569e07885a52b4e57a4adc95e5097157a625c8439085a133c26a8528ab4f56c427f8c612b4e579e1bd8972abcb10e421686b90d1a14a4af0c4d52bbb136475840f1ab6212e461084ff18c22eac0784c9987c227bc39689ec97570fac2918c99175657564eb873113d9326664c89d70e522f144f840f1ab6212e46108c612baa27bc4b7872d0e5e1a044f689d70a4212fc26c80f0abab13fc1f055b189fe56c41f08b6f07d60f9caea95dd13465784487823d2396578eacf899cabc32dbc4cd8b6f2bc2179c4d055e1ab622dbcaee89a3184212e429189992bc2259410295d509fe10ec01086890de61b244be932904ea0b2c14b8f6f02ba3c7c0408f80abc32dbc27f8c610d2a50a437989a10d8a577e39289a4abbb13fcaea80670db23182aedc3b71f95575e2f3890eab6331845b795b1134613fcad395d596de267aad8d5b116de266c01095d51342436caa655d596de24e42ec899cab6313fc1f592a116de13fc63083eb2b6220849f555b196de13fc63089a32b4f1b6403344b989722dbcaea95d91345193616a864c8973318427f8a570971154664c893d13d650a430995d712e512e6aec84b90aa230824a1d5b113c2076c4a188c0aa9f31845028727141210ec0108648a06b13fc1f580210452503c113455198c228143938a09087600842a886498c9209ba57cc6990b85192621d8021270e1b34139455198c228143938a092b6227845b793eb003610cc2a882d50c920edc11d93cf00e60aca324cc6116de4fac2a882d52b62278400d843315f219240e8807512060af4ad3464985aa5694630455198c228143938a092b6227845b793eb09fe250c46081db1642192457c8f7912060ee406a85510351192616586489643006c21993cf00e5250e0738684898f4fac05d84c70d0b006c02644c7885a4dfc16a82972106569225ccc212bb2250c3e594290f9625dc25c86b909fe32644f7801f0d1a271426388c1206a558405385ad1d59131e1f583e709b608f44da85db13ed12e64bb84ff193227bc3428921040a3e0c25c8c61087210cc26c89e1098e159c2ba8f851e3e07342ac44b987d2230481a84b90d1a126c4e9809f01a22c8281ac8c1003e2714ab0954e99330facaed47cb89fe0fac3e588218d1616f23e5c1fd004227bc857897704561a1481a89e10996271426c88c105f21f2c41084bf1932274a81acc6107d60f9c39489ff14121ae411e82d50cae1a344fb927112be577426d9034abbb27144bb801f1182031c05382bd1d29250e0108943298642bc1164943a852250aaedc68b0b85250eaec894306ee25daaecc4ff0ded575e0338f87040e24f2ae9c0c518d5308661095d2abab13fc52b8c609ef306dc0348f7898432dbc4688c610872007caea8c2111c21cc439388d911ca237c35490470d8a2a84097914720861a54aeb4c2196de2344aea84ff18c2308446c8729178a2392610cb6f11a2575434486a7003e147c26c80c50b1a30848a38c6b0d92575e4668363119d57566308439085a14bc47185310e5a132c47055d389fe318437b8a5711c557464fd8a030e3e27faae7c72513f5419e010869120cd57360a9815507b650b41d3819cab9710b402e55c9875209baae3c42d144a017aae2c0cf1929570e8218274ab83154485355bf8876008413955bdab5641ce521858d20e556ae00f80c3099a03225b7c43b00422dbcad595bb85ae0b4413755ab89fe19345b7cb6f2b760b4c1f583e72b56) (ReplayFast.packedGroup 6 0x132c1c084d9206a25bc26a84cb137a22e419889ad097e272c1cc86c706db0fec61643358d7a318439086a101e219f41b684db09aa133c45b84c3215e26ec4e4833512d90db663087210612006c1b695dd1376134c34685958cb2014a1ccc01b22110db635e8c610e421a8407883ed06da26aa1c0c6a7087610e400f84d90d1e451c36883a72686574a1b6c0f107da19f426c90af097e22c44b389a9066b11e417285b30b4e1dc417c43098dfa01e40788c611982132c4cf8995038f40d426a899b07da264a03cc0f118c20eec03c86fd0e463304aa6939709aa132c81a89b5138a0fb44f740798776071c03c8309066a40ea11ac235046650dc1019384866b2814630941f07d60f9c11e85df286d0c2603c81c7140a0ce434f8c6128f20eec504893909ae12f426494371182274c4e280d108f2070c07987912132129443885350b9a429c4c782e7072a1f3a0e3c079038e40d44ff41c780f203c463089ef038e0c241b641c780f227bc07881c713c20c2626a89b507da132c4e241c780f2282449c89f70d4642bc4bb82e5065e067c4da84cf138a0cd435c84c309b6195c4e988c124e203440e3895f06120e5c11b9052866b27bc2ee8920833f27bc078840d07da271434686b92b7101e6630872f0de201e40cf95b306da4e1c32b86b90f95067e03c86f101e2132c0cf84d5040641cc25f83b7270e4f3c38c86570d761b3429a84d90d720e045b783990b2a244c4df88b313720cd44c0459587da24644f288b91396261c19ac335046a03441fd82e722290e0648889a7135a22c44d4897f135e0cd411a867f01a21a9423c82e7072a16520cfcc6107d60fa4345903507024e5a03cc6f118c203c403c819f09964f3c9cb84d5206a41ce4db89f107da271a03cc6f100f2067a3e5c7cb13ae40d681a95188f97245c49c85dd13b1067e630872f215e0dec4b640798de203c41f3819f09aa01e413b951903ee42bcac58613235655b20cfc6f118c20fac1f49397099627040cf89eb0d160e0684f83691315067e07883ed09aa26c203cc3810de203c4010801b003e135403c88c911a640d40cf83ed0996235203cc6f109aa1f2c03c50358c4a131a03cc01b1486014400d843300f20eec078948d09962dbc7bc895707da25425b7c8f907da23d2521c01b086601e41dd894f1ef223ca3e5c6f109aa006c0ed804e8e5b0fac1f389af047a2442378cc610e5a55341b492cb131913fe1b4898c897327ac1f689c0834f0fa434d849a82772704054897281e3318427f8b6f01e204dc09d81a709721bc45219035198241cc9cb80670f96282436b8ea9099608123e5cc61148641cc07884b90e461f2a839c0f1026e04ec52186f1206a12e45b784ff18c2268c4b2899f00ce1b5c75480a3015222bc2698994998356cc4d289a30e422662644d5e9133d290e09d86890de203c409b84ff087210b400f86f30d9204cc02e88219a9a04fc6b046f1897204ec0788137003e513406441a796de069c41089a3027603c409b84ff18c240d452b41a7827603c409b84ff087210b434486c52b421bc41748319154233040d3857f191214ac26990729043290c410507392e6028c45e5035887210b429784cb0a61290e1c080f0904303c425c87cb86f225da25cd0af02750db64ff872f13b904ee07887cb10424414410836d148604ec25c82e918431a54ad04a4390423184396801f01e204dc21c87cb02662dbc27f947912724f44a1b85d913de250cade482181e204dc3e58b6f21a22dbc4d0836d0c9a568434a8820827703c409b801f027640d21b6c01f01e204dc21c87cb02662dbc63090bf1342269438f89a327a241cc1b68c2114850db65b790bf20e625944d08c61134a1c7c4d1841f01e204dc00f851f01920db2839cc6116de42fc9e889a1134a1c7c4d1813b20e54f46a5d80f0a17f318407887cb217e03c43e5910586ce26323e5c0f1026e2dbc27f8c61003e547c20f87cb2a9a1b2488293d1019212e41bc89748f9731845b7951f083e03c409b84ff003e26844d2871f13461b2488293d112ca03243e5441fabe2107aa8fcb6f18c20fac1f4909f2b365694a3c89a12a3e268aad2c0f1026e13fc21c842d0d2614ac37b559b81e204dc821954f8872007c09995c1025d5536ad6872d0e4e2822a5dc1372b9541ce5b78c6105d21a54ad089a50e4a266400f80f1026e10e427f9105026641ca09dc4ff220a03c45b78c610dee0ba434a95a1003e04dc21c81332976269439289990a3e031409b842d00ba03fc6b9813b1ac152ee17486952b4242fe3938367132120860788137003e208481ac0c90932308264cc6a90d8a2a848a34c2181e204dc00f80c90d262dbc27f8c610de256ac36295f12bbe2662410cb6f09fe12e44b287cb8dee0db66308b6f01e2193409b842d06da269439289990a3e2654054805d1a991936550899e86db1b143548137087210b400f91470d2614ac823812f06da410c4be44b998c20fac1f487310e4e12e4349849b0a3e57c44ee86a90d8a2a8487044b9abb203c409b8c61087210b429584b907860de41b38e7712f6258c2c190a6897304dc21c801f040a411c097904306ce258c0548980840b271c054897a81e31f2c10295b109fe0fac25c85bd0d22566c27f8c61040a2dbc25c83eb0b7a1a44ad880f10e5a553c1108939288e1784a1b44b98f96)))) (q (q (ReplayFast.packedGroup 6 0x17ae273918e8b4f009c6eb459d80524eaa2cac44926b91586226936a8a0f113483c44ed889a444a266c431259d12fe355936687431054648439d8b3a561a1ccc28323750e2623284ec846b105468b423187ca4472100d2fd23a507de13c934e833f0fac1f3823c81a708c463080d303ee2abc0cf8a1b040107de0fb84d704030804118819f07ba006c11a4201826a280c118819f075a0f6c069903d046107de06981f713f607dc118819f026a280c1d6807913620f6c2f595a283ef034c118819f026a31841f583e720762e9411e8a072a7e177c4fc40d381a61354aee80d384620d340cf813501a60e2450140d38462067c09a8c61087210b4219801f040207dc178839913c6034c26d84cf1186130c29489c7018e029c2ab850b1cfa15bc761439980362e94028801b298907de118834d033e40d409a80f1085a00841ce839921e20b5c0fb822900be42bc8bd896e873304d41cc439d974a0e66857897a840308c40cf801b081a08041cc8ba500a10e6681a8aa10d4e08c40cf813501e210ec21c907312f61a347698a5284031034118834d033e40d409a80f1040212041cc4201881a08c41a6819f206a04d4078820109a60e668398389875a0f6a100c231033e04d41c482f1081a40d41a680f100420f9c346907321e22e9416b822b122608041704389881a08c400d8594838f132c4ca81c701e10dd60bd8504846301e41188965269201e409a92cb134908c6857807918c204d44d282310d3224e4acf943684631aa41749147134224e4a1b959f294e088c2f09446833f067c8578079033e08c44cf8381035a0dd21c0d035133603c4269899507da136c4c9437592ca267c81a899b01e222bc1ba899507da264c26189970b6648021bad03513361a3426786b9132617a44874231833e04d421c842d0462132c0ee853103ba007c0ef80c5085a017421c81d7025e1a9c00d87cd11ca0eb487e84bf056a0394176923c8463067c09a823106320eb41d3833513221a3c1b7897a846308c40cf834d07b108c6118813506da280c1e4819f069a006c00f8d010e320dd4a0d90a086eb10e421982e78316516a118c13506da4b2c501419f833e318411893b12ba20774aa7904311be0dd44c5423184620db40cf423585b201320cfc0792b5201e40cf8c610e5626641c088af071225f49f58231035a23c41738235121e0b549a342e7873a033c173833f0d3e0c343b78398871304d403c83a113490e06630819f0e5601e44cc8135134a076caa79043071108c6630819f0e5604d403c8381134a266411883a18b0e429a118c079070256a403c838112fa0b9c630819f0e56266434f81ad11e20e741c481db115e0cfc067836f268e25941cc87910f9e08c411a890f0686196a1ccc33f01e50e2603c90d0870331840cf872b003610cc1c0838907322abc46c83ad039e01ccaa9907705650e660ee864b11bd0e2609a8439003e0e240eb81dd025e410c472438998c24b2c557438198c2067c3958135073212e41c0838712d90e0634f81d703be0e8413281df0d3e075c1d083810712251a25cc3a721950e8609b801f087204bc21d802104de0e9c86583d923ce410c196892312f62414461896104660aec17280cf00d20e847da4399826a0dd44c883ad21960e1c4b14381875a141c0ef801b056608ec026419f826a01e44d08a07075a067c1a083d900f226840cf834105d204d450383ad0d5231841cc81dd03b20e049d8439980f2268409a8a0718c223841b693b12a9e410c1ba898c833f01e44d08c6112ea067c25c81dd27620b5c1c2893e833f318403c89a1026a281c4ba84cd2762006c0cf90d900990c2634b8632833f01e44d08135140e0eb489c413580f2318437e819f155e574409a871f13420c244ba8399099b077425cc38711c10e661ee836d88760084add4309833e01e463081350e3e268437e95d1155e10ec01083410612291c769827486130d04630871f087600840ee88e106ea26341d395bb07b104d6630819f0dfa2abc03c8439085a007c4d1830906da135c09a81d703ba0174097853111c603143e6413598c2067c37e95d1155e01e44d18135087600841cc934321da0e9c16b8272873331840cf86fd00f2268c09a8341155e0db41848439085a10cc2988593097a50b42b0438185b247b21b6c309138a01e44d18135068231840cf86fd2ba22a8455780f12a7e0fb44f78699066a4d0c1b681df07b50db600d801f018a50c402943098dfa31840cf8309155d0cd621d843906460e9c5294135833e318437e8aaf026a2714184c4c90493006c266804e826b0c244bb8079134631840cf86fd2ba22abc19a813504910cd618489f7033e28142f08920849301e44d18c61033e1bf4ae88aaf06920b6413081fd07ba06b40eb81df120657144604135826a0b643254135863e0c4c010801b04920b4409a804c8613067c5028c610dfa2abc1f5801b07ce08f449085eb2a6e26d20cfc6fd18c20c240cf833506da132c174838086db31840cf83350996270407883e712e612fc26a84d9139e26c445e84b9066242a41b689f2866b27fc39089dc833f1bf46308439085a10cc00f8335033e136c26a84cf1182130c4f090af138a14a44e9855712ee031c29d80d1014e0cc44388ec3105615d4abb419fa06a0cd40cf89b4866b40d455083090dfa3184390833513ae) (q (ReplayFast.packedGroup 6 0x21f444288910ede2b4c63780cd06162734749870880ef012c069875506121af438e80bb09fe0be403b85c911fe2c844ae42f98096034c3aa88bf038a0d2418486bd0176225c3ca80ed013e0be434686730d020c0c4ba42f9912e1e54076809f017610ec21681fd05f225d4a18821f13da017c49f86330c264e7a17cc8970f2a22543e382f90662270c63784b713a11a3602580d30eaa22fc44b879501da027c44a886b06921c74323860b0dc2142c17e89c312ea12dc1988c6f13a113fe34681c509fd1a36069871d07d61a3444b88810086176445588b904461a642e0468d8d7a034c38e8077114a172459088a88b9318e438344ff8d7a034c38e83e907ce0cfc547887d110a22443b78ad318de03341858709268214d431c84b512a60e5e11d94828613034c38e824b07d20f9c18487550eb21d0c50389e319d20e5c27f804b11860cfc54788850ede211c5698c6f019a275425b84b5138e14d4285857889ff177c4db4397849633a40e2839711850c2606983eb07ce08f4125830909fe1cf43a08bd10096172460189a10bbe264a2e4c1c913b2277c2ef89aa89ff092c4d28ce90392070c4f188c30ea6281c1cbc5df009626da184c30901a602ec1cb89a509fe1a345e189a501a62a842e4837f128d2f0e1258ce907ce3cbc2e58f388d1b0f9c550824b19d2269416089470b923b4403f8f4b0b963d622e4c43b08720fac1f485910ebe099435386b32ab513fe1258ce90036258415e84ff136e013c67b84150b9113fe4b080d30e3a012c4618337174a47d450387ed09861e5463789d4872f034c38e873d0e821a3427f804b072e268445789990cea0cfc35888850ede31bc0da89970aa623c21cbc0d30e3a2e944ef895d117e0af41cb8337078e1fb43ca8c6f036a27442a988fe974b034c38e83390cea1ac444288870ede1fc48fa88a901da0dfc1bd809f124a4dfc4a444ff8d1a034c3a0873d07d60f9c11e80bb0036013c069871d09fe2e944fa899d12b2276419c91f5218e2a3a5d2cba50bbe26825d2c5df13be257423a82bd0b93043479844ff81a61c744c9894f13660af41cb83390cea0f1ca2987ec8613034c55080bb003610cc03a807317860c2427f85c90d522f2c02745c98866006c039807504960f9c67489b72702013c12e8bcb242e275486e83fb195113fe12584ff134a33a44db81c913c61d4c2ef8a0689ff10cc00d807300ea2a84354874117962f42184c0bb178610cc00d8075047601cc069804b0b921cf43a0855309c2191c184912d04c20cb427f8bd1174a265c1b4898297a32f440e181c513312f4645781c9116d2e9663788af06d222b227fc0d30e3a1e64443945109fe2682184c43b085a0fac1f4909f04ca0c222e4c04b01a61c744d288c303860cdc2e48753097a281c4ea867f8cea2e922e4c9a50866006c03a804b11860cdc0e1824b19d21a8c11d8c2701a62a8421c842d07d60fa41f3875f13c61a9c1a884cf0d66130c912832b0a52271c33889d5019a19fc28584790d762b4c6578f4d0f2217243b94bc38866006c03a807301a61c74550824b06921d543ac8743242e278c6748a0713aa19d42ef89b70096230c19f81c5174b03445e84b65885a0174466821f052d2c8611d934a960f3eac2da8fc6951b431c1e349b19c4e103c715455380f20fa41f380e1096a16142a9498f9c3a01fc7c542d380fa386205dc2d301761a2e16a843b00424dba03cc07901a6268a2a8c0d3026a2822169c55107ce0fac05d823d087610b44f982d313f6176c31589eb0b5616cc12d8f8f0b9644622edc43b085a0fac4c7868b04422a32169c9ff07ce0fac05d823d13e610ec21685d913d6096c169455187ce0fac05d823d087610b412d89ff13e615444fd85d913d60b4e1f085c10c621a64169897306f6267a2a8c3e707d602ec11e89f313fe096c00f898f13d6176c4d8804b099e15441699561133e316caf34551887610b4315855113fd2a3631885bc94a70b4c9054a4dab6e24f250dc01b298a0142488c01b149a1a122f1c0d51cd117761bd836912c502ee4888439085a006c2ee85e300a2013426b84d121be245c489850b143641bc02e805f01760b5c2f4c90b06f6243a2f1c5dd123903de07b80448bbb10ec21680210bba178c2f48229044e18c44a149a78dbe36a22f4c5e30bba00ec148842d20de2444069801b0bd2286c36f89a68bd310e421683eb0042162c2f4852f210a08ac92c942518d61d922f1c42d0bba41bc48880d307d6190c2f18943210a52c46a285e9135a1b7c50dc01b2166086a4d6c01b134f2c1c8598d7c8bd310e4216914a8bc747442eec91101a60fac00d83e70bba17a432185cf07c227942f085e313da53144d645e98bba24e44f5898f28fd17762f385dd0bd20fac00d83e70b9e26bca6289f492230fac1f38921122227bc2ee85cf13ed24464888a05087610b41f5868b134e328c2de92ad2985269e4888a05131f1a2c1f585c09223248449c85e113ed22c6830935a8ac3052c2b0482b8052527219ac3ad066920a62b18c888f9f1d0459047cb8e422f0a3b8c44d1d991cbe54682ec807b0abc01e472b8d365152391c37f16c91bc65508c9a80ef1c8403b46cd839e528a35cc44b29c109662bf825884271d4410946978d1220a2347c3ad212d034e36980d28d1b0b3caed467d8282506232cc05922bd) (ReplayFast.packedGroup 6 0x237c29795952a2505f603b80bb069227cc1a782370866006c03a83e702fa172c714417d8a6a10cc00d807501020a6c768955308e6061c47e8ed10872007c089812f228605f40ec8c170f4e4f2c45e434f8866006c03a83e7069e172c722434f8876008403488fd04ea11cc0c383d6861710b41858fc91cae01ec0348f591b8a555447e430b885a11d41858e331c8202047688d4100ba421c0a790831cbe380c95b8dee861710b403f807d00d23ce447e95551b4106d604e80d3036a087e21d8021245a09d20dac077026a01dc35482ed07d60fa438686710b0a4ed209ac95b057a267a04ec9ff00ef01dc04e83b100ee06d44e98135069e28141f583e7047a27dc19f839700f2268c38e81c3043e14d4185421f81a2087c4af83b708760fac010871b245a195c13993c30bb227ba10fc1c3067e1a8c11b82bd23ea17143f686511102087a1cbd0d902690d3e39e834e826b01dc0da89d3013a2a841f583e9141204d438e839713460e6c23c8a050d4e135426784db0d6627844e288c10ce214ec06886bb10e231b438444799346282409a871d0d5e0ce43af84c909ae2714460945701a2070c861439780ee282409a81b513a602743ac875513c228141cb83b1809623021cbc53b026a1c740e2833f061731bc06887910f32426444384a30c9e087a0dac09d00ee02ec26284c3097a12dc4608a0513c227140e2833f061625dc1a18397155e3184a2b875f110a1dbc0da80ed1206029484488e2872f01dc04e84c51182130c502833f096e271425e89e1069e1c743a194570aa62214a1c8902869f436403c430b940a0cfc4f080a701da1e6444393d3288a2abc86c89a2813b01dc4da83eb07ce08f44fb8aa101760d3c4f08475013a0f9c67d830a869f01dc4da83eb07ce08f44fb801b009e13642ef8a04861326644aa8f7911ed0c0e19990b9008503861f483e701c212d217cca070a76277a10fc33f0d610756340867512e901de06983eb07ce08f455080bb087610e41f4843306121bf403b81d500960be418181ad0b221d7c0f481eb06a2133c35984c30ce2155c36883b1024a11e4066832504c207f4069871d069e22d44cb89b9066e0e6c64a896b24da087c1e382c112650d3e1a783972866225c3ca882710e222cc19b8c6e88f3006c21990a1035608ec03a439781a61c744cc89950a161f2c420857886070f9c0ea804b00ee0c2406983eb047a02ec1818753097a13242c58397094a11e44cb44a5838606fc0db88a51146191c9248369166e22b223cc0d30e3a092c60189a1115e265433a8a85013e029c4b294312b3d0e5e069871d072e11e44d088af193e265223cc5c908f222fc1b48ba5094a22b22e4c0d30e3a270c45983390cfd129623c837f04ca229a23cc4790736034c38e833701a231bc3c88799112242644439341094a515c2e589f4872f27444cb8ba506fe0da4499826513050c0e17c83e703aa012c03b83090dfa034c1f5823d154202ec21d8439085a0fa4219875f17a20d4426786b3098614a433885570da20c0c1a789cd1392265c4dc8a670a160af41fe8f411e9a254c00185cb21f241f46bf434f97a21af4069871d0a7626644ec88b707360cdc63787910ede22443f785c9078e2554160826512690c0e00d843315363d0c03a80031af641f487c42f980ee0c2437e80d301760c5c19386a704c21d7c2c8842d27be09c20eac07706121bf406983eb07ce08f412580bb087210b400d801f069e0c5c19386a704c21d7c02783030442017c13881d52276163c0ed8d2105f10d3e55083eb07ce08f41848077049602ec00d8433072e1cb41a786390c8e253c11d8eb11796416c03984ff8566129e1d7912c869f006c027807701762a841f583e7047a0e5c4c9842d003610cc1a784a709fe01d44a78e331f9201a403e88f31e7236840e6805c89ff0d3c87c837b12ce087c1bf892e894f092c39682c1057a24bc4a790f90442087cac443978036013c1858411082602747d5810d133a3cfc0db82bd11f62f2c4ac430b80360f9c0278433061610540868fb71e9601ec9f98e4486170f9c7ef8fa90102043479e409d8822104c2e58fee80ef01dc00d80bb009e034c3aa83eb07ce08f4550824b0c8e027482d907d021a09c418192af0b760cd204ec07706920c7c04e4303952a1b1c4d785e513e90be647088dd0bbe234a04ec0bb0036027402741a7885a46a402e407787ce012c06987590eaa0d241f5823d154202ec00d843300ee01d40398c270476485c27082f9034e27d418188ba834f02ec1a480d30eaa1d64025801b086601dc6138aa100ea01cc90b84e105f20c2438e830b117e274429d80d1034e224484c83970e09069e0e2879110822b4c07685790662027c28181a712e90c2e05d834901a61d543ac804b003610cc03b8c27154201d4039921721f2138417c830904761c7418188b50a760c2c43e80430bb222ac11188b886171af4069871d11224264384870506160e5e2e584a68607034c3ac8aa10872071419f8a8f110a1dbc56980ed019a027c19586552112296217cc0d30e3a277c45b89c90cea0cfc35888850ede31bc0d683d680ef0f9c02580d30eb21d5418486bd0e3a0fac11e80bb00ee27644ef88b70cea0cfc358887d112217241cb895480ef0f9c02580d30eaa0c2435e871d07d608f41f4807713ea22ec0e2833f151e))) (q (ReplayFast.packedGroup 6 0x1c944e1831fa396286a09dc3e90a4a126a07bc0770e9e10ec010814d02b6142a04ec09d0496006c09d807701ee523c02640f780ee04ec8678481003e03dc062413b88f2120403b842d003e0c7c02e955f019204ec1d483df16b21d3c21d8021119a029c451834b148e432413743df875204ec240801f063e0324216805d00ee1d3c1ef8a548a17432499b43a9813a092c35a413b8902007c18f80c908f2557c216805d11be04ec4ee850d1aa50c7e18f80770e9e1d2c04e824b06310c7e297801f063e0ea41a581d9287e0f6cae383a716050ea604e824b0d090c7e04e824b003601341a581d9287e0f6c1d68e59075a0ea418f8433003601cc23c83eb07ce256c47e8a0313ba06e42eb850b1ece187a297c01f22d911e604e824b12210e4e1258a1a813b02741c9871d0876008452984788a1718e44f94479869242b21c9c07707261a3c491439380ee02741c98911122d0f7e00d843300ea0b441ee43938e4a1a5c48f43878b9214fc473409d80ee31843a7874b07d60f9c2e7809d07aa0f2c18c91a504b60d3c5a292a086330f9c1f585cf28fd027603b8c610e9e1d2c04e83e707d6173c63081d5869e01dc1f586910b7a09742e086290dc62e0c05dced70176069e9e38c32817710ec010843326b2484204ec3e707d601dc3a785cf0e960fa4a3f834f06921a442de825d0b821b8c138940506320f5a03cc3490d0901de21c842d003602ec03b809d00a2013403c871d034e135c268914b09b6043407e84c50b0a075448a8917123e244c2858613122e243c49c81c912363ccc23c82c10c4a241a0eac0770036014402684db09a224e40ea89c30bc226fa0eac07700360134028807903aa24e408684d1087210b48a581a701760e1c2ee850b067a17844ce438783aa01dc00d804d021a014426d84d100f210e4216914b09ae069c05d89df1342142c19ec2c30bb5075603b801b009a014426280fd0222043426d84d7034e01e438e809d017610b43a1804503aa0e4c19e89d1140e14bc1d2805d211223fa19ec4390866155c19e86b110fa0f7c1c3896b0f9625ea1efc9c913c60e94a7588f6870f0e1c1b785e913060f7c46b45e9a13251643e58905132223940929012872701dc00d804d00a2135c2628079013a1d0c07e80450222043426d84d1034e1c7405d89bb1372270c4e389690a76010c43e8891287a0e4c1eb458580ee16142f489188c271d0c022892312161f2c43e80428bd301dc49c85dfa9aa246a2c2c9390b09177603b801b009a014426b89390bc227622edc1c91e65161603b801b00a2013426d85518aa2179ca6a89f48aa327b42f089e48a5f01dc00d804d00a2135c21c8433098a155c26d84d100f210b48a581a713be274428582f91b91074e4fa94d513d9069e03b801b009a014426b80770036013408689e1034e268c0e4807712420b0c03c801b009a014405d8439085a3cb4268914b020e271479984891ce9069e03b801b009a02ec1a581a707ae278403c809d0e8628242c28077124202ec21c801b08660ea461383ab12be157448182bb00d238ba0d3c9e100f202743a18a090b0a01dc00d804d017610e42168433003e074c1e681d90aba04bc0d388e30a5e45f203cc0770036013404e80bb00f215441a5810d21e111e648f85d91232250c23c45c98a6a14ec07089148b8b127c3b945858a6a14fc29d890301c2274a2a9c0811dcd0e5e1128396896f14b47d844a5800638ca0efc1df20b10cd60018d9481a73dbc76c8f751de23a1204ec09d01a627fa04ec09d00ee0cd4a3f809d07d60f9c2eb831f00ee02ec00d80512166454c26b876488f317a449043b792ba26847bc88fe866b01dc342425d87d6170483e85bc82fb2474161899e813b286c03bc07702fa027412e833512e60dbc1d8c26513150d4611e821e866b097404e8077127a0e144b9425d80ee097419a8350872f0fac57c435188760fac52682230d32293a19ac34302fa08ec05d865a84bb027403b843b085a0e5c315833502fa034c318847904ba529c132835107d60fa417491c8872f09740be823b0176098419a825d013a05f405d842d06860d44132805f061624b41bd892886a317749a6433584ba05f411d80bb24fd0c2e9ce8d9e84bb05f411d8077017610ec216830b0442017c318825d06920e5c9cf425d885a01dc21d830b044218c402f809d01a605f411d80bb08f24e7c12e8334861701dc04e80d3076211e421d842d0c5605f411d80bb076e12941a883350615129606983eb07ce1d7481f834e88f31a9c354875c876f10b4010805f045a4e7c1a18334876310ec03b842d0c5605f411d80bb0692520c1cbc00319e60cd6687801b086601cc001885f1f6220347f6430b85124e7a10fc33513e5067e1f58aa682fb01dc0be8a0300ee05f421d819f043e176c1858135085a18ac05d895b13e627ac31c8fb30b563f6a185c5510eae280c4ad8433003601d405d89f313ba18e4185421f82fa154403b819f0eba087c1a7c9f313f60cd62ec89ea846f01f479c421f80ee27fc0be80770eb602ec10f8319066a0e9c34c898b06de25ca10fc3490b220f5a0bec17d004210ecafb417d82fa087a0dac07b1aed05f603b809d01a606d43a2873f0e1a256c0cf8077069210cc00d8075017627cc4fd89dd06160d3c0be807f00d223f405d8439085a0f5c844818700ba) (q (ReplayFast.packedGroup 6 0x2f440f580a50e3a02a433986930d221a2434a92770dd22d6445188d511b6238446680a71cee3a042da83028153067c03c809d17a207ac65580772b42029438e843907d60fa400f80a911a2228c47283370736081476b867116721aec09988cf0a0a0d3410f853527fa226444d88470fe215ec1e3836506c62dfc5b288c8843f141403c88d1066e0fa41f380e1096a2314066853f043d0d3619b88e5087210cc2ab88d701a214ec10fcc871e86324c95b8f5c840b10e421986ad223e32c429d88d68153029403c809d17a207ac65580772a660fac1f480a8833f029403c809d17a207ac655807707d60fa446c95330153067c33840a580f202745e881eb195601dc63080a5133202a419e95a12bd2472c48b82c31ae102a646c807903d6007c93b8b58814b318403c809d03d62f4403b801f014a0db406282050d121a54054841e840b1ca46558077043e568463588e5138e08141a6436d814a318404e807707d2007c349849b043e42bc06140a598c201e404e81eb17a201dc1f4801f06da029424d80c305d256841b8d0af083d029645788d1003e03144ca850d014a39f21b6c07911a201dc00f86930d2a49dc5058995069b143473e40a9803e0324afa8731267e270c470897512ba143405482bd1d350cf603c8077083e568455089dc85b301e403b8c6105b2107c32695a085b3318403c8077070220a4ad0810d1955087e03c80772bea326420f41df8d4e1aa420f409d821a027400f807708721404a5c83eb07d2077c13886710d261a54064821396b2237a0efc01f0872027409994b900ee01e421d802103be318437b90c92af209bc99f841e83bf007c21c809d026601e403b871d0e8e041c0888b591cda234446c88e1119a072419c8043110e1fc48fa83771196099446441d98006369a0eac9970a7626920e0c2c3058206f47ee89330a76251a0dec3871245033e03b912d0df10276086809d0096103403c917311a2236446382c303920cf47968505256e041c73a409d80f2008400d8433003e04348b988d111b202fc13881c908ea32ac79882bd036a232c9f88ed080f310ec01090ab019e01dc00d80790ea2077c87b83d880f3033c00d90e9019e027403b81bd137601e44e381c103b20f620e0c3d3069a318439289c280f301e40de955f013a2354067807700361cec38b83d9227a4c7c0c381d51bfd06f600d8433037a070442481bd038201dc03c81d5003e030c0f192650306545c896849903120ba4219801b00ea01dc3f4865f22f1075600f918a838301dc06780790876008400d801f01fe030c0268fdd1f9609ba0dec0770d26033c03c843907d60fa400d83e709360434026804f0692133c11e83d90e9e323c842834e833f10e400f86c90dca04cc8b940cf80ee033c3a8874f07960f5439d842d00f2017404e801b033e469402689dd087210cc4e08a0311be12ec0e08557139e14ec6bd419f856a01dc067875105da0f5439d842d00f2017404e8439003610cc0cf88d9137624d43498213037a06bc45b81d511ed084e1f583e918560dc433886c91309067e15a8077019e1d3c17683d5085a01e402e809d033e237a0eac4bb0aae471c2f1419f838210ec1f5802107d2007c61589c10d2619c42809336819f10ec01095bb019e3184109819f2b9e27720cfc19f00360752109c2b505da01dc0cf86932b42280a0eac4d3099e013a0cfc09d06da270207bc6892b41033e1b6809d00ee0fa400d89c10a3e1a4c24d84c90f9101e603b801b019e03dc15a819f05da01e4109936d043e4f6c0ea407981ee0ad40cf82ed00f2033c03b809d003626ec29280bd0dee4db410f81d5a1ee0f6a0cfc07900ee1d3c3a889dc81ef01e40678077013a006c1ee871d0ea21d2c4dd89df284a1a4c09d80bd12da027c45b8043110a1dbc07681b111ee43dc8444079819e01dc04e80f700f2067c1ee407980f203dc04e8077033f1d3c1d4407980ee033c0ea82b505da067c10f83df00f20f6a10fc43b087210b41f5843306460e9c1d591810339067e07b8077013a087c0cf83cb075a1bdc29289c6843f0f7c03c419f81ee0f7c0678077013a0f6c3a7873b0e96271c50385250fd2006c026904904ae067c751821e81ef0b6407b95be85b301dc06782d903aa14940b384790e9e1a4c1f483df01ee0fac00d82eb0d920e9c59c8671062e0f5c8248b4488f31a4c09d843918c20f74ae68725069a0db44fd42d9819e027423c8c6107ba1c944e089c305b2286a23cc09d03b201da1efc0f7019e01dc04e80bd03b210ec01095c927b503de0678077013a0f7c23c89c1017b02f407b4479819e11e434243df8e9e28920eac42d07be07548408685019e10b402f8479887600841a491a522b6428a1d4ca030e760ea20eac0cf00ee02740ea43df819e027403b80f703ab07540ecc74f1381075604e95c7138103de349813a819f077407b89dd01ee076403b80cf03aa3184392869713f5075600d807707d60f9c3a583d5009a08f40ea40cf813a01dc06782e9284a1a54ad089c6819f01dc0e781d9035a02741ef871d0e761d2c4bd80cf1996281a1efc077013a0ea64e08a030d8a2eba067c9c7120a230c349813b019e0cc485840f780ee1d3c63081dd013a03dc34986910d1226ec4de89c30e4a271c86c85e7122503de03b874f18c22a840ee809d2b4203dc09d89bb138e) (ReplayFast.packedGroup 6 0xad417680bb18c201e4054807722a21b2406081c905b21d8c1b38363019e237a060c077056a0bb405d8c6100f21d8c4cc898505b203041b1896d18d6027c1b388d9291e3dc445b40c180f2266403b8bd1037e2364a47836312d902960608077013a0ad417695a10d2a02ec63080a90d8a1fa400f80f7014a0ad417680bb23c6318207bc077013a0ad417695a10d2a02ec630807901521b143f4801f0192079c10940c180ee1b141dc871b00ee027415a82ed2b421a5405d8c6101521b143f4801f0182029400f81cd030e45da060c01f0192237c5ac81870f9902ee03c8077191203dc0ce40a980f201dca928ed6813b01e405d899f00ee030403c813318c202eca92813b0de23b5c14b898b00f204cc63080bb2a4a01dc76b80a9013a1b249c18b3922a207a483383b304aa413a09ac079076204d209dc0790266318405d952500ee0d8c0cc813b0de23b5a0ccc0770d2a25ca09dc36300ee030405d813318c201e437c86c50ec604ec0be949512e504ee0998c6100f202ec03b809d0df21b143b18363072a02a40d680cf92e6523c63588bd013e3dc2060c0790266318405d952500ee10ec010836d05da3b5c0608695040d030605d893d06ee25ca05dc13318c202a404e807708760fac01083e715421d1c39b80bb0276066411e80c1019e09ca0e9c0bd00861ac433c8968819f01e403b843907d2006c219938303d2157405e80d904060ddc4ba897b12d223b40e9896a818306b403c80770d2a523c1a1949b018207a473682232706027c16c831f0456197c067431f863e26344c385d913110c7e1b2900d127e24c419b8a8d28ad0b661cd8395132108ae0d682c1057a24fc49888a7124a2f5c11d9351019a0caa101c93f128e24c4474893303a70ce441141998d6a02a209dc07707d6066403b809d0c4e0a5c05d813318c21cdc3a380a9035a10ec01082d920ce08ac59c86f904ea1aec10180c103a60c7c1cb833913e224644de8381150d0306060813a872f179c2ec891a87030e6c43e888711221fc438481bd878e0b0c0de431f922e179c4eb42d980ee04cc630874707d60f9c11e82d90617277caf989d685b301dc7ee83eb07ce08f404e8627017604cc63087370e8e02a40d68079087210cc16c86c915e62ce413287e903d21574339830312ba27d450388ff057a18e429f8fd68607006c21983e90872157406c83390d6221f444388910fe20c2c18191f512c10c0e19c839b0a760c0c38589bf0c722542185d1f512a50c0e29d88230e1623ec31c88ea85b30bac16c896f06c6261a175c97506c6263216cc5d912e20d8c4c440bb8266318403b874700f20fac1f380bb05b20bac17cc23d2bc50bae03c899b18c201dc3a395d713410b6603b83eb03331a449e140bb954204cc63080a900ee066437180ba833304cc630819900ee10ec0108207967209ca0ccc079125a01dc01086910d2a1ba44cd8965045a0c2c103827d1b0504ce03c80770876008438e8199083e06748648132857f10ec010807700f2107c099819dabf2267a0ccc71d00f201dc3448199239642d4644419980ee1c7403c819902fa0bac864819c833301dc34482ed2b4206620cec079057e243a0ccc0770d1201e40ef871d015206b400d819913320b6402641998d120fac1f482ed0ce21b2438e95e905f24324a1493ad06ee4ad449540a980f201dc0548199033a2a84ad0831f083d0be68e58021219218d2175c2bd058656bc484421f80360e04026419d80f201dc0ce95a1191106761768c29195634141e293a4833302a403b83eb07d2066417583ca833302740b3811318c2066403c80770872067410f87470e6e26844c68a07072a1b0c1ad87d9112a1c2429a82f901c2274210fc303043d0db6160893c860730a4623421f80f23184a928439013a06740548199043e059c089807707d60fa4ad086710d76267c4c58a03072a0d6c3ec88950e1214d429d80e1139d087e03b89df0e8e27720ccc0a9013a01e403b843b00421abc1818c61043e32acad0876302ce05ac1b681990226027c49a899913c6189c1cd8b390df20a5c4c286bb03fa09d41ad82030fb627642e992f50bb225b41cb89d683330274054830318c2087c65580790d5e01dcad0876307520fac1f4836d03320eb449583cb8d9209c433843ad928e0e6c0b5809f067201dc21c83550d86067495a948f0182229c4988bd727a6034443e89331122038429a8708833302740b5809f02ce044c054830318c2087c65580790d5e01dcad08763075210e43138b390df20a5c0ce86bb03fa06643e387d925ea0eb41ca835a875b01dc4b18fdd072e24342f3898683330ce444a887f27a606644c8839b0e1214d429d81c181c2260a0ccc7eb112a01dc1ca83c706c606641d693fd0a7607044b543ad92f603044e341999086038429a81990aa615ea1d4c0772b42318403c8439134a059c089836d125a189c59c86f9033a25f435d839f06b61f6444a93fd070f14d407081d486db35c46158ed7067b09f467c43038d5e01e403b841f067a5684398864c843f01dc04e807917a202f4a47871d043e07244ca8965037219e4478938312fa05ac04f830303fa4ca414b834d8c4e267a10fc07700f22f44a47899912da06dc102c8f72706067e1b1898482674cfc13740a9813a01dc34a801f0d2602968b5816a813b01e403b801f013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eaa06cc3c307821c740788a1505122eac2da8f1c81530fac21d806900f2011c0ef8433085a01dc1e082ed230202ec38e80210036007c05480d9083e4cfc03a82752706429c82185a1076e1cc418440d980ee00848e58648815302a41f5843b00d201e402381df086610b403b83c105da460438e83e9052e036415f93290d122f1433893ad0d9203da054c3eb087601a403c804703be10cc216807707820bb48c080bb0e3a00840548bab01b2030420f933f01c20b5413740e18866006c03b933f00ea03c42d589ac81830fac21d806900f2011c0ef8433085a01dc1e082ed230202ec1f48689178a19c49d686c906c6579406040d9a8521a72054c3eb087601a403c804703be10cc216807707820bb48c0871d004202a483395a10c92107a054c04707820bb434580ba808f01a403b842d07d60fa463086eb0dca027437895a10ce202a4292805d01b210e4219911f0d4e1ab428180e1008e0de40998c52808f238446688e511ae0ce433d853b008d04ce4bd853b12d503864b6837911b103660df81c911b102a6034955f18c2027403b86ad0d4e1aa4054896d1376278c4e489df065e208c10240a998c21aa435680a9013a01a428180770392036419c81d3110a221c42387f10af215f423a80e113aa26a41cd804b037903860e4853b0a7a26dc482804b2706248c16c82c3078d036621c8433223e1aa435383230d5a007c50389d105d614ec9c193090df632c2054c0a9014b02949d440a980ee01a437286eb07d60fa43788670814b01e45e8806900ee1b9421683eb0a4a01740f58cab1856438204ec07700d21b9437583eb07d20ba433883171cda027424c93a8813b10e4216948f219901a603b8069085a027402e948f00be3f74342406980f2029403b8069134a02a437b8737133d02a603c80a500ee10b404e834d00bd01a603c80a5085a027402f80770dfa01a43138c8918c203643b1406980f20294034897d12ca266403b86f70e3a029c44b88810152036603c8077085a027402f8be3133d02a602189a0814f1b0c1cf86fd285e1c241c388f080d301e44cc8077085a027402f805d087610e400d84330d924e0c132918d00e623c44a6899b037201a476a814f208626942ae9145249214fc71e8e630b6a388a052c077085a027402f805d014a25b419780d9014e2f8c4ef867b0d62221c3f88363130a4e0c13288f712aa06dc8fa40a7833e036463080a900ee10b404e805d00f21b249c1915111ee06dc05340d980ee10b404e805f0e3a43244ee40a580ee10b404e805f014a1c7439487312192280cabd89fa814b072403b8c610152029436287370df20664053836300ee318439b898a814f01dc39b842d013a017c02e843b06aa410c132813525d2053c8a282851cea0bdc78e40a5813a01dc05280a70cae1aec36482d90266286417580d910fa224409d836312f61c24a1785350a7623b4070896a8277264438485350a7e14ec0e088ee826701dc05386c9085a027402f8be312e601dc216805f17c631c206cc6b1008619dc12e896e814f029463080a900ee10b404e805f00ba487437c86730d12036450c81c9014e099416c83c70fda220435882ea814f286409980a70fd904ce1e391f507362582053ca1911021e5435889c312ea22fc053923481b33184054807922a20ad432340cfa46e122422592ba817b009c33e8f10814b318405480bd014902a603b842d013a017c31386f1015102f603b86c9190a01dc216809d00be01745f180bd019e0d8c4ba40cf8d920b64334865f03920ce40e9887d110e22443f891f5078e0b0c09940bd80ee10b404e805f17c61b2416c86bb03920fac1f4801b08660f9c4c6896313220ce4021887d0702224411e87090a6a14ec06c8982814b01dc216809d00be017421c801b08661be48c68689014a25d45038363131a4e0c13280730aba23fc4ae80690a7e0af41428e2e814b01dc339865d0caa10b404e805d017a072419c86b110fa221c44887f123ea029416c83c7058604ec06789808277197432a813386c6242c4bd8949285e2f2c47640cf887210cc4a5890d130e26440258bcb12fe23bc2ae847507da14fc7f540a58672072403b842d013a017405e86b1110e1fc48fa805f07d60f9c9c18265060623ac11e90410586242204ec07707d60f9c067824b013a1a443448132813b033c0528aa1013a01dcad0813b00f231841c9841e827701dc12583eb07ce190c3a385bd0267173c2a840cf814a2a8404e807900ee0fac1f380cf2b421a2c48795ed18c2190c2de85cf0bbe2462067c07900ee0fac1f386910d12033c17c890e819f01dc34a86890ce6033c052809d039204cc4ba890b0e620ce435882cf110e488c4a44133826604ec21d8021014a4dc404e413b86f2231a099c32f019e01dc34480a5013a0ad409993830d16247caf788e70086431c8204133814a02741b1890d05aa03de1bb892a819f01e44cc80a5013a01dc067896d01821a4434489d7026603dc48b413385aa0ddc49a40f78bce277a060c07913322a8403b83eb07d2030433886c9033d033e0528aa1013a01e403b86952b42033c321837118c1033e05280770d2a1bdc1f583e70e8e16f42e7830a81830fac35586a703be27644ef8c610c8616f42ec89d6814b01e44cf809d014a0ad417680bb18c201e4054807722a21b244c5809d014a) (ReplayFast.packedGroup 6 0x4b147a785b5088e0a1466b85051a5211d405d406d838201b461481bf050a47a495f8137086211440ce84192386103414c80b9026a071c0de93951e8d071e9ca8e82826b4e547b040b983ea4afc2188285258a335c09a80b8833b070403681bf033a3c7c9628da31e8e09fc57f419d83824afc228828500da103c0e88cd7038e34a473992370fea1ffc0ce41d1838201b495f8451081e111c01680570a0a074469484e925da3caa0e8c40f038f3c9413f82c71ec106f62238489004e48dc3fd878b037a550a0e1d36507dd06fe0e09379038201b49628f45081e3d7c14281bf19ae3a0491b87f50ffe2f547b541bf838201b49628f4523d2110c65a802d1852059405c8f2924263daa036c1c100da38349bc8e111c16103c9628e15088e319c614828523d24afc2188d291c0e096c7ec81f52a82470c89a82a70d32440c8f681bf05f605920e0c1c100da3cbc03f8e0c838301b40e0807f1e5a103c0e181d108a2017c13b8289038d07461fe81c100fe3cb4207844303a239d424492bb246d074636f860b1e5a328461481d101723c740e9c27f2a6102e600d91eb05123f640fa805f29ea10c48479211075e195c332919b0b7a02e20e8c15300b647ac13b81c79e3a0b1c79c41c380fe492479b41c19c16103c9248e150382114402f82770512381c1638e168383382c924840f00360ff47048e150886319c614833d0dbe54c470391eb05123f640fa805f0862423c1d781bf02ca4cdc90894f51696195c332919b0c4602e20dfc01b18ce054c093848f1bba008ca8d8489246e45940dec5a50a29067e349849b0cce1fa20cecbd51e5506662078ef082fb1e3c058413b8912144209ac65f24210486367827280db4bec03640d989ce1594289406d81b2182c00184471ea23cf47968f4707ca17dc01981211e82114483a92dd00be017473b850504ee0a2409b808b00b23c7c01282f702663d0c277806d102621843df87850f4a02ac8cf929901ce0da40b6804d0f364b4a099c01b08a2017c23784f127b24522090c3e5088e048428292c71e86139c5db88570ffe04be8e79460824317dc65c885714f1036692480d881ef00a45a840f18c0a3472077c01b10a903866b38d7881b3000c7a240d18dbe111c30d902d024103060a6945c817f181413a40bb8dbe3d92054c141080d029e7d780031c5d029600d8093025e1a1c0d4826901bd027683b948280f335dc6b98d7100fe32cc697407784a21f42034c3a31f69011e137908f24c1008613f827d1edd007e18a83208037029c04e806918c2011c03c8077003e006c26a84c913861c9c4e39047267e1f3c47a89511ef2161c86b401b808e006c87d801f014e02740348c61008e01e403b802113861c9c4e39047267e1f3c06088f512a2034427140218492011a00fc481014e01a40788c61008e02a405d84d9014a007c839872713660fb44f6401f815201dc02380bb014e027455080210036007c823933f2b421a5406c8a4312ce076c1bc80be81b3011c04e87cf00ee4cfc823848100d203c405d80a5014e01e41f68b6f12ae03460868f78814b01dc34880a4818301a4023807707d20f9c362854e81773ac4054c0a7008e135425e84d701520cdc19c88be8153029c04e806918c2011c03b80a901761a4406089ed1172272c17281c30e4e0bcc4f88791208e4cfc47c8957127229a44f240bb814e02740348c6100ee0fac05d87272ab227b2060c6910d2a25ba05dc09d154201dcad080a513e102a6053809d154201a4630807707d6006c1f38683009a08f405d80a90e4e17644fc8c2112e102a603b897501520d0c04f8e6c817701a407885b3014e03042ec89d1017622fa060c0a7139a22ec05dc1c3240102a6053809d154201a4023807712ea274445f869503860344ad080ef140e1e443c9909921aa21c4aae848d0a6a23fc281859303a22384864837d127d029e04e807900d2011c0e3807707d6029c3489558814f2684acf899b0bce300a052c09d00ee0facaac409d80f2267c03b809d13f602940348c6100f2006c00f83e70e4e280cad0830f06360bb412082b502fa0db438a834e814b0fac1f3869106a20c6204ed5e1008d01a603b80470e9a1d2404e80690d2a171c1f59477069e088c2e04069808e01dc39c874d140601dc023874d00d202941b680a70269029605480bb00d20e6c0528339008e01dc3a6871d13160304a1d83c6818306fc0db88df270623f205dc04700ee1d344b940a980d2011c03b874d014f0d8c4b940a5808e01dc3a4874d13f5027602380770e9a24e44f94069808e01dc3a680ba808f01e403b8047015231840608747134201e402380a918c202744b2867b066601dc03486e50dd62664281843907d60fa421983e715421cdc33889a50d5a1aac88f899703aa267467e80a50d620fec43e88851326224442384d1014e15e4aaf897d03724e0c47840a980f2011c03b871d018202a420f89a10d8a42ec4cd95d7008e01e438e8077018202a420f83eb0d8a42ec1f382f88153030438e80a88183011c05dc079133d02a603c804700ee472c10f404780d201e403b843b087210b41f583e90866011c0ef83c105da02ec8c080a900ba14ac34995a10ce2107c364872b2396131c52f80c1203102a61f5843b00d201e402381df086610b403b83c307820bb48c080a900be421c06c906f1b46)) (q (ReplayFast.packedGroup 6 0x2efa23ecdb71b6636d427390e686df0f041b740e388fa038a25accbf0cf1038e07184b48cfb025c81c925e86470c8c32f8473225919ee01c84170f2d07060e0867b0cfa56147aa467f86ea55cc70740fb81f60114a04904e8cd32fe43348bfa838307048138f5a8cfb15bc2b38f528cf715dc7b4856b1eb919e6a4682e28ceb15946e946738ce6159c2b88fc48ce73f342b58fc280830104975832a87af0f5c8a994b68cd31c7c5fe4661a366131a32ec01b02d10dbe5d08b7506de2ef232dc0dd0045194653d8a6b14ea0da4536464f83c6536c0f5464d882e47f2324c85900fe350a15ec3c117650ae615e82c105722d5a15ecb11057a2ca231ac6291efa2ea2314c62906f60dbc5cf462996d20da45b844c7898e04d609a808114b5189e0fa828b0459085e10b80228c4736fc0a58d50891f123c6df44399b7e10e46e043bb97fa2fe43938bb286d70eec591872316ee0dac5d1461f8c3e188c5c683771769188e1c2837f16e1187e58b8b3f06f62c92111c2910b76088c85e82e287770eec5b58b22838340c40e044858b661212309c5b3027518060a5813a8bd300fc5b384bd0815036622280d88a8b12742a2450b89d2050c28540d781ae06960d280728bc71034a5a44c7898e34e2242c48523a904ee224813a8bc34bbc73d45dfa5de37822eed5690655176ea938d8c8bb32cb4a16417d829200a417b8d27091205f22ebc07d1a6d04ee8ea88310275174e24490548b9334c469a8d3d1a8616be01485b308861054a4390a48b2b0a641aa820a8b0b466c21645799b6634dc03f8d96862b116422e8e4881af00cc613831501ae09848f6455d84b602dca1545578efe01aa2a9c0ff029a16440824551a1fe4292101c25b07d10416049947b020a466c10191ec8a9f122401385948a5f139c0a5860e8a57539c6d3451f81fe053421f825f0a3d0bce0c582f28a3f40e400b91ef01fe465c8ed92648a231954330450d804a0bdc0fb87b30161134e2698e268a17111436d941d266113ce0a1887689c7093c13c84d985ee167226bc08100d9134e6fb8e2d256e3782268cf7300f63c8a263c1b51b3113060a583c10db6453c11ed3630479123e0a18d64891b113c182869b0dde14c2242d05f03ed11e60fb8d5086eb05cc1ba40c18306030221fc093029a499221dc485091621ca21cc5671b8d078645881e0886707dc6c2442d8126008a20fd28126d105fe185817f1e61101ea5390c487f71224208844926ca48da1f6c47d0969074614181d087d74f8c278830308de124430181d487d31264a9a43e78dca452a1efc6a10d4a439a1edc5af090e0fba1e8c15122010f2e22285652a710f1e27492c8876f110c2228da8876b4e2440043b38c02331a14dc29b0e0619021d8cd3524e636aa128c03b1a8101a644f938d0c7600c4017825100d10ce622784991a320ce21d6c59126350ea62c58a2c873f022c09f80b08737483c99b42a9850e0aa21cbc03b1c450e5601d8e20855321448d782a9003201d4038948b030649d21c9c53d25310e1e71f92731ff50e06279852886f30ac41b8c18d25a50db60a8913c86430c8472e4367806e0aca1b2c14f240d0d8e9628ec886a31304718434f8ae601b21a6c45325c50d1601d8dde86874594859433d83ea03c219cd13703ca44049704337947e460a197c8b103d50ca607f8d25232d02de00c8035016e089a190c0031fe90c7e36f8ecf04d10c6e19483230342448a18cc79d1dd24b3474a430f8dda2aa45a4430b877e0f0c42c4309947e4692181c6ef29950be61a082fc85e712c407c42ef80764b1c7d742eb9c3600ec7b742e99f0a32cc71142e59bea32cc76d42d99c7e00ec7d842d59cca32cc80042c39c4a32cc7c342bf8022098a134c6df225509760a490508493114c302828d0c5d09060a48cdf28c508f613c82f70db60e42115d4ef0fc20d14a24421f80b24c320cec415247101b6036819d1ae9087609f85048037006c24740df8036037a10cc01b0769038e00d80e2842b006c10e421380365392103c01b15ed081600d910a8407006c93c41df8036441a0edc01b0431075600d843e838f006c10a40238036008a0cec06d033a434c0e38d730c1632cc6978d7f10f235bc12d8d730c1647149ca827705324f240e8c39905b5071e305807883833da47b1419d80da35cc0ce806d1afa071c03681c11afe00ec6978d47004e103c2218cd517a9071e03681c10036351c09a8033004e30ac207844308ae30a40e381d108ee158c0fa8605051644b401192552496049c0b041d1902e1fdc1f985a5254d071e2218d79246e4adc3fc850510324b1c0708476838307040368443007634bc0e38c2b081e30a46bf8bd5100620640e88b2f1e91074612d8291185630a48528d7b020e0bbcabe41c780da103c6bc803b1a5e096c1488c2b185235fc5ea880310322d1c7a48643020e0b8c1e89048838301b46158c29026a06fe00d803303ea0a2c84a94f514c106f6a058b40833b01b46b9819d00da35bc0368d7f00da00ec697802d0886484a0cec06d037a35bc6b98443033906f62078d72833b35c407b8d7e826b35c403f8d2e80db01b479e81c1258a3d3c61481351e4241bc903828f0832114409b840d1e9a06f405c8e78826b01b40e0813526f23d3209ac06d03824b147a785b5088e04d473c84890a2a475209ac06d0382) (q (ReplayFast.packedGroup 6 0x500c44e882f2aea123c65b959685ff195c17f836e86630774203833089ab31446a843bd82ba4a0a198d2491b31077610a86ff0ad60ef40ee858d066111f6236803f0ad6119437f881d102a4cbc43688110b8e469c20584270a89077604e871d06e20772198c71d078219ca0eec1dd08860ef410a856b0dfe02745fe854b0066043451a84d508fa114c65b90dd00be132425e804d26fe2fa45f783311739135637f844308ca103c852881d10da52642e5906d0c820aec587447d8dfe15ac5fe810d146a110c2a58a0107c606b461e8db529ce2f8423e93fb221a135426480ed0bfa17fc6098be90d161e4a2a5c465007e11b42f4862d00ea171c23b8299081a1904441840510d205b424e883b0a95077604e871d06e20774ac9821483bb027438e8371077a08542b586ff17fa1544229805d03ba0f045df4551a3660ad46d485511b4a20f440e8413168d0ef61de85af042a15ac37f809d0e3a19a410a856b08ca02741548fad1b2a508c86e8ee9081a142a316d32f0b8e17a21dec09d077a00ec9248d82877b08542b586ff013a1c7483e82a91b2a110c01980970c5a0dc45fe858d1b36139c2b58065035a2efc04183bd21ba04343c1840d146a1e5463790e68cd30dc4ac8465f98322d321b8c71928820dc227fc03b199e00cc04b871d29fa42cc8368fa904aa526442f944125a5085610a92491b8913068b4838a842b085404e84c10b5e49246d744c1898213fc32f90871b21197e2b582b50e3a0f0401980970c5a16345d9462d947e0f6227fc4ff2492364227fc56b20fa317c6e684ff037e356227fc4590912403c29744c19f1241f46d74215842a0272203c03b0139085615480e5a492368204ec21509fe101c6e090871f8a1c7468580e51f2a09e41e0828d0c5a02745944407a492101a21dc02905ee022c21d80b0880f13fc260868303fa113c19c81fd080d1306334865f09fe0ae434786ff0e3a36fc21c84e709821b6ca018d51113a20bcaba850f091e1a7e24091d68d1f13fc341c71d1b12311c072466989fe08546cc465f9b8a13fe92484fe8c5b114c1468605049218c410586c9218913fe10a862d09fe1c7410a856b0cbe1bfc33483c10b1a19ce5fe8cd1176519a633482150b5e365227fc21509fe18b669e807f1b3913fe15c866909fe18b2334c71d0c160c740728d31042a1c74305831d01ca01fc6c1465f9a8201fc6d0462d842a543a2a8cda92806365210ad2490e3a0ad417680e5042a0ce42a8871d056a0bb40728215089e101e6c48d5105ee37046e286ff1b4e1c7420385b3180e498c5ce4551842a1c7415a82ed01ca18b42a8802908865674227871d0b92101c2d78dd1082a16cc0ce87fd0fea1fe43b687ff10322f5423b8db7082e47bc5f0824b0e4a17ca2a8cdab0ad636ac2a88dae8c5b085438e82b505da03946c6856b1b22154637f844f0e3a101cac843398b1a0ce228fc2f71739101e365871321ae30c210ac2151b4e37046e286ff1b7e1c7415a82ed01ca36242d986db050e187c60a8407180d0dde9779006842b1c7415a82ed01ca08546e88dab1b1a37240148376842b0ae438e82b505da039410a851f09fe362a28fc2150e3a0ad417680e5057215442b584ff0a3d187e91694410415147eace841527f6142c6a4851f1ab9085638e82b505da039415c85510dfe15ac6d48d350db6085438c83b921ae51045b1421598762ff460a8287042a07744588aad0296353210acb4d05c608545df45519b5e364427fc029070710542a8819c86ef10540ce90ff168d0c061c18b9c842b0ddca4d8b9c81cb039427f912d051642541d78fcb056644c49518313006e1a6410a868f01260c021ddc3bb0c3e1cc43948c128c3f0eec5df8725177514c60ad858d0f6e040c17d864e89ff13fc1018291276513fe27f868301c913fe07285bb0dea44b225ac5710ad63fca1dbcb5b05762bf215cca13076e369a121c52903ba14c2072c0e5089e03ee302828b0c61039683e80fb01ca41dca41909481cb03ec1e783c901ca096c8598c63233503968d980fb0522334407283c9079e090c148862d0b32043412d91ed1a1a526468a424381f60a4431685bb197e3344a6f83c9079e043412d912d073247b432f934523c2075c3348d23189d03961e483cf1886096c07240fb851618b407d922d0b76528207dd0ef01f6422c42c8243021e0ae2121d0ef01f6422c42c90b30572090c27f410f894e3f2a07dc62d0b76439408784b50c5a16ec87283110626523485782b3044e006402984d501f619cc30f469d8856517a339c6790ce503ee15c885881cb03ec8f640998132413c072466f888a4cc214dc46505350cf6145833c84d3113413444f9889e03c2187c58b061d06fe10981be887b19bc27c40a9804e02a21e3c44d078d0f9e27a83e687b711241ed419d88860672090c43d02411a5e2278c80836b01fc0da45e988da17a218ac45706290c0e22783028d1f1a545e643b38b720eca346c44f230113e633184f88177113405d4515889a145228bc4450a2d1a2e34f8cba86630cc461644df80ae2a72030c45100c106ae06f81aa87db137ca0383ed018d1a260a18d628d0b0f741a4804b0c9d1a0608686808d0744b485b86268d03161ca6981e8895b01b47a5434798d60d1c07f8bdc81cb12b407244db89b61adc8f6467987820dbc5de90a70e42) (ReplayFast.packedGroup 6 0x1ffc66687f90bf617e48ea810d145e03b43c883a70b220e5a1d3ccc51986263c170937307b617121cbc44b2a624a3492082bf081a12047598fdd07d90e16218928886ef4554950436f89ce383c70f85690b6a09a613491111dc50cc61b7833101460ddc6d88da91b4a159427383e5010201b42c889db0826480c6d7437786de028c19880030af256642078fa723710dbe19880a31b4e000c263836f1a720ab46df85ab0a56312c6e38c471e32215c42d904d0ff20a4c1f98d51000a154c2798d6486df36240ae834a86d310545e7434b8b6a0cde1f0818e86630cc40018660866353f4a8740e18ada0382194d1b922c20362188cf9305ee3ae2185c5ad01750c0600f81a485ff4b7483a850527aa39ea025c04b05fe071419b8a1e85ff012c51583372a090ba651f91a8857f16b49e242bd84e24fca154c037006a443a071c01d01c5057613d8d888147028c0ae8fd5014e3ebc6ce84150b5601f479a90871f9a07747bb82931f223a72149c4890a2a48da0eec4151a510576051815d00fe0774128c2511ff6000c7314251888e421c1288e3d1cb616ac20a829305d23b8c42d87f907de48dc2408deb02b20ca402d4293882a3c5a128d087088e000ca118ff31dfe016427482511ffa4ffc13e8fbf051b0a2449d425187c209247c289e904f64a747fe42498b5a16ac7c2423da3f63f0424d42159dc6001e98a800683bb36ac0018d3c83830afc22a415d814605740408a9a82bb000c05180811e85028e7e2815d1fd6000c7298dc1210e028a0aed023203611347e28feb0b56000c7298ee310b61fe48ea8ebb02ba3e54920837682bb3b8c42d87f923aa3aec6e0844d00f63d5407f815900b64624194840d2a05028e03d8f5480c335fc03e8250808b1c7404e8045014605740308f551f8a0f140e083dd03ba055c5419075028a3aea0eec453051a0cf459482791f2907067aa81c10b260aa2030c15d042a1c7404e80a303ba15dc03082a8842b0774051809d0e3a164c2bb871d055107760ae80a3008a027438e8f3503ba0f741e0821509ee055c9428f2720ea39fc24693e0842b114c146833d165209e479341dd814602740228f350e3a07042c983dd057905760228dc1014601140ae80811b39028e96280451b820114051815c836343fc8ea415d813a01146bd40a380fa00ec69e404582ba06c40ee815d089e028c022809d0e3a371437f83dd061608546cc871d177e1c6491686cb080d0856227871d18322efa0eed2c500760114051815d013a371437f83c30e3a0a1c2278c19042a05cc69c415d814615bc04e871d0b260aa496280a3008a0f0c04e871d0b2615bc6e286ff0ce5028e022809d0e3a3d6437f80a3089e057479883dd02fe2efc38c922d0d96435c188836f225a31520aec09d008a028c2278f590dfe1c746bb82931832197c22782930c0a18c437382490d224cac02394a1054e494c2398157266a2ab4246830081471c742c981c101463d62022c0450102077437f809d02ba011438e83c1056a0f74229823d177d077604e8045035e06dea7e806c835f01fc70b415d808a0274040806d035e35cc221815d1afd06be15a8134808b02740ee8045035e06c62279246835f1c746d08d710dfe06bc09a83dd06162efca2093cf25a5011601d92c503ba0274ab182ff008a0a4438e807d0b9106be2b5871d036d011637f844f0ad61c7460c8b4d17fa0f0c10a8bbf035e06c45568a350a4603f40228c15070a2e7217fc2870e3a558c37f806d089e306467392ef082e35bc6a381bd0a3d08de69a807d1ae5085657285d9177d07762b5809d0e3a164c10a823700760774154c3dd06162eca0eec44303ba3ce211ec28d183108de2b5871d00763cb47d986ff061619ca0dbcbfd0ce61c641dc81b715b108562b5871d0146085411b8e32842b4b14ab141dd80da05760ae841521490576236803f0dfe11642b5881508fa4cbc40882990b8e223c9c5840a81471bfc5fe8673245a435c5d3836917f50276051815d013a0ef46e0409d82ba02740ee8151299107760ae844f014602740ee823d0552110c19e83bd1ad2363410a8db7081e03da10ac71d07820dc4236888303be105417f8215027e105c54542ff8e3a056ca00851d039e422c5d98c6b0cf10aa68438daa847b49246e8421598a235520aec0a3013a0574a118dc1013a0574a1180a3042a37246e8823d27f649346aa423d8306508c20788831b6d0856a118daa82bb028c0ae92491b810576051809d03ba05749248dc882bb0854221823d24921b6c2b8845b088645f46b484e90a2641940ae881b1aaa178c23b423d878237448178f1b196e41f42b886db028613a47638fa5047a144a10ad2491b55077604e80a324920aa46ce415d8332405476e8db681830e5c7bb40a38e3a0cc4060844f02ba030410a8331056a077437f809d0e3a0544a1187f3274e4b2c55683c1177e12e41d383d9173a0d2c51a80a31aa1057619e82ff0182113c10a86ff03ba0cc41e0833d177e05749418aad1aca04fc26a415d82ba056c6c48d5105ee0be45ce42ff8e3248b4668871321ae0c4417f4407a1ae0c441b792e70c55030606092490571030619881dd0782085415a86ff013a1c7420394231b7e10e427394030db6227441795750a1e04dc31184810182040c06592cb09722efa203c6ff080e49246df44078ace)))) (q (q (ReplayFast.packedGroup 6 0x44fc43b40d78006035c8d9857881af34cc01692931a96028601393b70fea1ffca308da080f3012c6cc404f8006131c00183e3009621640518d99009e5664699959500ae17ac6d0404f9b32000c20a81a705da01e4acc827f051a013a03cc1a705da566436f828d2a62013e6c185531a95012e13480a1009636b47f690871019001e0038616809709a402794f9009e012c050826901460204a87872f00f253f46d2900f187636bc2fb83e50066025c223845929ae01746b0805909de218498b881304621b4c3d2880101ae54f40458d4c81af35846d284752a7a20841c9926880bb054427b8183030245e4969404f80960284134805d0066013c84392dd185200f40408ca500da11b406b404f8142013c433833680bb012c050826900ba421c055c08100fe382a02ec0a12a1d013e13d8d84809709a402594f90551012e05080a304d23fc409c8e39044a3cfc0198f810552114496e907500ba3bec7538137004a4b34045879f077e0bdc3c480ab01ce0134027858b00950aa60508da6844b421c6d3413981420ef403280a104d2421ca8740a1844a0284001826902720fb2126c24d06190896154826929f2089405082a904d2000c040908705ff381c2da8443082a549c3fe90750f6a07dc6ee42a98142000c09a82250142000c154800304fa0bfc69b830ba38a350217fc4170cf616ac20a952116690aa613e834b1a61089603f80a083df163c0ad953d0932040c849874b09c2078c1e6944e8143000c0508e55078a02841348139a10e14b2050c0a104d2028c001822518ee31cc70784c720ea114413e92dd1bce017c6fe92cd0f461e7c3da87e30f120efc09c82891c3d04e604581390b6a0bdc1318455071607bc0f880eb01d20d641ab843b0ed10896001807b098e4b7483a8e7b08a2068c33f805d00be04dc17f879f05121fe4268906305ee10340de8ac6831f542494640a184d2421c0508dc682bb163c84882a9207102868d980a081c709542c7815109ee0604a8d910f030a438a050c269210e000c69c826902ba421c00180a30e5e069c2bc852b04fa16ac2c79087021a038c5158b3d17e2071c1108225026e05440ad83b7171635946a882990142412a071c10d04fa16ac8438c49188a06b422585030afa2114420879501c63544013919507e617ec2fc87fd0fea157c3ff861726e61b742e240e38b1e06b404f91272a7a126407680e309c2289c39a853b146905762d583e1210e05740c74269814609a418590031fea3fb42b2841b08b2020403f8f451b5a38fca118f01006633cc7f68d0f236616447f290b3082611dc40b879d06423ab49b491cd02da0d54969907104763f6413043218b2204340ac916723e207ac0c48cc8861709a4185832100fe4072185c00304d20cc418583ed810233d2185c0a306621594273800304d20c2c205807f1cce0fb420791b31c950fb66418d0f297e37b40ac83ec8817028c198800304d201fc73385650b220f849e68bf08663000c1348e5506620f1603d8f56866309a4815830b066246cc6888d0f078a0fb602d81c7821a164445081e303d60f348cd91ed038e036ca8d43c5889205640a78ebd06d33c448d580a88663000c7cb91b31caa1124804802d242640a2185c003273e09a6051833104d20da418583c501023d021e2c07f1c76508c77e84ef00b200cc20d84591fee09f42fb83c5051207d47ec91eb1276008c1aa81371026021ca6743c584fa3fdca118efd09de016420d845918ae0f844f4946886170da413483c50662102c134836906160f16040807f00da53f4705430b84d201fc1b480a3066204be8d98565078a508c0978f7f06163be2097c4e70aca104c8dc8817102a20bc3ff812f078e3c0a1e2c3e1279a0f121b4c26900060fb41b4808107f90da61b4833108170a240fa91eb00be05640a78431080f484432b86650b7a302a1b7c28904fa1b7c59e836f16950fb613480a30aca0cc41b48003010201fc1ec806d082e4bbc01c804f1bba039c244841514462f021ecc00306870a240fa91eb00be053c21892112512195c33285bd06850da61b4800304d2028c04083fd236601fc71085b504f61164723840f28ce54c43fe87f50f6a1db43ff810d0dba0f84517824f20ba07dc2f9800d1f410da613483d909ae0f842d5841706d10f6613480a307c216ac1e2c56517e21b7c602836f8b221bda146c561106248da048c43f24ca0f3404842698662028c1b78fe904d20a3479f827d09da17dc7f7428d889a139c1468e39284653f477d8fdf015e3fbc02c83e51f7d0a36273846700ae09f414682bf8dbe09f422688611fdd09a615f8268877b01ec79f42699fd23cfc2b48f8109ce16b413442bf9fd23e0413d83e10b5a0afc5a186df1dc6301442d8fdd0f6207dc75380ff02b255bc54f81431df50dbe001836f1ca201ec7a991b306ef401413e91c5203d0dbe1b7837706610e5e2d283a686ef16ac144827d0dbe2d0c1bb8b4a86df0e5c0518003077a0dbc03d84d1090a17821dec3970146000c1b7807b09a212b413d841129790e5e8d980a300060cc41cb83bd1c8a09f48e28e56877b16ac36f827d09ce112c1f18ee310ae33342fa828903ea47ac5a5814f266d0e5e051800304fa1b7c1cb8e451c3e1044a9843a78296174a1cbc6df04fa06b4273844b07c60f842d58c0516863b8c37b885710b6) (q (ReplayFast.packedGroup 6 0x12c3058073063a10946d894e71ba637646318dbd088603dc2e58d930c92437401983712166025c8368255181e217c0518adf097a150c5f6404f80e6012c0278d95009e1644305831d084a36946d784131b56172ca878033014605b40c18d6109de04146a688210116046c3d187a10f6a206c8dc8da9089e0c3c19e85a5086504166d28daf0b9630ec98281bf20da31445fa85651b51013e305831d021a06b4221804f0dda0c3ca9e85a50b3204140968d971b42352c01383f30ffa1fd43fc876d0ffe20642e594c7113e49a42f68c0d14620cec63790c1151d0416305831d061e16642d28591089e1bb4a42953d08861094a7381050216353c8ae83f30ffa1ed40fb833d1b0d042e221810b01ee0cf46c6410b8b4a110c2e580f717ea0624013810a8313172c1f988530ffa1fd415d886d0ffe190429d926882170cf46a441059ab2009c1f987fd0f6a07dc19e8d90809f1644086804f1b2e36846cd8d9d0b9615945fa85d520da091c02640d38aca122429740a380e20a6467f8bf515be14fc29e8641100a49a2027d4e7009e028c6db8d4f2a0e36d2051d4e7009e01d42c8860b063a109408680d302d207ac45083cd014637246b492b71aa9028e0b481e30f9a539c22181ad0146544c2e580f703122a946c584bf2129034e03f8591021a06b408280a31aaa34f462984850066060c0698d8c820b110c627951301ee00cc0c18d8b01a701c40f481f5055e006c88740a388860f8c2b284e7237228ac4ed931707be205c40a85fd0bfe1fdc3ff9237183e03b41ed92690f32127c32940759ab23744a838dcc809f539c22183e30b22109408681ad013e01d46db8c431b6a36ec6208c3d0aca139c02786891456276c98b860f01da17f42ff8487090648aa03ad4e708861644212810d035a01fc03a80a301b6034c69e8c5301ee06fc6c640db8886313ca8980f7037e362a069c09f08860f8c2b284e7237228ac4ed83df102e2054076910d0fee1ffc1c487910bfa034c982906d2281034e60b83db0b8a49a2051c09f08860f8c6a08dd11b9a31746b68c59260a15942738059028641b4515931708ee183c5fa80ed102e121c24185970f2220bc3b986bf01b101d62c8810d029a013c0f18183183901ce0258dc70b2201d422786ed290a54f4554860b01463eac6788fef1fbe20845a485cb2a1e16645528033067a0de4a538f810e36093cac680731609028e6cc8591089e1bb4a42953d1552539c6238dc51b6635445a485cb0b4a0cf46c481f7049e1ea203ac07501460ae46d394e71b7e35940548d508147370403a8da7012a4d646cc842b0c4636cc6df8d5109ce0fec24286d301f63622048c41101210256a738dc51b6634e46df8d51012348dc90a942680eb312c6e0809105721644086848f0146034c98290dd006641b4102807303d206340c492312a3650a435986b7099e0984063807504760254a53860306c255c2039c3d3039e01cc038842b04760cf41304075806608149828591021a07a40c681892462546ca1486b30d6e098406393d7047602542d180750ce21b8c34e40d3aa1e034c69c817b1ac9034e2bc94e71b32371469c9427053a201c3bf939281471644086906103c607ac45083cd233647b489d906d081a028ca8d80d31fde3f7c2e58aa481a736646e28db301ee3622051c32501b6098410b80c28123312c027d2fd012605342c8810d020a2284932404b8146012c42c804f01a6024479b8fc700fa0d42048d0871f8e3f3c17683511f6202448d98fbc812301942b284e7081e338c2c8810d02163bcc0cc8e9f02b2459c02d88a103d6071c048410b821a338c0a7805b1142071c21f94bf1d3d01760a8818300ba042c0f140d3809612dc027c0a30096216402780d3044a0aa4151830d29fa0aaa186cf2d1e66000c70490751cea0c1e96e80e70a090a8e7988fab1f860f8c001844b1c56119c15142a985521164223806d060e000c7d48fad07ca41d474a92dd1dd253c42fb8fb2860f0aa403682ab8ada01f471692dd0b16068c6fb817115b10aa67988fab1f6e3f0c1f1844b08be0a8e96e90751dda3a64a7885f71f9109a603e8e26844b0894a7e80a30096034c11282a3055201f4713841504d10aa67968e0907c6015c9778f391cea052c2f542a389ce3cc47d5856925de3a640a385ab0275089605180d300960894036827ba7ea419440d812d055509a69fa906510360aaa112c0d30096028c7d58fb700063cc471580571c6a3f22069c0a300962164069804e8273056407f918900b5034e2c890870272034c11283d91f5908968d9812d088e11642b286df044a09dc02d8137126e0362112c56505122cf20f7c5ab0c2d04b620984151f51034e08691b30b22421c0f780d3044a09a40968fac81a7421c13b827f00b63dd40ac814f0aca034a134c3e10b2211641128cdd19b23ee47d68f75005a16ac163802928ce37cc3fa8bf1145e54c42fd85f90eea1ffc36e853326e61734250849f0a7a203c3f3806b0ede1ef45698307054508961f085910aca089426e8bf0844b16442d68bf083df0f8423a8bf10b5a137209ccfab000646cc7db84111c56015c8438fc309ce113401692ed1f91035e21f9265003a06aa027c04b009e365203cc6ab0811013e00184c7009e000c0258859014601e406b8d5f1a66039c0f78d4a81cf009c09f808b276e) (ReplayFast.packedGroup 6 0x2bc40e866e810b045c05081ad1f8e013c8438fc30dae1c7437b80850f061e547d5810d146603b40a58aab029e0814776417788964f948ea41179b3202860509087022e40740bb804f0e3a1b6c75e9087203a052c37b8fed08922aac0a791b306d105de841842f01fe421c0278159203a1c7437b83c10db62aac5de814302ee3c4208bc04f0142045c0bc8ea723663f7c1f290871fd21b5c38e80af0dee052c4fe8aab029e3bec27482be82f3028484381171fd2013c36b810d210610bc0ac8fe90e3a1bdc1e08aab177a050c77d8177aade12e413341178142013c843871d0dee09f436c8b4b0512013c05080c3a10e1c7437b86d9017b16ac1f08c04814302840ec8d38814301949cf80bd009e028496f871d078209f436c8da71aa2370406181171aca022c0bd813f25321e8c2af81ee822f163420b810d009e1c740a8864f22fe0152061c6f70c4610e45de8aab21da2fea05ed2ef014301949cf80c3009e0ab4050858700ae043438e80af078209f436c8177188e312c6d38d5107c6009c05e81791aca04fc02a8189042e073c9028b632a2e371414e8861157a045c5aa421796521a0414b418995060d2432741798b0e04340c387c0817b103405e417780ca1bdc3118bbd155641dc0e7948316c5030e0509267009e161c38e83c104fa1b64061923f226e54f43db842b22421a5437986c509f644cc0c890cb07762ca4a4a84c3068d030e02783c1013e043438e81ad0dee123c5198bbd155603b40e7876f15c62d8c6248c451aca05dc0bc8be5240a0cb41268b0c814301949cf804f055a028413e86d91aa2369c013852b017b16acaa240a18142013c38e8dbf021a1252050c065273e013c05086d70a0601946a8950f004e14ac88d40a180ca4e7c281804f0142123ca6086d70a060ae402b80650af237048a7882d237a3712050c6d70a061c748eb84810dee370421c877117f620cc26484cb0abe2f7c60885e51dc5013e0c488590142421c05e804f24e646cc0868587264601fc7218e4f1cc23814221840f018602a46f840c38b0e04340ac916703d6064486580c3002e47e434290b28313028492480a1009e162408693232366421c05e92730a6a106c0c4821702ba134c0578225070e38dc71d8df91c820f946724225844a397472f827d238a391a112c22500b213a411c8261015237b2130c5ab0bee356a11cc0a91bdd08967008e030a0e376a0aec41302b9085e02780a1210e062405e841b0b12043499191b324e6015c10b812d044a00b411c8fb11f663ba47d684e925d908e6016812d08ba015c843841b04723f4490983431ee908e611c948910021fdc0918247a46e3a7a11ccea1256e3bd2112cfa91f723bac0548e96842f01fc05e40a1817a013c9398649009e49cca8781a7042e162405e80a1021a4b7c087c5791a6600b46d084430c160c749098d83212a043c9a882b3062647b210bc04f25be013c9398579017a01fca8781c7014235042218bff034e043410b93a101ee34c41108b0b246e12049f19512844335042e587f50ffe10040159095021e013210bc10d24e601fc22185890c160c740c6cd4101ee063469841c7881e4b7c2bc4183894e50820aec4151c6d02860279273273e05740c1804f24e602f46a592df0af236549398d33005a02820c1c04f24e64e7c02792df017a49cc03f950f0af209f4939830a82bb071c027818310b249cc0d385890cda0bcc6cd909102ba314412a910e838f013c939939f009e49cc05e81832a1e499c22292df0af2103c6998d5f00ae00b427492ed1b41060e02780bd24e619240279273273e060c027858901fe02f4939827d2782544c0d3950f02b605740f194d32605060e0279273273e02f4222804f24ce49cc96f80af00fe15e469683e500b213a47df8d40817b013c0c180bd10b249240c48fc7210e3f0c36f8e991f56071c77684e90b560e9a0e3c589021a4c8a05ec183249202f2085c405282e196a05ec183009e02f47f8810b1d82421c810902b0dee1b7c0a581c71e2a081627485ab0ba5071e76090872042052c0a78aaa8217421c810902b24ce056478a86f70dbe050c55540bd8306421c02791b3031202f480e83771fd102f62c4810d264646cc93982050892162408693232366421c9398535035a081405e91552542042c2448217201216ac0e3410b9d7a16ac5f8810b145d08167f68e391df63f7c02b846309d20f9415f40bda36602f48048eb30b5612240e3c51523a902f62c48aa9021a4c8c8d982210ec21d940e3871120861adc635836b040a09dc8e28411017908861e683d3040a085e20880a9019e3c42102cebd191609f436f91ed0b561044a988b4b180a088474441c78b1207a40b68ebf046a53447894189821a16248b3912f2106499c1798159027206442158431224207ac450910f23da08ec11c8275208649d49a291710eb5060e0278dc7030606242788c8f02b635449398d391b4e009c6d393e30902371462392df061e36cc29585a52486509a0c4c04f1b8e060c15c858924e6043496f8189033334e46d9802d1b4e37146258c47242636240c6d09503ea0a2c087935129ea47b20c4d2df1b4e49cc04a41839b32013c96f92731b8634e46d98dc5053a14ac9ca410ba53e15ea082c56509ce103c2a7404f8096492402740a3849e1362039c565298d013e8d9804f10b2))) (q (ReplayFast.packedGroup 6 0xbdc04c8d2a815f00140049087088601fc2bc8d31012a350204ec15106be4d542804009800a421c00493ae8133163c07f815b2122078c1e683d301ad01d620e8bd28013001402786470c961bb42c7844f290a421ca9e8d391b1235946a885b3011604fc0fb850d0f5a120482693e310ee3702002c10f00ea36a400294fd00ea0014939803300ca0ae404e804f1542192c38e93ff0c8e30ec1d88daf1b4a159427383e50826172ca638817103a205408685910f5e21b43b687ff05365184934800100124c5c1c485fd013235340578097212a07d485991790476086400d8af4815f36946d79269093e30d461c8d85049e552c07640999b5e36942e58c3b013e53340df824b20da361444f85f1145216c45424075800a53f404c804f0c960014001807500660ae4550810d0b22313c6da8d531b9a539c01380950b96362c04b90b3049609540614099800a000c04e8075296a10346da80db1b9901d600294fd29ce013c325800524e6000c04e959d00660ae4550810d0b2202bc06780972166092c836825500ea045c91b87fd0fea1fe43b687ff103246e46db8c530b9649a442f85f1093a21343578379051607d427080990479045e38e92731542308c6a78d5510be172c2b284e723724b4c0f481e315ae207440a82990e9e04dc43687ff0c822fdc30783a524d1033e06780f5246e1fe440c91b91b1a02546db40f59a9e02546a440af8b220434939809f299a092c83680af037e310c62980f518bd02be06781171b6e02bc6c3411781ea02546c640f58e3a15948dc8817103a20543fb876d0ffe172c93483db14522a142f840cf9ba23644057d1b9005243fc0ce4005a75e0274a898005057202749d0807f082a48dc3fc8819237234f40578bff1a82043496f8d37012a088469840af819e4e7a02cc5710ce9001600282b9013a01fc0d391b31a6e103c8d98d3701fe013c550864b0b220632002c09d2a26013c8d980af07c60ae404e8aa1273e069c03f85790dbe306c60b840f04fa52f4698864b0aa616ac6968ee300b213a40a1885710b61f4c0e180bd209a1ffc3fc85f90bf6120c2438565276e21cc0008005104a0ffc07a811a821f4924042409d810a492404e40f784fa0bdc12785ad04290276027809d0e3a192a04ec09d1b4d03b62e585f10bde49a4894867709420034018865304120bd43eb409d810a043415c804f1542027401994fd1b8e312c6e28db30b2202546c480972166095442f884d03c606fc0fa865c81a31954331849b2751030e42f885327d207a42d2874f051652b204ec085021a371c2c891b30572030a04ac41101ed0216323804f812a021402792df013902560429249010a013c04e8587021a034493980952a1e069c08740d1812a03b46cc4095810a013c38e809d24e60254843844f022e543c2bc80d1067a49cc843807f038e110c6a080f71a61045e0428095210e013c04e92731a72013c38e8085013a0254068844f067a0214027809d24e602548438dc5053a15e4016950f1b12560420e94e728c903462c1818729560d741b64095810a013c04e9273012a01fc068907d0572543c2bc95131a82071c08b8571168e4e8440b9267105e34b42748143230d0346042924901a1045e20793fa81a3025403f804f010a027493982b92a1e15e46988d41038e03da04ac04f010a027493980d120fa543c15c8095010a41f407f8085009e027493985870331034606880eda4920212068c085009e027493982b92a1e15e46c48d392b023712061c199012902f622380d1205a109ca0e84768143117422c8d3c810b02f4050908701863f3c02780851f620d4436d871d0dee15c422e91b3025a142c3378bfb17be3bcc40b84c90fee475c12340c3817a030c097811700ca03b2097c04f017a0284061808523663ea422b8f6f210e3eb484e871d0dee09fc097840d0b5a05e2097cf6f02723a540de8b9a8187030c65980ed86860282061c04f0186028205ec04f010a02f405080ed210e3fd42b891b31fca115c03f8e3f2846104c2858f0081db013c05e80a10782421c38e86f7196602148d980af082a01fc72e85710db619bc2858bfb177a205c70081d70fee450c04992371bd902f6042804f0142421c05e812f14ae1c7437b818924e612d40ae80ec8313421c03f8e3b0ae20dba0aec28923d62d2c87682c1177904be05083d9017903b638e8a570dee2fea05ec0a1009e021405e807f01da43742069087083649cc12890a5102e43d413e8a570c2e04bc62b40eda366421c20d827d1c7638dc2b8845701da11dc40b90f5279a1842076d1b3082638da05eccb300fe09f48d9815d210e1c7407686d70dee02f2076d5571c41028605084b7014203b46ca41178cda013c7139273014e13fc7d940ed810a32cc05081171a66117402784470e3a10542d580ed276e0fbc01384811a96475c2988d5f1b3615c428540ed814202146598d332366365c20a87f50ffe03b20bcc6d7252219ba08bc0a11b2a02846c185b5005202146598d3307c210549db8bcf0fea105c3ff8d9701db509c6d040a1814236b429680a18142535c0428447009e01fca8783b108b215ac076855f103a403c23b40ed96ba36ba050c27d014232cc042804f0e3a4c0c03f85ab0db2185c42d85310ff24efc69540a1809e1c7437b8cb3010a544c36b84150b562f7c30884170abe) (q (ReplayFast.packedGroup 6 0x111c10a80ff18a2087c84181590b0e0886890832e843f08846c5421580da49cc00282ed088e087c10a8221044a08e67548ec51bd2560475a4225800a0854086858701a216b41f0827f05ee08e40c8818b26ee222401b85d5050a2c64a148ae8844336a46e68d3b2b0236d210acf831f3e0e547c682151d15087e036800505da0adc0369273210e085c13f840d0442009410f8c3b1f76317a10fc06d210e49cc10b827f081a087c110cd4d058e356210fc06d24e6421c10b85830b5a0bdc11c82250b06001411c81910316222408683e1006e41148cd85d503d64a2c10f86450441087e10f84db1eda0d4c0c9875e844b0894036423987c200148b791e3079e191417e8b90844b04349bb800484432e44a148b00843f149426790e10e1a1d7a10bcd851b2234c46c38d49042b009c9db921517a9081696f8d6683ef34c403e8d6e83c700140f14075805a116c2e58075019d074612d81d083df11bcab2938c83cf4e4c444952c83c7492426341d9881a0ada0ebc5bf24fa48a20e7d4b30a510376995806301b9056e2c6815b2126126408180c503c64a5400e83ab035500fe27b803e838f44b484a81df075e494a0e1c28b225a425495186271d960ebca4b41a7a58246620d0c23f27de4d1416d40df80524b5a06ac09302a6464421793270d0e2cb40d480d525e2037a0ccc5f725f2524a0c0c27f2aa10386070835d0b4200742c181870ab60544278818124a20a94827832b079e50d20c7c6e7073506368da81e883134c641d6952505be2f2c0f3415d84fe16d40c740a582a64ba402d842f0149055e227811e826316cc772412f889e172408fc6430dda030a087c14f263901ce0398db681eb043c07a4117811605ec08d883f26f5043e0ab84f71ad6114423584af0afe30fc135911f25a2133207ac45108d612bc278831b04b203d40ea88930772445c0d083250b3d03d62bf932481db4744a07913081c7474412991c281c3061ca5540798d5a01e206dc0e11b91035e0a481430a09033e5ea84132621033636f827f169d030e30293bc815f07ec13740ad843e2002051c6df0296026e13f80bc800f0bdc003403f88da00fc25984af03490216143820a80bb00aca30404d80660c24174804c809f1b7c22485b5251a013c3fe842729e5013e2249365251900260fa912d06be006c04d951b254500160429249001200146ca4009810a49240044043aa360132004c04329fa0022021c005014604b40048085006604346d08d97015a366c0279095009a08ec1258042809f013c0028aa100120214051812d021a192c2c88da11b2e02b46cd86ed2a7a352c619805d1abe022c2278443027e009c9398d9d09de0de407a85cb1b0604bc17b80ae815b49cc6ce8c3309ce159441594bf1b0606fc6a540a3800a366202ac457271d00260028009021e3652004c0852492001402a80851b42028c0048d828147105469984432a4e1fd43ff91b3284e15e204bc1bd16f50156002810f1b3100260fa86050516425494484a706ce19f2002c09700aa00cc00290871b5e01941d8800929fa369461d8da703ea008c0438379009e2a8485986470496546c0df8605051644b400d925506aa358441085a509de227c99d811e812f028c0028055001200cc80790b304960954021c04f29fa00cc04b8003089e49cc212864b0b1e1bb4a9e94850e3a110c84381f506f21814145912d0046494c92a9211010e323c29485a5214204dc24083ef019a1ff43fd87f90eda1e2c40c85f308ee030c01380b1015a010c19990c115a5030e6a7889f1ab1028e002908700aa000c00494fd24e63704625844f0066025c0278aa10c9642cca73858f0dda0954071810d2a7a217c6b28d51224a07a4a25813f09de009c14584350486467ca5684810f3e16943fc83f481331ddc24084e480ab002400281f5009e2a84325858f0c8e113c302828b212a1bb492a9289094e0acc2dd85b922620c9c1898dfb24b2497a004c005009e2a84004927306f20154a6e924508da0abc32580990c8d0156002804f0012191c32586ed06f249cc84380d700aa36146d2954b049e104c8438daf1b4a172c61d8d85089e163c37694850c161c742818aa1021a54f46a680cf10420bdc05780c320da2c6c50b8b99171218949458b8f022e16c45cb833f151e21fc43586e10d761af4360871b08e62db202ac04f000a421c323864b0dda035c221953d01b6009ca73860500aa09dc13c92551b0e36442d285cb273501560278005210e002493986470c961bb406b84432a7a036c013810d29ce113c2c7948506f2140c07680a3185e361c6c68d5d0b9613bc09f808b01ea04bc02a80ae825f013c0198647089e192c376858f154242cc125906d10a616940974055821a06b402a906d15122f645e38bdb06f604c45d681cf15a1028e002908729ce013c323864b0dda035c221953d0146036a097d28b29d2045c3af83d324fe073c87c94f6822f133c3598c4c81eb163c3a1871b03d20f9c0b68481261503b60518d9081b703d46ac40d79b4e36246e28db30a5616cc12785cb0bde213ca9e87af08f1033e182942905fa0d0432b8ce081872bb452485cf19fe19949d19156815f06f402a906d16f902660ef92250b1e1bb427a83d30e362b32004c005210e4ebc0028009010a02bc904804f0c96421c221807f1a62093c20a82790b3a) (ReplayFast.packedGroup 6 0x53c8f440a382f200148d9821728e6001401d8315043602ec62b85ad1efe3a1c20980a28437001401d8e37082638ec0518de2817700ec18a91e9026e111c10d82251efe02ec77c42258826044210dcfe1019e3fda10bc00500760f8425a85651ff2315c8d191e302b244041354179800a00ec8d983151f0a3f8c1248ff308261b7c13f81790c2e3ffc42b91a323c641340ac814f02da3aac9b48efe8333421c83a93791e5a3dbc74a85ad1666012e323804a81b30bb40108d951b5603640cc8da90aca00ec69a8459088e339c6d280cf1b5d066606c825b007630ec11b810d0b1a42cc00c904501fb07ac0a8823e81b300841f08867033200846d58d85007608dc6d48565134e03f405d885d1ac2419406c83cb029612048eb8d4c8333219c6c2803b046e056c086858d1a9a0bdc13f819917e22e1c59d82d705fa45bc1e881ea8333361401d823704fe056c6a682f71a6a015c6d58459088e11d42b580971b62105c8d18da502a20f946b084ef033236ba10acf4300fa38f20cfc21b1c75044636f832881fb269c0cf4069a40e0a3c20c402180d20014112802100064b7c03680fd010204b402ac055000a01b42b984470b560442010c02100d20014112844725be01b4040800525be01b461485351f5a333c0968fa9069e115c23b807d102e389c3ce846f05de4b94892907f1dd2546c0b69369260a3a52010c069044a008400192df01fa1054002806d01020154002834f00da111c23b88170fee418c16940fd800a01b4040807d1c59033600283fc817b0014263402180d2001411280cd25be01b401080810259008696f8005069e01b401086df029202f2066c0051e8202047d64069844a085c0668069279203f496f9207051e0a5c036834f03e701f409b803b088e106420682151bca16ac22b811188ee205c41790f5063d03f69e492df082a41bc217842b051e481c01d8447052e01b403e8e471bd2115c01393b70fea1fe43ff881908ee158c01d8c7f056a0bb40b284190576412407e8111098a07cc195819b0ab10aee96f803b1c8e00aca448e5e842b15cc22392370a9e1fe4210937c80d3033410b92df00d20854036834f05761b7c13f8149082a3cea15dc5ab05c200ec22386df02920a4c05e82770576335c03e8e1d05ca115c49b83c6857701f41a24215856a0bb415b840d1a520852159c10d056a0bb415b83d523c6504c0c59377111200648cd84db06a60aae7848304842b161c0869323056a0bb415b840d0b560a4c142946f068a39ac02b845d09d209847484069a5be03342d5803b056a08942238415042a01f47108c7d18f6391c83184570ffa21b43b68e5f0bee172c0349212855305247394221872a01f479240cd842e0894066822125be0a5c076c06d240e0a3c12d86df0552335c7ec823b073203b4092915514410aa666d9206844300ec71d807d052e3d0210dc07d1e8107860b291e8833f09fc30b40cd842e00ec15a822503c2033496f806d069e026e03e8e3708261b7c03e814901360baa066c10d0b0e03348418159044103360868587264600ec96f82a9056a0bb415b840d088e067c23b881721ea0334051c44708ee028c40b8edb105e0f1a0cfc10d0b0e4c8c96f819f1d0e3a94737827f0b5a0f9494e8eae833f15c4086858726460ad417682b7081a4b7c01d819f0902086ca1482fd060a1a5427083cf093a45bc0b68f6d0ebe3f9c7218f0526e64af49b4421b821a161c99182b505da0adc20692df07c2086c126c3e100760ad4126421b888e0aac17b827f0b5a086a0cfc6df07c2067ca059429060a1a5434d8beb15f6179c5f3419f888e00ec1f082b5033e093617593cd049a09fc10d419f8dbe0aac17b85ad1726067c5c042ab80ae3dfc76d802d09d24bb47c440cd819a3a1a154c45708ba38da151c2f716f507861f08217056a0bb401d822519de38ec62b807d1e82085401c91b104d603fc0ac937703c109ae7c1827f1d520bf417b821b850a2c6210bc26b0076089410b821b0dbe4b7c036834f0bae103c6948cd308fe0a6e9e48a5481a3161c08682b505da0344822916f27da07aa10bd2df035a09ac15a82ed00760adc2068297042a1b7c10b42978b0e07d49e4823f0732061c8b7421783a616ac14982171b22499c2d583e3088e54ec42b885b19721fe46ae94671ac5085e6ac8879042d09ae01d8237044a36bc6d492df007634d422e8057056a0bb42238da523420adc20692ed019e13a42b88d611b62061c8f1424780fa01fc73a4225844a091c13582970536000c15181af810206ba151cf3900fa129214dcf4701023eca14bd4f9052e000c228805f04ee4b7c036808100fa38a470c89b1058d0a5e14b8f2d00fe04cc7054297810201f40998e2684d70894123826b0006131a135cd73026a020419a42678c2a347c1fb42558b563eec12a82c7004e39ca123d2df048e55fc123822500c208949e4803b00da3004a7385d70bee172c11d81d120920a640158bd2848f08949bc824684ab524c42d87f9088e0fcc163807d004e0d12129c35323d9094624b8cbc849b4ee470d424780da00ec600807d00c2175c698827f2389089696f822483e707cca2192a528110896002822504b642cc00b85a10487006411fc25b2a820a0c07686650b36484211dc25b2a820a0c9529130844b001415a81ad0a0608560369273000a))))) (q (q (q (ReplayFast.packedGroup 6 0x22c1cf8011802a12040f693372571001e00380551966004415a800507d9004602a8cb3000e004404480551966025c00380671a7e0c7405180b91bd9028e02a8cb3000e025c0338d3f002255fc72e83a105a9025e03e801080cf004402a8cb3000e019c044c07d1c61019e00880551966001c033808900fa37b497780551966001c72582c30ae620ac16a408980ce015420a80550ae652fc21094fe80cf001c02a8cb300fa34fc9bc8e5c8023019c008808900d2028c20b806c8113001c033801104b635f46738db92166022404b93c91aad029e2c3935e81430cac08482fb099e094a04bc0071b96015404f814b020a03446e7408984b604342c683e901d9004603380970022001c02a806d1e52105c97783e11b4606f474084150545004602a8cb3088646cc20a80a1014e004404480a9102e11dc22d845708ba3932054c05500521fdc0ce4089a366043402a8cb30886001c2b180a91d6e02240168dec815304e40ac946f2a920362044d21306c5004602a8029000e46cc20a8cb308860bdc244814b246e02a42d387fd0fea1fec3fc87b50ffe1e2c83288190162145c8dc80870022023404480ab067603cc3c89099094602ec0a791432346061c81b40bb9e164dcc70040ab80520824107827723ca04c2053d1b30142001c02a8415021a3e3c05394731d1d029e00382c308ba0154221814b29fe02a408285631dca4c8c7d140a1800e01548438cb3088640447ce8e5d005a484c8194097800e35f40038d8f00aa105422195270ff220643fa87ff196634fc04b8dcb2372373c96f80a0812f001c6c78055082a110ca9387f50ffe45ec1f08cb31a7e31446ab82f7012e105c050cdb9284e3752033c007000a3cda02ac00700aa36b2030c40d037901560038055056a00144064055800e0b648ce91b3000e3ec40338cf3063a043402a828f2acd01560038fe520020434843841b000e3fd47d882d908ba33cc06785630aca15c47fd900328e64c8c95f8285085610bc21882b2804311b415e40078042001c65980610142029c0558447082a01f4a8088170fee4edc01380bb082a020471685df00a902ee22384152a02205c3fb93b7004e01f404090751bc102ae010800700c2029c05580a11966001420a85ab01763824a7c8e112372205c87a8ee2817716ac20a80bb000a01b403f83fd25de46e40d88e748157029c22c80a119661054060856d00fa02ac0408e188183105422c8005018203342b280ab1e3a01fc70340c1800a02ec17f8e0881770014183800520ea091a053ccb3014202ec03e8081014d02ee0028a9a8143028415a82ed196602ec06080fd017241bc228828f240e035c2b28ce703e601b206bce7d00fa37a2060d06f08a20ad417680c1017203fa060c5ab082a0a4c08040bb817611641f08415014232cc0609379025a02940ad80ab0442035c088415b8ada4bbc036412d88b210540968565022202ac154412d88b210547458e7d0ada02aa060c5ab082a111c013828d276e1fe440c950100da4de4792841704fe0a1459840bb882a028415a8cb3017603fc83a81010dbe074c060807d1e4d040672d807d1eb903fe6f5807d1cfd02ee9bc80ba81cf09fc244814b009d028605194730141036607f91972072132400b810124c902861f080a12366421c65980d9082a47a409b8111088e08e474540d9804e4edc3fe87b50b56421c95f828523d210c40a780d904fe0bdc1318b1903da0aaa06cc415051a3b8407383948143028c20a9087017651cc05040bb8b5610541498f9b10f240ba050ce8d1a523b0a030c007196602ec0038cb305da02f40508021000e32cc03080d9053603f62d58415088e009c1f987f919ce2064a80806c81b334f403e8d7a814303f406c80612a5210340038cb30042028409693c902b504b6a94840d2366111c096415b9aa634ac273805704c23562096c5ab004e0a341f98d3b1b6a1fd43ff94271b9903f6030810d000e32cc010858d02b603b68248019073203f206cc02100c204348248c53208a03646e480070b5654a420682932792355206cc061021a412400c858d01f901860038cb300c202ee15a80bc8157111ca974061800e105401080071966018405580a10176418c3fc8819237221e46e640bb9b1634c4273805704c23642055cd8d03ba3722030c007196602f40558007196602ec20a844703ee418c3fc88192a0201b4977806104fe095205dc0ab000e45ec6598021082a056c22380d901761b6485281d3102e35243fb950c81b3056c0d68d311836305c2e480831a5600a4831827f03a6468c3c087fb23261b5409b81510f1617e421d8d2c8177056c05d88791bb2056c8d181511ab2039c6b640bb9a92364c07391a302a23572055c0070042363420a88791ba1001e003805129fa026e15a80050155014615a800509ad001e01080d9000e014405d80051f5e3cb47d6809b000a09ec79640bb99ce00ec05180ed033d028e12d8365048642ca028c007088e421c228906f1f5e3cb4028809ba9fa09a2028d0871e5a04b4a80881725ba41d418c400783320f8422380a3000e3ebc7968f6f1f5a01f42d684e71c4e53f47d4812d2372205c3238fb313ce08c2003c199014600ec10a819f0aca00ec36f809b0072105c9778051037a092c003807d0499001e78f8da31cee09fc003409b813601b2051c0050146) (ReplayFast.packedGroup 6 0x104028841729ba4f745b384b3000e425483581c280a30144010404180a6105401f803300420ad400280010886116c02892df082e11b402093dd282e11dc24e8817102a1fdc40895270bb635bc02a8547085a357201fc021056a018a010c00724920004029844308b6001c010803b000a366c6198d71082a0e842b98d4b08ee205c3fb9527037e360a010c00100a6116c0088d3b1a661054010825b007e4b7c33d909b008253fc695403f8042014c0088415000234ec221845b1a6e00fc697834f074211dc6958815020e1ffc02e9048807f004469b800700420a4412d8053082a000469d845b216602240158d4328c24c3c337402180a6004420a80011a76110c22d8d3100e616cca938d3d0ffa1fe496f876d103234dc44f94c70cde484c125834f1a8600ac81c91e327da468a00bd4fd09ad00060008081002e00ec0028007089e01b4302841708da075401f93dc8003001c924801700760014003860b063a00046cb84170041000600b803b00a610542218059102e1fdca938d83102a1ffca30800107e61694953800680b300ec0028d711866001c227860b063a531ca8085771b3a0fac42c401780a6016415a80bd01020ad4002800700da019c942815f002d019e15a8005002210542218e0709c641d46ee4063800a04d202cc059000e4b140f1405980a600446998059082a001c227844308b6004408f8d430aee11dc40b88150fee1ffca938d3104b655042d283f30002009ca308d2b213634da02cc0111a5e020c0088007089e34cc08f8d43050e3074029860b063a1e0c3c088270f7201640fe825b19ce44b484a9541050244c469b91ad075e4b2c152855d24d642bc3108b2a80b3004420a8443000e182c18e8d31025e314401495270a6a4b7c0708d2b0fea34dc69682f70ffe484c0339269005e21c2029c0590076014c04080590076001c9248d9480b3026c00880071c4e4b1469a4053800a001c9248d72806f0a1c92882cf01e1004603f8010802f00e420b8079000e0a54305831d00c6042c21a843724aa16ec2dc92570ba2551c25580dd0ce2076c3738053291612ec989864a80230044003907d00b201946d0956300b2001c6d7841500220a4412d8c5f08ba182c18e808923de043404c90b31bb2373400b8037006a41142b882db29fe356415380a080b301f40088065000e41f405e8011000e41f4305831d04b60a44673806d216602240868019044e023c02c82fb00ea41148f682a705b501d6222845d1886318c2b880ce80b30044003907d19ce0a4412d80892a521034859808f00ea140c04b80d100b1025e222845d29fe033c6a740758022001ca408da51b6215c403a408f800e004483e825b19ce42cca94840d00561174305831d012e026462794811b6a411403a94270ac6023a04cc4430022001c12d829119ce42cc8b285bb0b4a00641139529081a46b41d9802b08ba182c18e844f0b1a0fa492f90bd04460c5c16d916f0c4237ec14c816d0a5202640354097800e0044a94840d00561174305831d290230ec6d48da5208a1634a13808fa2de201c0b685568113190c98c401180fa0042024c4b1032a03e2020c20501b500561ea81888023005402480110082019409a40498022010400392c51ade35cc6bd80491af201ce221841500e5012600392c51af6001c22792c51ae6110c0148383023e3602020c0050092043420b91ef25e6010202acd8b1a921054069404184ae097c01c841700f2001c305831d0c0a0a1c92882cf054e010444492270966075caa34049800e00149628049057201546d78d911b9a374411a8073a9c646e202ac007000a4b1402482b90112539c02a808f1b6a549c87f8072811f001c00292c50572560202ac2b908ba361c6c580551b19022615c845d1b4a36a46d580558aca033a024c06508e21634002810d000e113c302828703be13dc090801921660124288925b2751012600381df09ee0014143812103f613d4302858d021a113c305831d0d1a4e6406193a3059e082a008d2df002100569248006802301b4003860b063a001415b840d258a0054221801100aa361c6dd8c431b6a549c3fc8819168e0a1c0248dbc80ab004400a8443000e182c18e8005056e1034962845d00aa36446e68c5f2a4e1fe440c866f1bb20a1c02440558022015400a4049800e182c18e8005056e04340244055805a110c003860b063a001415b810d258a11740329213019e087c61785711b260a1c024c64323c64c64024937680230054003860b063a001415b840d258a019419c844f060600446c38c431a9e00a417b8605050e03840448d62802301940038339002a110c305831d000a0adc20692c508ba00b40088d911ab200a417b95270fea1ffc1ff849d01c201546b6848100cd004600a8007089e019419c84430c160c7400282b7081a4b14302828701c20042044c06709024ae402a86e7266e12a49074067961642341cf4055800e113c002811f0c160c7407082870c0a161c08692b909c24cdc86d80192165004601683e300ae484ca138d491aba2004013808b0fee00441f84015800e182c18e8005056e103408692c508ba01946d78c3b1b4a46841f2942710020a1c00a82b91b52033c2b88db10c860f548f19319014e4dd200ac007000a0a1c3028787258a361402b80650c160c7419c844f01c235340478d6105ee)) (q (ReplayFast.packedGroup 6 0x7cc016810b023606040d0830903ad046e06380ad05b9042e06381f7018e0604063802d052a0932063d249009102de1638220809301f40248801021501260248027091211243fb930107e1012602480ad0222046c113807d00e608dc03284c725be041c32180a9005a0a54040825b20920a4405b404980921de440181428093085436d80ad0436052408885750a060ae40ec87df105a144c2748217012602b416082150db6086c1e1814904ba01cc11f92df020e012405480c7018a0bc41c8838d04ee0d54a57816d03361b340f3425d815a086c10a85030572120412e882d03b31ffc0a1c10b00f9048e0168469042e0afc274816f00f651ac03a882d050e0a4a08dc07d046e4b7c08ac0a908d2015ca738122821f4b7c054410b846e4b7c91d80a8815b037405682370216085c933811129b20244054410b81ba08dc039823f015a112400292df0152539c01692b7242604440d08080821347cc08d829923ed038e1aa811525a9037600294730212161c08780dd258a036206ec587021e0424056813105da061c06e80e701a641bc215842f05ce10c436f85f704920b8c071410983b213a42c3818708d202b422483e300ae050c0848d1b258a075c2fb82a10fa61e9442b810b02da45ba086c27f2a21042e08e83551fb200840414109a8e60f541e483cf03b204c417685030212042c36d92c5021a41148f686f70c8a4ddc1668b6283b302b409882ed05fd061e056813105da161c0db94730242076408792b701ad043e0c3814f021e456465392cb2b1d04c615a8004824748ec0918800815b161c188844100fa04c407f845308d206042fb80052366043415b8179264610341f2802d225202b407241a788d2069c035410f87aa043a188c005257e01f2159c2b505da0a0c0fa82b28407080c628430f89ce51f2106c56f04190c362488b5e86170c0c301429b84e6007492e418d854e0a6c82786b703190c26a44841107690c1e148881f24f50bfe0ec92b680f30ad41768417007247bc03c91b685530aa40c042fb84422f240ed42f5a3460012100c14d020622c410091d923ad0b0e04d815902b605cc0c08065014a0f840d182d304fe2a42064c0c924420b0ca548aa285e70f8c22491de85df2ad455b869122aa170a175c0e701310ba603d815885cb0efc36f838e85c716940bb42e180ae13a40b78b12846701ec0ed402f805e08ca10ec14504390b7e00282c080ef01dc0ac42dd83b60b6e03d81d285b303e409080e700fd0b5e20692b685ab1b6436f819c85a716ac2d6809a83ab13dc0ea42c780f606da115c7e904550b0e0649221289102de16e80b705c50b0603284c6857f04f410b42bd8a061ae4113402f82de00ba15dd04d281a0a4a0d0c25b050607d40d082b384da53d42c242ab8b6a4a3413f884a8553036495b81d684f7112c13d404f84fe013a152c56f1939001e208800684a3162c128409d8c120272151c535008908b6333843c83f307e493e4229845248cc11642a1889a137a13dc3e308d2015c2fb827a85371d8c9178764852f00b414ac44924250a4e3ba904d00d6165408e427b90164a32135c7dd06b508ce1ba818881a30a1c27c407780f606f2017c17301a100462d980290b9611842fb844b000e00449c6921310a618ec3de83a3046600bc03b41a183ea0a0ca7a81a1054e0a942ee41a183ea0a0c0d0400180020c42134c001091d098600084d082ff00040bf425f80022c1a12bc00123090956000901684a700049ab424d800240a2124c001192d091e0008d1084870004684423f8002311a11cc001188908de0008dc4845f000462442278002370a112c0011a0d088e0008d02844300047ac421f8002344a10dc0011aed085e0008d64842b00046e3420f80023452104c001195908160008c7883ef00047cb41f3800240220eec0012045076e0008f5683af000475e41d380023f1a0dec0011f5506de0008fc8836300047e141af800236fa0cfc0012039067600090208333000480d4195800237020c4c0011ea906060008fec82f300047ef415f80023fa20adc0011fd505660008f3e8273000471c413580023a9a098c00119d504be0008cec825b000475d412180023afa08fc0011d7104460008d5082170004760410980023232082c0011cf504060008e9881ff00047f740fd8002409207cc001203d03ce0008fc481e3000479840ed80023d4a072c0011df503760008e7081b700046fe40d980023c4206bc0011e25034e0008ede81a3000478740cf80023c32066c0011e0d03060008eec8177000480540ab80023aca054c0011b65029e0009004814700047db40a1800233ea04dc0011f0102660008f94812f00047b9408f80023c8a044c0011f25020e0008e88810300046c4407f80023e6203ec0011b4d01d60008d9880e70004625406d8002379a033c0011cad018e0008e0e80bb000472940598002387a02ac0011ca1014e0008c7480a300047224041800234e201fc0011ca900c60008e2a8043112c0c04017800200146bb4011800e4e3423085cb0bee18ec1d1844b242600b401882a0800f16ac225822e800300440008081007600140db4001802200ec00080e5000d00460008011000e35049628005035e38ca000c021056a001400b803f000e41f402892df00420ad4002800100a602040088e111c0e01cc709403f807e) (q (ReplayFast.packedGroup 6 0x662d6827f0c31004e0078049032a002c23482150dfe004c11382bd0dae18fc43290f50b5a54ea009c00f0092065410a856700161bfc27384690a06015c31f886510d221b443186db28061ccc03a82870c3e004c4a282b90fa9004e0078049032a20bc281837d057255d2007c0910032031c0ee8043009e075c24480350052003c00982f7050a02848f280d8814305ec049c41f073d010e00792c50032060201ac0190026003c0218034811f026c83e8180808732dca3881f6806b003c0098019006a41f41b2952b055100d60078019258a07da00cc01301ba0064021800b0bee11a402b8035009e1b7c226812d0106139c04b404f801e51cc0094019801e004ca3980430032002c2fb844d0026015c36f809b04fe037404792a910ae0282021c00f002651c41b2906f08620a3c30581f5080d0066007801300ca0f8c06e8019051e0d9483780e508621b7c1299491282207d484783af0356240200cc00f002651cc00783e3013609fc36f813505ee0a144a08193124d004e00c8013001e140c0f0401980860524009800f00324b140eb8181018e0774273856925b2184c206806903ed006600785030c161b7c00c804f0dbe002c22682d3011e4fd4419855f2a75023e0ad82eb0259006636f844d0016006409a85ab2a76215c3ff923b25be02aa00cc6df001617dc00792bf086200642d58176809f47a412d81428033113400592df003205e4206802d272a44a414c8801238643d4052403581ce00d404c404382b2004c082800f001611a402b8043031200d496281da806b139c22483e30bee00d2021c013020a12240a58209001e0ad4176800b018e013c047828f03ea09b411d8ce70036010c256802b0611004e048800b08d2015c009814903b617dc049808f02b21b7c22682ab0a12025a049c013026e481c00740138122003c15a82ed001611a42818057002608240ed844d0dbe024c28284e9034217dc0478159012f0f8c97c810c8127076c104809302a60a1428082b30456046c0474013801e47a40a98091001e0ad4176800b0026091c0d080c7257e4bbc0fb82c3088256040f940138122025c0b7800f001611a422685f70dbe004c42b80b6817316aca9d40b7856a0bb405c80a585a654ea050c2d30c39025e00782b505da002c12480d9089a068497780e501a656040664091a58a003e04b807b001e001492481da801f001404b800b1792215c41b888b10ba419436f80a10bee113403d829d0122140c03280a50312095c00740a1812e01ec00580a125be12b40ac80ad84fa4712050c131012f0244005846900ae49240e9844d0bee025c0a980c109d24bbc0518231100248ec0de4097a492074c36f844d23d606f404b83e304be0aac086848110ae1f4c27485090182024c0644091a492001404880a1046601ec08280e702b10286048810103a6039c0de4091800a140c0488097014205948f540a1800a02440e986df012e03c42818065051207d48f5805f070a050a048c09110ae21748328233106e002c14e844d0bee1b7c03d888b020a052c007818925be4e34256400f8eea11a402b800e812301ec17d405b8326498c319400f89ce4aa4289800f0a7e01aa01ad2c30ac1002e01a824d046e016c110800b1ef6035a02dc2c7006a09349628236806b00d4048800b01ae08dc28180650142088403d81b701aa016a050c0910016035c36f850301fe01fc16c869f02b900d6005803501ad024600580d7012200d407e40918122028405640b380f6001411040a18016035c11b920702a603fc090828d081a01a2048c0a1046d002e11b800b0122028683e824c81230244090808b0282028407e88770f421dec0bd8467089a02cc14c806b001e486c30680fe81670244090808b0282028407e88770f4a119c11b800b00ae02cc17980fe816717d48a240a18122048400584e9046e061c0638221089a05bc8ff87a10ef64b7c05d83e508c601ec9c982e123ba06da048c0910442002c10f823700f602e40db409180163e4411b400b81fe024411b800b28e60012005c07f014209342da800b01fa05ec089806503460884126807f046e140c03d86df04fe06dc14282ee8143024411b80a1044201ec96281b6814332dc11b409180fe048401281410116024407e88770f3e1e2407f8489014102b600280b681430bdc0584091824213a411b8187018e08840b791ff0f3e1fe407f85b523a9002e07f807f015a088401a80d702de031c22680490dbe024442d87790f3e04349fb9415084617d400580e300f60a140db4091818e1fe483192df046900d601a80ad04420b1c0488b5f015a08840248149018e1b7c107821f0c16140c159812104b62b7489a85a505e21a6485e858101fe524424480b316722ec454b81b3024a2b52048c1f500920a2410780c70c16140c04882b3293e08a2048c0ad016d00d60568221009205240638503006a016e16c80fe806b01fc36f809302a603fc02785b50902032200cc049050a006402d8153026a4b7c03480ab052e020a00cc049050a017c21881f90856016c15a82ed09fa0064891929706ba049c51b92af006a4c8200cc049050a017c218805b056a0bb40cd812504e6006443a93530142024409741439fb22b7489a81250d324a9485e8b391441046e13f8a62821709fc58e40af8b0202bc33840c7a5be031c1238d0f049a) (ReplayFast.packedGroup 6 0x8b433887850dce4a1c1cf40378c0a0a1c0fc858d01a209bc15393e6806b021410a800b035e011c10d858d089e01cc11b823f03fa00d41819137060a044401282f7009e1814143920903f2081c05483e500b6038410b803903da07fc068826f04e600dc99b8aef0532410c5758721008500e611b846900ae022c09f876b0ef21e7c03580390231016e5588b17031606442aa832b163e0f3c3948b14809f00b40874035832a002c0d78047043616342278073046e08fc10a86ff0546181414381f90c3e016c0278151290a4cb404e81850dde124401a80ae80b7065410b84ef046e085437f800b035e011c10d858d08d207f40328605050e187c02791010672044417e8025011604fc17b897910ee0aec0848a770f3a1e1401681cd107202c4054854d0902105c9fc404f8c0a0a1c22781fd03ca04440fe82f700b62b22023c23700ca06b402780a9008e085c0b78085042a0a1c30281f9012206540d1861f0dfe17542e58ae0812318141438085042a011c10b816f035a002c0d7844f00e608fc18184f10786024424c8493031e4ae2048c255001606bc0fe80650222058424682f714da30dc51d40858016055c0d74047801606bc27b804f015201cc11b823f00ca1814143815703be07e410a847107860c0c18685d5008e52b4945924e808f08fc039830d0b9615fc1818157042a0a1c302844f03fa02148a680c302aa0444182804705ee0b445b940858b961b9c85d80af17722fd499e8cbf181e1c941fc404f835a002c0d7844f00e608fc0278085032a05cc30281d5050e055c30f821507864a4c0ca8237042a1bfc0fe806502220bdc0489263032652b2048cb790bb22b22042cd6b089e0c2c61f404f801606bc10b9209001606bc02781570429013e0ca823708d20834977811080934b7c0ca4013a492004a00ac3dd14d9004e009828503a6001411940138016067c228805e801f003c00982270016067c228805f001e004c00a81db044e0a3c16d4015801e004c113800b210e067a009c015000a41f400581af00fa0054032823f00e6004c024953d0222009c227858d290a085c045912d212a0ebc929852909024e6409b8605051618cc2d280fb06aa07e416782d1209e07a40b681190f3e1fe41fa840d060d004e2c69095225a0ebc0fa828b0cd60ecc2dc8013243e060c1228151006b0b44a914015a12a019400a83b30b7255040c14015a0fa086c00581af00e608fc0328049002a15fc01a4049838e0a2c30286ef0dce504433890e11ad62d7c2384015a25a42541d792530516113c9cc80150a520d7c8794035a0fa002c0d781c700ca11c403d801999ce01d200ad0e107024384a0281ce802719943039210801f002c04081f70112421c13092c50101002e00780130226140c1348019006a003c00a80a90092065400984e7001606540bd802d009e201c91d807c809f11a43bf87a500d6047401cc29906aa021200cc019006a003c00a80a9005a0f940248195002605ec273800b08d2015c11382bd0bee46f411882a110ae1ddc41c87a500d60c3c9b48299042a04441ea8591020607ac09b811d0dbe0d549f7808104fe186a00cc035001e005405483e500920654009817b09ce002c032821b0ad204f401c811126d2045c3d2821500320a8432182268073003c28182b9001e01f40078015001600e408a82268073003c0058015015201240ca801309ce086c09e8569006a0ad401683e5022611a428180570c16048c30282870902120c2438107007210a440986590f421dfc071956a8073019408981a3032a05ec11c822f08d217fc2fe87e70f76059c0628a39010e0a040148108806b003c16f4015801e002c0248195002605ec977811108d2005411385f7057a044c28187cd006a486a00cc1130a0606b40d1816314810056007800b00920654009811302f64bbc088936905be0a1c234879d10720c3c10a84e7047e140c00a821b0ad2024200ac6430b2205a400a401780f6005a009c00f0a060ae40078049032a004c10d8173042e002c23480190eee1dec417883b15e212740278039082e4e4421681111a4e01f2027c00b001e01240ca84e708d2013c02b80190eee2024009821b0ad205cc3bd883b0a9218dc3bc8803015200b420094e700f900660078013043601240ca800b00f601d400c82270ad205cc2738091015200b49c9829900fa4254909808081234bbc6738111010201f40a38612809f003c01a4019801e00d40078013043601240ca800b0bee015c22692a929f5004e007821700260204005800f0032089c2fb82bd0092065402b807d07c604542d592a90fea47548e081108033003c0248005032a139c039807d0032085436d82012a820e5c0884019800a0a441ea864321dd004e00782170016004c14c829d001e01d40078049032a002c02b804f044e0af42fb8018809f003c024819509ce01cc11f800b0c0a0a1c027808524a2187c0fc821506ba0d7c37f8567209e085436d801d03fa140c03e85b30c0204440a6839d018a48346044013801e085c024819509ce002c00985f7044e001402782150ace01f42d980730c0208040884043815217542e58b61059e2c22009c00f035a01240098043002e013e302859100e608fc14383d50c8607e40c682870c865452021c00b001e089c15e8049032a015c00cc01910ae4aa401ac3e300f9)))) (q (q (ReplayFast.packedGroup 6 0x4031800d00b20104843836528e2015409c806901b60b5c036400d8002018c0008011001a00fa009c00124824b7c02840118022000402a813901ce0104a39806c802300048438040801f039c09c400d80024b14020400b8016067c92481ae8017000430580551966057a000c001001a0ad4005800500f603b2000c00100260032000c00d056a001400082e900190006843800f0022000403284ad195603d2007c017001e02b40064017801a0ad4059401180f60032000c00d056a0004002807b03110036000800d003603ca006c017001a43ac00d8101003200b4008800f006a06f200cc019003700349bc80168033003400b80650cda028c00280f4802f01d400b801100fa003c22580a900020654027860b29ce4714909939504ee020414c825b2a15005e0008048802308dc0db9379001b002c07c800f001606c4006808904fe002c0008199001e4b7c05391c502bd0036005800d014e002c0af800f0c1610449ca829927920742006c00b00024b7c0cc4001801a0bb4000800f0016005c07c82250446090c0af81b125de029c20880110342022200bc00120ea00340008467001e002c11b81af00ea17dc9498203042e086c03e82ad09de0f8c666885704aa19648348373017100360068013856a005a006c07b056a0014000800b20ea03b2003c27f1fa50006005801902be002c00c800d01da001c00980270016003c07c860b00f606c400d8089000216d413f828507c23eec0308b188037003c225800b01f201a4673840d014e16acac14019801e00640038451001a004c01082210bee4b6c00d4021800e00849bc82c68043004c003800f0032112c1f184670bee53c403d937908a24b6c060401b801e112c1f184670a6a00bc282821d2435006600c800d00ed00669bc8006801b001c843800d0026119c007800b01f2033c2fb817b2366029c09f83e502be112c90d400d800a001c0068535001e182c0058c2506ca03e40ce80890dfe006c00c8657050a1c4c37b827f16a5006e61282d5001d00660058089001e182c14286f7060a0004085400d800e053c17a4007801a002c0d780130032054403e800f000a08dc233926f234601e410a80a90dfe001a00cc21702f6003c11b85f708ce01f4156813f07c6486a006c00f046e17dc00984670436003410b807d055a0f8ca78400d843605cc0078237002614d403281b500ea003410a86ff00fa00840408019015200b40d3829903ea0a0c1cc91c3003609b436583c303522b3a00cc013001a085403e8021010206d400c4021801e086c2da8b32801b002c0d7858b09ee086c0b9800f046e17dc039823f0026119c29a860b00ae051400682510042020418282f704fe00ac01b860721c22944369807d055a170c2da809715862e1c29c9333172900de00581af09ee09442c581b500ea086c0b98073047e08dc29a806503aa11c46b58671006e48b41ae803904ca010c560812514e5010e0218ac9157614ec31c8abf08062b12021c535024a06a453b84b30a7629c201ccab1024a297201bc1fb001606bc2c5915704e60b241658b8b03922dd2015c081001606bc2c584f7043605cc00782370a6a182c03286090dca0d7c1f381d50da21204238870f00fa3a8c2da827b170e2b0c29b81a909662e12010c1b500ea0084304835f292100860da8075001606bc27b800d04a2162c007860b0042181c2de95408043019400581af036a01d429a821b02e6003c11b85f700e608fc009846703aa470ca488471053235ac338802100d61ddc3be90f50fee21b431e85c72516169403e82ad004e099c093887a804300ac11d91be801b004c10d8065001606bc0da80750a6a05140b98073047e10c4010800d03ea0a0c8e1949103f248b41af80370072291459682188073149c5798ae706fe2b941688ace806f29945798ab8801b01f401384310882003c11b80810b6a0bdc13f80370eee003401c81c10f1a157c9594039801e020413f807d0b6a110401c8236801b003c03e80810b6a002c0d7858b046e003410880398f62216c959400d82e6119c29a800f0c1600340f6806b0532071413a922d07c22fca01bc00f04fe01f42da8441046e43d49594021801606bc009858b00fa086c0da8075028a05cc00782370bee00e401b886510de43d43bf80212726020467380a88073003c11b87030e0201f41f18431088217dc11c822f05320a7c8e180810b6a008413f885710b633343c487b10ff213ac13181c1251a07c407480eb0916415a01bc42b043605cc00782370bee119c31e85c7006e1ddc9c9864d015100de00581af00fa0f8c218844100ca06d403a8535043605cc00782370bee08fc233805721ea202401085410a7202040fa82832386524413681f906be00dc2938af315b62b64559837f05a22b2a01bca3d15322cb4a5240358896009c01a40078bee172c003863a806b52242d5841125fd004e0058013023e0444843810480270444009800b023d004e03d93790201003e0078013044e00d403284c7000a00d600581af089e08dc0fe8047043616340428215006a05b40f28111006e06540bd86ff0546085c27b8151290a123486b862100fa16cc9dd4037801606bc023821b047e038401a816d001606bc12c80a907ca011c10d81fd03ca044417b804f060600942278073047e015c10b808b006e00740f681fb0ece) (q (ReplayFast.packedGroup 5 0x7e0de827d04f2023a000c0010271007600080da8037006c00f80070076001400e816b00660ae4013807d00e608dc65981bf010200bc3e4401d8036001c00f803b000a007404f816100fa32cc07784f72626008200ec01b000e00ec002821b0036009c00f80350062001c01d800500660efc138807d046e044401c8037037e020400e802303da41743e1824f20ba16cc3d782c5109e0a64922802a803b001c01d8005032a04dc019801d010e02d4094929b22ea0a643d1824b0f8a0b1201cc11102aa085a01bc00704f2020403981be806300c400340358036001c0778031996601f2017c417005b0254054402b8152539c99c401f8056006c08880070076001410d807d004e05141df802d0016122453e801f01020bdc17c8a6e803f001c01d80050056006c088821b028a009c1df807d005a002c2448a7d003e0f746598073047e44b484a81c3075e45e4835951b0d6e2a4a016c0070076006c03e8cb301de0ea4010c021042900ae00d807d251e021c00e888d000e5474013801b00760014659802b0016041c06582f1043601cc10b82bf037e020413c83bf005a0d5405f82b1055e458ca4b824f149500b626092188057001c00d803b000a086c0038cb30076001400d802700662234947808701de547411b8195042e00ac3d1883d034a3bbc36986ed054a0852015c2552535009e003803b003601d2010c64b0089006e0038011802e004200cc007002f4924659401388ca08340254011801a003e00792490301003e003803b29fa001401e860b02f203fc1f0864705a61754a36400d800e00eca3a81bd20fa0604002815901fe17dc13e94f902be2f2427694fd10ae056c0bc883703dd001e0098001000e0164008803f001a00c40028063001e000413e828923d63f6402f813706aa114402a8ee30fca0b92007c00d0179001e0008011007e003401885ad049e010400780070f45003e0008011007e16b400c800d0062003c02a8ee310b61fe400b400f80020034018824f0032004401f85ad0082001c3fe800e80330004008803f089604e200bc001002200fc0068031001e015407b806d25de04e49208050801f0004006800500c6010483a92dd001e04e2003c0010abe1ed4771800700a9004e0008011007e16ac09c4007800241d4003806c8023078c006c001001a0102007c06d01b6004c966805c801b0004007800d00b24b1401f827f26f2015409c86df1dee17dc033400f8002003c036813925de1044028400f8002003402c92c5007e003c9bc8054801f0004007400d80020814029800d034201b2006c0012afe0154962803f0dbe481c12d800d035a027c0a18164801b) (ReplayFast.packedGroup 4 0x32cc22980028043006c24080070066008408892c725ee0bdc012821702da024a010c021035e06540138111001e06bc003803b090a01d2013c01b09024bbc00094e701bd00860a481ae802f005c0a292930221005e0039293000232cc00b801d85ee044200bc1fd2526006c24b83050076008427b8015003a005a010c27900e9005e00d82710042005a00ec4f703be18140378125003a082a00ac69702fe005200ecc6904e200cc00e801b092e07f400085210a4a04948ab9571255e01342e086350b662872010c033003a4ac403882af04ca4abca7685210a4a283c0268629038a06e4506401d832e0ac4038401798ca3b2c52e8521162e07140dc8a111562065c9574003800e000400b8001000600ec088801d032a349c41a87ab029215a496c840d00ea32cc00d8033077e008495581ca8043349c41987e30a0605242738569027616941178239022611240b68175004209dc145808105ee05f42db85a904820e2c04686c104d500860b586050c5e18cc14d86930dea1d343a78a7e803b4b1c001c021042e008400e800125f60074281834d000500862818001000e32cc1a680210222065496f94e7256d00862b48171202a044200fc02308f608f2000c00f013601f414480ff000200eca7e907b003e05e48d6864724d5003e0fe800f00f9))) (q (ReplayFast.packedGroup 3 0x1a007c081000e00ec83a92dd0266492404180d300fe004c04c4003800e002c00180110101000665980008007000c003803303ea10b40008cb3064606fa001c00b000607d400380330036000400f828b1965000e040808900060002005c00b001e005624c801a801f001c0008cb32492003c0a28110801f06b4005800f002e0582007c007035a000465981fd00364d84019803b01de007400a84350a3613dc28c8a73001e29b432881bb025628ea007c1ad0601002e005800f0002009400c802103290096003801b000200a40a4848100664c1c96b4021800e112401d8075046e4b7c016400f8042003c001c007035a) (q (ReplayFast.packedGroup 2 0xec00340018016001c0018001001e005c00a8013077e00340038213006600ec0d6827703ea071c8969095022201cc11b802308da0ebc8d6814501520f5c00485cb02c22a0200bc013077e00340038033007606b411b81c7225a4254145846d075e33fc05483d70b962c9a009c0070076003403a40118002) (ReplayFast.packedGroup 0 0x220004924821b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37113 : (runProg 6 (evenMask 217) (s37113,get4 s37113 0) p37113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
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
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h30 h52 h56 h66 h68 h85 h94 h98 h104 h108 h116 h119
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R (R Z7766 u98 98) u119 119),(R u1 Z3 1)⟩,⟨Z894,(R Z4717 u56 56),Z894,Z894⟩,⟨Z1788,Z5854,Z1788,Z1788⟩,⟨(R u101 Z2732 101),Z7065,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z373 8),Z3860,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R (R Z1118 u6 6) u21 21),Z5143,(R (R Z1118 u6 6) u21 21),(R (R Z1118 u6 6) u21 21)⟩,⟨Z2117,Z6158,Z2117,Z2117⟩,⟨(R u57 Z2953 57),Z7199,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z603,Z4247,Z603,Z603⟩,⟨(R Z1356 u94 94),(R Z5404 u56 56),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u101 Z2322 101),(R Z6594 u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3225,(R Z7359 u98 98),Z3225,Z3225⟩⟩,⟨⟨Z751,Z4480,Z751,Z751⟩,⟨(R u30 Z1516 30),Z5619,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2464,(R Z6945 u6 6),Z2464,Z2464⟩,⟨Z3393,(R (R Z7523 u98 98) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R Z7807 u104 104),(R u65 Z33 65)⟩,⟨Z922,Z5010,Z922,Z922⟩,⟨(R u37 Z1879 37),(R Z6034 u6 6),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2790,Z7089,Z2790,Z2790⟩⟩,⟨⟨Z462,Z3891,Z462,Z462⟩,⟨(R Z1169 u21 21),Z5180,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2188,Z6304,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7236 u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z644,Z4308,Z644,Z644⟩,⟨(R u91 Z1388 91),Z5443,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,(R Z6682 u119 119),Z2368,Z2368⟩,⟨Z3267,Z7402,Z3267,Z3267⟩⟩,⟨⟨Z771,Z4544,Z771,Z771⟩,⟨(R u27 Z1570 27),(R Z5659 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),(R (R Z6980 u6 6) u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3446,Z7556,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z977 91),(R Z5069 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1905,(R Z6067 u6 6),Z1905,Z1905⟩,⟨(R Z2831 u56 56),(R (R Z7135 u98 98) u119 119),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z504,Z4116,Z504,Z504⟩,⟨(R u8 Z1215 8),Z5240,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2256 108),Z6366,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),(R Z7271 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z678,Z4363,Z678,Z678⟩,⟨(R u91 Z1421 91),Z5494,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2394,(R (R Z6899 u6 6) u119 119),Z2394,Z2394⟩,⟨Z3298,(R Z7447 u98 98),Z3298,Z3298⟩⟩,⟨⟨(R u8 Z792 8),(R Z4608 u56 56),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1621 30),(R Z5757 u56 56),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z7011 u6 6) u104 104),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3546,Z7659,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3817,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1037 u116 116),Z5091,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1970 37),(R Z6098 u6 6),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2936 121),Z7162,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4180,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1252 u72 72),Z5306,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2272 108),Z6482,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3179,Z7314,Z3179,Z3179⟩⟩,⟨⟨(R Z718 u94 94),Z4420,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1496 u94 94),Z5580,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2434,(R (R Z6922 u6 6) u98 98),Z2434,Z2434⟩,⟨Z3314,(R Z7477 u119 119),Z3314,Z3314⟩⟩,⟨⟨(R Z824 u72 72),Z4668,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1658 u94 94),(R Z5785 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u52 Z2656 52),Z7041,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3602,(R Z7735 u98 98),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R Z7773 u104 104),(R u1 Z8 1)⟩,⟨Z904,Z4732,Z904,Z904⟩,⟨Z1815,Z5862,Z1815,Z1815⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7070,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1127 85),Z5152,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2135,(R Z6194 u98 98),Z2135,Z2135⟩,⟨(R u121 Z2973 121),(R Z7207 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4260,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1365 27),Z5411,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2336,(R Z6608 u104 104),Z2336,Z2336⟩,⟨Z3234,Z7365,Z3234,Z3234⟩⟩,⟨⟨Z755,Z4496,Z755,Z755⟩,⟨(R u30 Z1520 30),Z5633,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2471,(R (R Z6951 u6 6) u104 104),Z2471,Z2471⟩,⟨Z3415,(R (R Z7529 u98 98) u119 119),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R (R Z7815 u104 104) u119 119),(R u1 Z45 1)⟩,⟨(R Z932 u66 66),Z5037,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1888 37),(R Z6042 u6 6),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2797,Z7109,Z2797,Z2797⟩⟩,⟨⟨Z478,Z4068,Z478,Z478⟩,⟨(R u85 Z1177 85),(R Z5187 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2197 108),Z6316,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7251 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z656,Z4320,Z656,Z656⟩,⟨(R u91 Z1392 91),(R Z5460 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,Z6708,Z2376,Z2376⟩,⟨Z3274,Z7408,Z3274,Z3274⟩⟩,⟨⟨Z775,Z4560,Z775,Z775⟩,⟨(R u91 Z1584 91),Z5691,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2551,(R (R Z6995 u6 6) u98 98),Z2551,Z2551⟩,⟨Z3467,(R Z7643 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3763,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z985,Z5075,Z985,Z985⟩,⟨(R u37 Z1910 37),(R (R Z6071 u6 6) u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R (R Z2909 u104 104) u119 119),Z7140,(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨(R Z510 u66 66),Z4132,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1229,Z5246,Z1229,Z1229⟩,⟨(R u108 Z2260 108),Z6390,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3138 121),(R Z7290 u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4372,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1425 91),Z5502,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,(R Z6903 u6 6),Z2406,Z2406⟩,⟨Z3302,(R Z7452 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u8 Z797 8),Z4624,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1640,(R Z5770 u56 56),Z1640,Z1640⟩,⟨(R u52 Z2597 52),(R Z7022 u6 6),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3566,(R (R Z7665 u104 104) u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3822,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1073 85),Z5112,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1974 37),Z6114,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),Z7173,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z566,Z4196,Z566,Z566⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5321,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6536 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3195,(R Z7333 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z722 u94 94),Z4436,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1504 30),Z5591,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2439,(R Z6927 u6 6),Z2439,Z2439⟩,⟨Z3319,Z7482,Z3319,Z3319⟩⟩,⟨⟨(R Z828 u72 72),(R Z4679 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5813 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2663 52),Z7047,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3614,(R (R Z7742 u98 98) u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,Z7784,(R u1 Z15 1)⟩,⟨Z908,Z4953,Z908,Z908⟩,⟨(R u52 Z1821 52),(R Z5869 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2762,Z7076,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1134,Z5159,Z1134,Z1134⟩,⟨(R u108 Z2144 108),Z6224,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2977 121),(R Z7213 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4276,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1379 91),(R Z5427 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2351,(R Z6620 u104 104),Z2351,Z2351⟩,⟨Z3247,(R Z7374 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z760,Z4512,Z760,Z760⟩,⟨(R u30 Z1526 30),(R Z5639 u56 56),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u108 Z2480 108),(R (R Z6957 u6 6) u119 119),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3432,(R Z7537 u119 119),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,Z7836,(R u1 Z104 1)⟩,⟨Z936,(R Z5047 u56 56),Z936,Z936⟩,⟨(R u101 Z1892 101),(R Z6054 u6 6),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,Z7115,Z2803,Z2803⟩⟩,⟨⟨Z484,Z4084,Z484,Z484⟩,⟨(R u85 Z1188 85),Z5209,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2203 108),Z6332,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3075 u44 44),(R Z7256 u98 98),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z668 u69 69),Z4336,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1397 27),Z5467,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,(R Z6887 u6 6),Z2380,Z2380⟩,⟨Z3283,(R Z7426 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R u8 Z782 8),(R Z4576 u56 56),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1591 91),Z5723,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2556 52),(R (R Z7000 u6 6) u98 98),(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3491,(R Z7649 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3795,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u52 Z1004 52),Z5081,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1940 101),(R Z6082 u6 6),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2918 57),(R Z7146 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4148,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1236,Z5272,Z1236,Z1236⟩,⟨(R u108 Z2264 108),Z6458,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3155,(R Z7299 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z701,Z4388,Z701,Z701⟩,⟨(R u91 Z1429 91),Z5507,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,(R (R Z6909 u6 6) u104 104),Z2418,Z2418⟩,⟨Z3306,(R Z7459 u119 119),Z3306,Z3306⟩⟩,⟨⟨Z807,Z4640,Z807,Z807⟩,⟨Z1650,Z5776,Z1650,Z1650⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R Z7029 u6 6) u119 119),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3574,(R Z7676 u119 119),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3833,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5119,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z2009 u104 104) u119 119),Z6136,(R (R Z2009 u104 104) u119 119),(R (R Z2009 u104 104) u119 119)⟩,⟨(R u121 Z2945 121),(R Z7180 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4212,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R Z6558 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3205,Z7338,Z3205,Z3205⟩⟩,⟨⟨Z728,Z4452,Z728,Z728⟩,⟨(R u30 Z1508 30),Z5601,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2449,(R Z6934 u6 6),Z2449,Z2449⟩,⟨Z3339,Z7503,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z840 1),Z4692,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1734,(R Z5839 u56 56),Z1734,Z1734⟩,⟨(R (R u52 Z2672 52) u56 56),Z7052,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3619,(R (R Z7747 u98 98) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7794 u119 119),(R u65 Z26 65)⟩,⟨Z913,Z4988,Z913,Z913⟩,⟨(R u37 Z1873 37),(R Z6030 u6 6),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2776 u56 56),Z7083,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1148,Z5165,Z1148,Z1148⟩,⟨(R u108 Z2156 108),(R Z6286 u119 119),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2981 121),(R Z7230 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z639,Z4292,Z639,Z639⟩,⟨(R u91 Z1383 91),Z5437,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2356,Z6662,Z2356,Z2356⟩,⟨(R Z3262 u119 119),(R Z7386 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z765,Z4528,Z765,Z765⟩,⟨(R u27 Z1559 27),Z5645,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R (R Z6974 u6 6) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3439,(R (R Z7544 u104 104) u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3752,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z964 91),Z5058,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),(R (R Z6063 u6 6) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,(R (R Z7129 u98 98) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z491,Z4100,Z491,Z491⟩,⟨(R u8 Z1204 8),Z5221,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2252 108),(R Z6344 u119 119),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3100 u116 116),(R Z7266 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z672,Z4352,Z672,Z672⟩,⟨(R u27 Z1401 27),Z5472,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2385,(R (R Z6893 u6 6) u104 104),Z2385,Z2385⟩,⟨Z3293,(R Z7432 u119 119),Z3293,Z3293⟩⟩,⟨⟨(R u8 Z786 8),Z4592,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1598 91),(R Z5743 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,(R Z7006 u6 6),Z2574,Z2574⟩,⟨Z3528,Z7654,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3811,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1026,Z5085,Z1026,Z1026⟩,⟨(R u37 Z1960 37),(R (R Z6093 u6 6) u119 119),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2932 121),(R Z7151 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4164,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1245,(R Z5294 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2268 108),Z6469,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u30 Z3173 30),Z7308,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z708,Z4404,Z708,Z708⟩,⟨(R u30 Z1457 30),Z5550,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2430,(R (R Z6915 u6 6) u119 119),Z2430,Z2430⟩,⟨Z3310,(R (R Z7466 u104 104) u119 119),Z3310,Z3310⟩⟩,⟨⟨Z815,Z4656,Z815,Z815⟩,⟨(R Z1654 u94 94),Z5781,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u52 Z2649 52),(R (R Z7036 u6 6) u119 119),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3591,Z7681,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3841,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u30 Z1106 30),Z5127,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u57 Z2067 57),(R Z6140 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2949 57),Z7193,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4232,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1331,Z5381,Z1331,Z1331⟩,⟨(R u101 Z2313 101),(R Z6570 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3209 u94 94),(R Z7353 u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z738,Z4467,Z738,Z738⟩,⟨(R u30 Z1512 30),Z5607,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2458 u44 44),(R Z6940 u6 6),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3385,Z7509,Z3385,Z3385⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4708,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1765,(R Z5847 u56 56),Z1765,Z1765⟩,⟨(R u37 Z2706 37),(R Z7058 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3635,(R Z7758 u98 98),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7767 u98 98),(R u1 Z4 1)⟩,⟨Z896,(R Z4720 u56 56),Z896,Z896⟩,⟨Z1808,(R Z5857 u56 56),Z1808,Z1808⟩,⟨(R u101 Z2734 101),(R Z7066 u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3861,(R u8 (R (R Z374 u4 4) u6 6) 8),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨(R u85 Z1122 85),(R Z5144 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2122,Z6160,Z2122,Z2122⟩,⟨(R u57 Z2954 57),(R Z7200 u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4248,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1357,Z5405,Z1357,Z1357⟩,⟨Z2329,(R Z6605 u104 104),Z2329,Z2329⟩,⟨Z3231,(R (R Z7360 u98 98) u119 119),Z3231,Z3231⟩⟩,⟨⟨Z752,Z4484,Z752,Z752⟩,⟨(R u30 Z1517 30),Z5623,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2465,(R Z6947 u6 6),Z2465,Z2465⟩,⟨Z3394,(R Z7525 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3716,(R Z7809 u104 104),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z924,(R Z5017 u56 56),Z924,Z924⟩,⟨(R u37 Z1880 37),(R Z6036 u6 6),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2791,Z7090,Z2791,Z2791⟩⟩,⟨⟨Z471,Z4052,Z471,Z471⟩,⟨(R Z1170 u21 21),Z5181,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2193 u44 44),(R Z6310 u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7237,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z645,Z4312,Z645,Z645⟩,⟨(R u91 Z1389 91),Z5452,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z6688,Z2371,Z2371⟩,⟨Z3268,(R Z7403 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z772,Z4548,Z772,Z772⟩,⟨(R u27 Z1571 27),Z5661,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,(R Z6981 u6 6),Z2537,Z2537⟩,⟨Z3447,Z7558,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z979 91),Z5070,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1906 37),(R Z6068 u6 6),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2900,(R Z7136 u98 98),Z2900,Z2900⟩⟩,⟨⟨(R Z506 u66 66),Z4120,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u8 Z1218 8),Z5241,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2257 108),(R Z6369 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),Z7278,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4364,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1422 91),(R Z5495 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R Z6900 u6 6),Z2401,Z2401⟩,⟨Z3299,(R Z7448 u98 98),Z3299,Z3299⟩⟩,⟨⟨(R u8 Z794 8),Z4612,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1622 30),Z5760,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2592 u98 98),(R (R Z7013 u6 6) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3547,(R Z7661 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3818,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1069 85),Z5100,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1971 37),(R Z6100 u6 6),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2937 121),Z7164,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4184,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1253 u72 72),(R Z5308 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2273 108),Z6484,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3186,Z7315,Z3186,Z3186⟩⟩,⟨⟨Z719,Z4424,Z719,Z719⟩,⟨(R u30 Z1501 30),(R Z5582 u56 56),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2435,(R Z6923 u6 6),Z2435,Z2435⟩,⟨Z3315,Z7478,Z3315,Z3315⟩⟩,⟨⟨(R Z825 u72 72),Z4672,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5788,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2657 52),(R Z7043 u98 98),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3603,(R Z7736 u98 98),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R (R Z7774 u104 104) u119 119),(R u1 Z9 1)⟩,⟨Z905,Z4910,Z905,Z905⟩,⟨Z1817,(R Z5863 u56 56),Z1817,Z1817⟩,⟨Z2753,(R Z7072 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1128 85),(R Z5153 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2137,(R Z6202 u104 104),Z2137,Z2137⟩,⟨(R u121 Z2974 121),Z7209,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z608 68),Z4264,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1372 27),(R Z5412 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2341,(R Z6610 u104 104),Z2341,Z2341⟩,⟨Z3236,Z7367,Z3236,Z3236⟩⟩,⟨⟨Z757,(R Z4500 u56 56),Z757,Z757⟩,⟨(R u30 Z1521 30),(R Z5634 u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u108 Z2473 108),(R Z6953 u6 6),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3417,(R Z7531 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R Z7816 u104 104),Z88⟩,⟨(R Z933 u66 66),(R Z5038 u56 56),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1889 101),(R Z6044 u6 6),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2800,(R Z7110 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,⟨Z1180,(R Z5188 u56 56),Z1180,Z1180⟩,⟨(R u108 Z2198 108),(R Z6318 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7252 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,Z4324,Z660,Z660⟩,⟨(R u91 Z1393 91),Z5461,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2377,(R Z6884 u6 6),Z2377,Z2377⟩,⟨Z3276,(R Z7409 u119 119),Z3276,Z3276⟩⟩,⟨⟨Z776,Z4564,Z776,Z776⟩,⟨(R u91 Z1585 91),(R Z5694 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2553 52),(R (R Z6996 u6 6) u98 98),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3475,(R (R Z7644 u98 98) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3764,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z989,Z5077,Z989,Z989⟩,⟨(R u37 Z1911 37),(R (R Z6072 u6 6) u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R (R (R Z2910 u104 104) u116 116) u119 119),Z7142,(R (R (R Z2910 u104 104) u116 116) u119 119),(R (R (R Z2910 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R Z511 u66 66),Z4136,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1231,Z5261,Z1231,Z1231⟩,⟨(R u108 Z2261 108),(R Z6394 u119 119),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3142 121),Z7293,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4376,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1426 91),(R Z5504 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2407,(R Z6905 u6 6),Z2407,Z2407⟩,⟨Z3303,(R Z7453 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z800,Z4628,Z800,Z800⟩,⟨Z1641,Z5773,Z1641,Z1641⟩,⟨(R u52 Z2600 52),(R Z7024 u6 6),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3569,(R Z7666 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z326,Z3823,Z326,Z326⟩,⟨(R u85 Z1077 85),Z5115,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1995 101),Z6122,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2942 121),Z7174,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z577,Z4200,Z577,Z577⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5345,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2287 37),(R (R Z6538 u98 98) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3196,Z7334,Z3196,Z3196⟩⟩,⟨⟨(R Z723 u94 94),Z4440,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1505 30),Z5596,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2443,(R Z6929 u6 6),Z2443,Z2443⟩,⟨Z3321,(R Z7486 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R Z829 u72 72),(R Z4680 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5814,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2667 52),Z7048,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3615,(R (R Z7743 u98 98) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7785 u119 119),(R u1 Z16 1)⟩,⟨Z909,Z4961,Z909,Z909⟩,⟨(R u52 Z1824 52),(R Z5870 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2771,Z7077,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1137,Z5160,Z1137,Z1137⟩,⟨(R u108 Z2147 108),(R Z6226 u119 119),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2978 121),Z7214,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z618,Z4280,Z618,Z618⟩,⟨(R u91 Z1380 91),Z5431,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2353,(R (R Z6622 u104 104) u119 119),Z2353,Z2353⟩,⟨(R Z3258 u119 119),(R (R Z7375 u104 104) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z761,Z4516,Z761,Z761⟩,⟨Z1553,Z5641,Z1553,Z1553⟩,⟨(R Z2485 u104 104),(R Z6958 u6 6),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3433,(R Z7540 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3747,(R Z7840 u119 119),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u27 Z941 27),(R Z5052 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1894 101),(R Z6056 u6 6),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R Z7116 u119 119),Z2804,Z2804⟩⟩,⟨⟨Z485,Z4088,Z485,Z485⟩,⟨(R Z1199 u119 119),Z5215,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u108 Z2205 108),Z6338,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u108 Z3090 108),(R Z7257 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z669 u69 69),Z4340,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1398 27),Z5468,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,(R Z6889 u6 6),Z2381,Z2381⟩,⟨(R Z3288 u56 56),Z7428,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z783,Z4580,Z783,Z783⟩,⟨(R u91 Z1592 91),(R Z5734 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2557 52),(R (R Z7001 u6 6) u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3493,(R (R Z7650 u98 98) u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3799,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1016,Z5082,Z1016,Z1016⟩,⟨(R u101 Z1941 101),(R Z6084 u6 6),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2929 57),(R Z7147 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4152,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1238,Z5276,Z1238,Z1238⟩,⟨(R u108 Z2265 108),Z6460,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3158,Z7301,Z3158,Z3158⟩⟩,⟨⟨Z702,Z4392,Z702,Z702⟩,⟨Z1446,Z5508,Z1446,Z1446⟩,⟨Z2427,(R Z6911 u6 6),Z2427,Z2427⟩,⟨Z3307,(R Z7462 u104 104),Z3307,Z3307⟩⟩,⟨⟨Z809,Z4644,Z809,Z809⟩,⟨Z1651,Z5778,Z1651,Z1651⟩,⟨(R Z2644 u116 116),(R Z7030 u6 6),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3575,Z7677,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3835,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5120,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u8 Z2020 8),(R Z6137 u104 104),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2946,Z7188,Z2946,Z2946⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4216,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u30 Z1319 30),Z5377,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u101 Z2307 101),(R Z6560 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3206 u94 94),Z7340,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z733,(R Z4456 u56 56),Z733,Z733⟩,⟨(R u30 Z1509 30),Z5603,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2450,(R (R Z6936 u6 6) u98 98),Z2450,Z2450⟩,⟨Z3341,(R Z7504 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z859 65),(R Z4696 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1735,Z5842,Z1735,Z1735⟩,⟨(R (R u52 Z2673 52) u56 56),Z7053,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3620,(R Z7754 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3692,(R Z7803 u104 104),(R u65 Z27 65)⟩,⟨Z914,Z5003,Z914,Z914⟩,⟨(R u37 Z1875 37),(R Z6031 u6 6),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2777 u56 56),(R Z7085 u98 98),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1157,Z5172,Z1157,Z1157⟩,⟨(R Z2168 u98 98),Z6294,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2982 121),Z7232,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z640,Z4296,Z640,Z640⟩,⟨(R u91 Z1384 91),Z5438,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2361,Z6664,Z2361,Z2361⟩,⟨(R Z3263 u119 119),(R Z7390 u119 119),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z766,Z4532,Z766,Z766⟩,⟨(R u27 Z1560 27),(R Z5648 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),(R Z6976 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3441,Z7552,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3754,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z5060,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),(R (R Z6064 u6 6) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2827 u56 56),(R Z7131 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z497,Z4104,Z497,Z497⟩,⟨(R u8 Z1207 8),Z5222,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2253 108),Z6354,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3105,(R Z7267 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u30 Z674 30),(R Z4355 u56 56),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1402 27),Z5488,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,(R Z6895 u6 6),Z2388,Z2388⟩,⟨Z3294,Z7433,Z3294,Z3294⟩⟩,⟨⟨Z787,Z4596,Z787,Z787⟩,⟨Z1606,(R Z5747 u56 56),Z1606,Z1606⟩,⟨Z2585,(R (R Z7007 u6 6) u119 119),Z2585,Z2585⟩,⟨Z3530,Z7655,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3813,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1027 68),Z5086,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1961 37),(R (R Z6094 u6 6) u119 119),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2933 121),Z7158,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4168,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1248 u72 72),Z5296,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2269 108),Z6470,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u30 Z3174 30),(R Z7310 u98 98),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z710,(R Z4408 u56 56),Z710,Z710⟩,⟨(R Z1473 u21 21),(R Z5568 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2431,(R Z6917 u6 6),Z2431,Z2431⟩,⟨Z3311,(R Z7467 u104 104),Z3311,Z3311⟩⟩,⟨⟨Z816,(R Z4657 u56 56),Z816,Z816⟩,⟨(R Z1655 u94 94),Z5782,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u52 Z2650 52),Z7037,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3593,(R Z7685 u119 119),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3854,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1108,Z5136,Z1108,Z1108⟩,⟨(R u121 Z2100 121),Z6145,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),(R Z7194 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4236,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1347,Z5388,Z1347,Z1347⟩,⟨(R u101 Z2316 101),(R Z6572 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3210 u94 94),(R (R Z7354 u98 98) u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z739,Z4468,Z739,Z739⟩,⟨(R u30 Z1513 30),Z5611,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2460 u44 44),(R Z6941 u6 6),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3386,(R Z7510 u119 119),Z3386,Z3386⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4712 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1773,(R Z5848 u56 56),Z1773,Z1773⟩,⟨(R u37 Z2708 37),Z7059,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3637,(R Z7760 u98 98),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7770 u104 104),(R u1 Z5 1)⟩,⟨Z898,Z4724,Z898,Z898⟩,⟨Z1813,(R Z5858 u56 56),Z1813,Z1813⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7067,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z3863,(R u8 (R (R Z379 u4 4) u6 6) 8),(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨(R u85 Z1124 85),Z5146,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2126,(R Z6162 u119 119),Z2126,Z2126⟩,⟨(R u57 Z2955 57),Z7203,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4252,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1358 u94 94),(R Z5408 u56 56),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2332,(R Z6606 u104 104),Z2332,Z2332⟩,⟨Z3232,(R Z7361 u98 98),Z3232,Z3232⟩⟩,⟨⟨Z753,Z4488,Z753,Z753⟩,⟨(R u30 Z1518 30),Z5626,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u108 Z2467 108),(R (R Z6949 u6 6) u98 98),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3412,(R Z7526 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R (R Z7810 u104 104) u119 119),(R u1 Z43 1)⟩,⟨Z927,Z5020,Z927,Z927⟩,⟨(R u37 Z1881 37),(R Z6038 u6 6),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2792,Z7092,Z2792,Z2792⟩⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,⟨(R u85 Z1175 85),(R Z5183 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2194 u44 44),(R Z6312 u98 98),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7248 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,Z4316,Z647,Z647⟩,⟨(R u91 Z1390 91),Z5457,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,(R Z6704 u119 119),Z2374,Z2374⟩,⟨Z3270,Z7405,Z3270,Z3270⟩⟩,⟨⟨Z773,Z4552,Z773,Z773⟩,⟨(R u27 Z1572 27),Z5671,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,(R (R Z6992 u6 6) u98 98),Z2541,Z2541⟩,⟨Z3449,(R Z7559 u119 119),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3760,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u91 Z980 91),Z5072,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1907 37),(R (R Z6069 u6 6) u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u119 119),(R Z7137 u104 104),(R (R (R Z2906 u104 104) u116 116) u119 119),(R (R (R Z2906 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R Z507 u66 66),Z4124,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1223 u56 56),Z5242,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2258 108),(R Z6371 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3132 121),(R Z7281 u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4367,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1423 91),Z5496,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,(R Z6901 u6 6),Z2403,Z2403⟩,⟨Z3300,(R Z7450 u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u8 Z795 8),Z4616,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1626,Z5767,Z1626,Z1626⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R Z7014 u6 6) u104 104) u119 119),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3550,(R Z7662 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z300,Z3820,Z300,Z300⟩,⟨(R u85 Z1070 85),Z5101,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1972 37),Z6110,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),(R Z7170 u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,Z4188,Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5309 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2274 108),(R Z6488 u119 119),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3187,Z7317,Z3187,Z3187⟩⟩,⟨⟨(R Z720 u94 94),Z4428,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1502 30),Z5587,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2437,(R (R Z6924 u6 6) u104 104),Z2437,Z2437⟩,⟨Z3316,Z7480,Z3316,Z3316⟩⟩,⟨⟨Z826,Z4676,Z826,Z826⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5803 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2661 52),Z7044,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3604,(R Z7738 u98 98),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3665,(R Z7775 u104 104),(R u1 Z10 1)⟩,⟨Z906,Z4924,Z906,Z906⟩,⟨Z1818,(R Z5864 u56 56),Z1818,Z1818⟩,⟨Z2758,Z7073,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1131 85),Z5154,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2140 u44 44),(R Z6204 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2975 121),Z7210,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4268,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u27 Z1377 27),(R Z5413 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2342,(R Z6612 u104 104),Z2342,Z2342⟩,⟨Z3240,(R Z7371 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z758,Z4504,Z758,Z758⟩,⟨(R u30 Z1523 30),Z5636,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u108 Z2474 108),(R Z6954 u6 6),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3418,Z7533,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R (R Z7817 u104 104) u119 119),(R u1 Z101 1)⟩,⟨(R Z934 u66 66),Z5040,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1890 101),(R Z6046 u6 6),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2801,Z7112,Z2801,Z2801⟩⟩,⟨⟨Z481,Z4076,Z481,Z481⟩,⟨Z1182,(R Z5189 u56 56),Z1182,Z1182⟩,⟨(R u108 Z2200 108),(R Z6320 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7254 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4328,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨Z2378,(R Z6885 u6 6),Z2378,Z2378⟩,⟨Z3277,(R Z7424 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z777,Z4568,Z777,Z777⟩,⟨(R u91 Z1586 91),Z5712,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2554 52),(R (R Z6998 u6 6) u98 98),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3488,(R Z7646 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3793,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u52 Z996 52),Z5078,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u37 Z1913 37),(R Z6078 u6 6),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7143 u119 119),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨Z1232,Z5266,Z1232,Z1232⟩,⟨(R u108 Z2262 108),(R Z6454 u98 98),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3144 121),Z7295,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z698,Z4380,Z698,Z698⟩,⟨(R u91 Z1427 91),(R Z5505 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2408,(R (R Z6907 u6 6) u98 98),Z2408,Z2408⟩,⟨Z3304,Z7455,Z3304,Z3304⟩⟩,⟨⟨Z804,Z4632,Z804,Z804⟩,⟨Z1642,Z5774,Z1642,Z1642⟩,⟨(R u52 Z2604 52),(R (R Z7025 u6 6) u119 119),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3570,Z7673,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z343,Z3824,Z343,Z343⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5116,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1997 101),(R Z6130 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2943 121),Z7176,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4204,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5347,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2290 37),(R (R Z6540 u98 98) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3198,(R Z7335 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z724,Z4444,Z724,Z724⟩,⟨(R u30 Z1506 30),Z5597,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2444,(R (R Z6930 u6 6) u119 119),Z2444,Z2444⟩,⟨Z3326,(R Z7488 u119 119),Z3326,Z3326⟩⟩,⟨⟨Z830,Z4684,Z830,Z830⟩,⟨Z1726,(R Z5828 u56 56),Z1726,Z1726⟩,⟨(R (R u52 Z2668 52) u56 56),Z7050,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,⟨Z3616,(R (R Z7745 u98 98) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7788,(R u1 Z18 1)⟩,⟨Z910,Z4980,Z910,Z910⟩,⟨(R u52 Z1830 52),(R Z5871 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2774 u56 56),Z7079,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1140,Z5162,Z1140,Z1140⟩,⟨Z2150,Z6246,Z2150,Z2150⟩,⟨(R u121 Z2979 121),(R Z7228 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z630,Z4284,Z630,Z630⟩,⟨(R u91 Z1381 91),Z5432,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2354,(R (R Z6624 u104 104) u119 119),Z2354,Z2354⟩,⟨(R Z3259 u119 119),(R Z7376 u104 104),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z763,Z4520,Z763,Z763⟩,⟨(R u27 Z1554 27),Z5642,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R (R Z6972 u6 6) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3434,(R Z7541 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3749,(R Z7846 u119 119),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u27 Z945 27),(R Z5053 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1895 101),(R (R Z6061 u6 6) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,Z7117,Z2805,Z2805⟩⟩,⟨⟨Z486,Z4092,Z486,Z486⟩,⟨Z1201,Z5216,Z1201,Z1201⟩,⟨Z2222,Z6340,Z2222,Z2222⟩,⟨(R u108 Z3094 108),Z7259,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z670 u69 69),Z4344,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1399 27),(R Z5469 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R (R Z6891 u6 6) u98 98),Z2382,Z2382⟩,⟨Z3291,Z7429,Z3291,Z3291⟩⟩,⟨⟨Z784,Z4584,Z784,Z784⟩,⟨(R u91 Z1596 91),Z5736,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2560,(R Z7003 u6 6),Z2560,Z2560⟩,⟨Z3495,(R Z7651 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3800,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1018 68),Z5083,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1958,(R Z6090 u6 6),Z1958,Z1958⟩,⟨(R u121 Z2930 121),(R Z7149 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4156,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1240,Z5283,Z1240,Z1240⟩,⟨(R u108 Z2266 108),(R Z6462 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u30 Z3167 30),Z7304,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z704,Z4396,Z704,Z704⟩,⟨Z1447,(R Z5528 u56 56),Z1447,Z1447⟩,⟨Z2428,(R Z6912 u6 6),Z2428,Z2428⟩,⟨Z3308,(R Z7463 u104 104),Z3308,Z3308⟩⟩,⟨⟨Z810,Z4648,Z810,Z810⟩,⟨Z1652,(R Z5779 u56 56),Z1652,Z1652⟩,⟨(R (R Z2645 u116 116) u119 119),(R (R Z7034 u6 6) u119 119),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3578,Z7679,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3837,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5125,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u8 Z2029 8),(R Z6138 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u57 Z2947 57),Z7190,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4220,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1321,(R Z5378 u56 56),Z1321,Z1321⟩,⟨(R u101 Z2310 101),(R (R Z6562 u98 98) u119 119),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3207 u94 94),(R Z7341 u119 119),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z734,Z4460,Z734,Z734⟩,⟨(R u30 Z1510 30),(R Z5604 u56 56),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2451,(R Z6937 u6 6),Z2451,Z2451⟩,⟨Z3382,Z7506,Z3382,Z3382⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4700,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1736,(R Z5843 u56 56),Z1736,Z1736⟩,⟨Z2700,Z7054,Z2700,Z2700⟩,⟨Z3632,(R Z7756 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3694,(R Z7805 u104 104),(R u65 Z31 65)⟩,⟨Z918,Z5006,Z918,Z918⟩,⟨(R u37 Z1876 37),(R Z6032 u6 6),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2778,Z7086,Z2778,Z2778⟩⟩,⟨⟨Z455,Z3888,Z455,Z455⟩,⟨Z1158,Z5175,Z1158,Z1158⟩,⟨Z2170,Z6296,Z2170,Z2170⟩,⟨Z2998,Z7233,Z2998,Z2998⟩⟩,⟨⟨Z642,(R Z4300 u56 56),Z642,Z642⟩,⟨(R u91 Z1385 91),Z5441,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,(R Z6666 u119 119),Z2365,Z2365⟩,⟨Z3264,Z7399,Z3264,Z3264⟩⟩,⟨⟨Z768,Z4536,Z768,Z768⟩,⟨(R u27 Z1565 27),(R Z5649 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2523 121),(R Z6977 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3443,Z7554,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R Z6065 u6 6),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2829 u56 56),(R Z7132 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z498,(R Z4108 u56 56),Z498,Z498⟩,⟨(R u8 Z1209 8),(R Z5231 u56 56),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2254 108),Z6356,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3106 57),(R Z7269 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z675,(R Z4356 u56 56),Z675,Z675⟩,⟨(R u27 Z1403 27),(R Z5490 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,(R Z6896 u6 6),Z2389,Z2389⟩,⟨Z3295,(R Z7444 u98 98),Z3295,Z3295⟩⟩,⟨⟨(R u8 Z788 8),Z4600,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1619 30),(R Z5748 u56 56),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z7008 u6 6),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3539,Z7657,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3814,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1029 68),Z5089,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1962 37),(R (R Z6095 u6 6) u119 119),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2934 121),Z7160,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4172,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1250 u72 72),(R Z5299 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2270 108),Z6471,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u30 Z3176 30),Z7311,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z712,Z4412,Z712,Z712⟩,⟨(R u85 Z1487 85),(R Z5573 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2432,(R Z6918 u6 6),Z2432,Z2432⟩,⟨Z3312,Z7474,Z3312,Z3312⟩⟩,⟨⟨Z819,(R Z4660 u56 56),Z819,Z819⟩,⟨(R Z1656 u94 94),(R Z5783 u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u52 Z2651 52),Z7038,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3596,Z7686,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3858,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u30 Z1110 30),Z5139,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u121 Z2106 121),Z6147,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),Z7196,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z4240 u56 56),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R Z1354 u94 94),(R Z5399 u56 56),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 Z2317 101),Z6584,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3211,(R Z7356 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z748,Z4472,Z748,Z748⟩,⟨(R u30 Z1514 30),Z5612,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2461 u44 44),(R Z6943 u6 6),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3388,Z7511,Z3388,Z3388⟩⟩,⟨⟨Z883,(R Z4713 u56 56),Z883,Z883⟩,⟨Z1786,(R Z5849 u56 56),Z1786,Z1786⟩,⟨(R u37 Z2712 37),(R Z7060 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3639,(R (R Z7761 u98 98) u119 119),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z7771 u104 104),(R u1 Z6 1)⟩,⟨Z901,Z4728,Z901,Z901⟩,⟨Z1814,(R Z5859 u56 56),Z1814,Z1814⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7068,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z406,Z3864,Z406,Z406⟩,⟨(R u85 Z1125 85),Z5151,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2134,Z6186,Z2134,Z2134⟩,⟨(R u57 Z2956 57),(R Z7205 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4256,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u27 Z1363 27),Z5409,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2335,(R Z6607 u104 104),Z2335,Z2335⟩,⟨Z3233,(R Z7362 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z754,Z4492,Z754,Z754⟩,⟨(R u30 Z1519 30),Z5632,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u108 Z2468 108),(R Z6950 u6 6),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3413,(R Z7528 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7811 u104 104),(R u1 Z44 1)⟩,⟨(R Z930 u66 66),(R Z5032 u56 56),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1885 37),(R Z6040 u6 6),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,(R Z7108 u98 98),Z2794,Z2794⟩⟩,⟨⟨Z475,Z4064,Z475,Z475⟩,⟨(R u85 Z1176 85),Z5184,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2195 u44 44),Z6314,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7249 u98 98) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z650,Z4319,Z650,Z650⟩,⟨(R u91 Z1391 91),Z5459,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2375,Z6706,Z2375,Z2375⟩,⟨Z3271,Z7406,Z3271,Z3271⟩⟩,⟨⟨Z774,Z4556,Z774,Z774⟩,⟨(R u91 Z1580 91),(R Z5689 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2544 52),(R (R (R Z6993 u6 6) u98 98) u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3463,(R Z7564 u119 119),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3762,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u91 Z982 91),Z5074,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1908 37),(R (R Z6070 u6 6) u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R (R (R Z2908 u104 104) u116 116) u119 119),Z7139,(R (R (R Z2908 u104 104) u116 116) u119 119),(R (R (R Z2908 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R Z509 u66 66),Z4128,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1228,(R Z5243 u56 56),Z1228,Z1228⟩,⟨(R u108 Z2259 108),(R Z6372 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3136 121),(R Z7285 u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z684,Z4368,Z684,Z684⟩,⟨(R u91 Z1424 91),(R Z5499 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,(R Z6902 u6 6),Z2404,Z2404⟩,⟨Z3301,(R (R Z7451 u98 98) u119 119),Z3301,Z3301⟩⟩,⟨⟨Z796,Z4620,Z796,Z796⟩,⟨Z1631,Z5769,Z1631,Z1631⟩,⟨Z2594,(R (R Z7015 u6 6) u104 104),Z2594,Z2594⟩,⟨Z3564,(R Z7664 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3821,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u85 Z1072 85),Z5109,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1973 37),Z6112,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),Z7171,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,Z4192,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5312,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6534 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3192,Z7319,Z3192,Z3192⟩⟩,⟨⟨(R Z721 u94 94),Z4432,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1503 30),Z5589,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2438,(R Z6926 u6 6),Z2438,Z2438⟩,⟨Z3317,(R Z7481 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R Z827 u72 72),(R Z4677 u56 56),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5805,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2662 52),(R Z7045 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3613,(R Z7740 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3666,Z7782,(R u1 Z11 1)⟩,⟨Z907,Z4935,Z907,Z907⟩,⟨Z1819,(R Z5865 u56 56),Z1819,Z1819⟩,⟨Z2760,(R Z7074 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1133,Z5156,Z1133,Z1133⟩,⟨(R Z2141 u44 44),Z6222,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2976 121),Z7212,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4272,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1378 91),(R Z5414 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2350,(R Z6618 u104 104),Z2350,Z2350⟩,⟨Z3241,(R Z7372 u104 104),Z3241,Z3241⟩⟩,⟨⟨Z759,Z4508,Z759,Z759⟩,⟨(R u30 Z1524 30),Z5638,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2477,(R Z6956 u6 6),Z2477,Z2477⟩,⟨Z3420,Z7536,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3743,(R Z7835 u119 119),(R u1 Z103 1)⟩,⟨(R Z935 u66 66),(R Z5043 u56 56),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1891 101),(R Z6048 u6 6),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,Z7113,Z2802,Z2802⟩⟩,⟨⟨Z482,Z4080,Z482,Z482⟩,⟨(R u85 Z1186 85),Z5190,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2201 108),Z6325,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3052,(R (R Z7255 u98 98) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R Z666 u69 69),Z4332,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1395 27),Z5463,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,(R Z6886 u6 6),Z2379,Z2379⟩,⟨Z3280,Z7425,Z3280,Z3280⟩⟩,⟨⟨(R u8 Z779 8),Z4572,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1590 91),Z5716,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2555 52),(R (R (R Z6999 u6 6) u98 98) u119 119),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3489,(R Z7647 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3794,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u52 Z1002 52),Z5079,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1939 101),(R Z6080 u6 6),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2917 57),Z7144,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4144,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1234,Z5267,Z1234,Z1234⟩,⟨(R u108 Z2263 108),(R Z6456 u98 98),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3150 121),(R Z7297 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z699,Z4384,Z699,Z699⟩,⟨(R u91 Z1428 91),Z5506,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,(R Z6908 u6 6),Z2414,Z2414⟩,⟨Z3305,Z7458,Z3305,Z3305⟩⟩,⟨⟨Z806,(R Z4636 u56 56),Z806,Z806⟩,⟨Z1649,(R Z5775 u56 56),Z1649,Z1649⟩,⟨(R (R Z2641 u116 116) u119 119),(R Z7028 u6 6),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,⟨Z3572,Z7675,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z346,Z3825,Z346,Z346⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5118,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1999 101),Z6134,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2944 121),(R Z7178 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4208,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5350,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6548 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3201,Z7337,Z3201,Z3201⟩⟩,⟨⟨Z726,Z4448,Z726,Z726⟩,⟨(R u30 Z1507 30),Z5599,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2445,(R Z6932 u6 6),Z2445,Z2445⟩,⟨Z3337,(R Z7502 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z833 1),Z4688,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1733,(R Z5834 u56 56),Z1733,Z1733⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7051 u119 119),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3618,(R (R (R Z7746 u98 98) u104 104) u119 119),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7789 u119 119),(R u65 Z25 65)⟩,⟨Z911,Z4986,Z911,Z911⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z6029 u6 6),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R Z2775 u56 56),(R Z7080 u119 119),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1147 u94 94),Z5163,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2155 108),(R Z6264 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2980 121),Z7229,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z634,Z4288,Z634,Z634⟩,⟨(R u91 Z1382 91),Z5436,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2355,Z6656,Z2355,Z2355⟩,⟨Z3260,Z7385,Z3260,Z3260⟩⟩,⟨⟨Z764,Z4524,Z764,Z764⟩,⟨(R u27 Z1558 27),Z5644,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2499 57),(R Z6973 u6 6),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3437,(R Z7543 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3750,Z7847,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z954 27),Z5057,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),(R (R Z6062 u6 6) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2817,(R Z7128 u98 98),Z2817,Z2817⟩⟩,⟨⟨Z488,Z4096,Z488,Z488⟩,⟨Z1202,Z5220,Z1202,Z1202⟩,⟨(R u108 Z2251 108),(R Z6342 u119 119),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3097 108),Z7262,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z671,Z4348,Z671,Z671⟩,⟨(R u27 Z1400 27),Z5470,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2383,(R Z6892 u6 6),Z2383,Z2383⟩,⟨Z3292,Z7431,Z3292,Z3292⟩⟩,⟨⟨(R u8 Z785 8),Z4588,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1597 91),(R Z5739 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2561,(R Z7004 u6 6),Z2561,Z2561⟩,⟨Z3496,(R Z7652 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3810,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u68 Z1021 68),(R Z5084 u56 56),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1959 37),(R Z6092 u6 6),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2931 121),(R (R Z7150 u104 104) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4160,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1242,Z5293,Z1242,Z1242⟩,⟨(R u108 Z2267 108),(R Z6464 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3172,(R Z7305 u119 119),Z3172,Z3172⟩⟩,⟨⟨Z706,Z4400,Z706,Z706⟩,⟨(R u30 Z1450 30),(R Z5538 u56 56),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2429,(R Z6914 u6 6),Z2429,Z2429⟩,⟨Z3309,(R Z7465 u104 104),Z3309,Z3309⟩⟩,⟨⟨Z813,Z4652,Z813,Z813⟩,⟨(R Z1653 u94 94),Z5780,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2646 u119 119),(R Z7035 u6 6),(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3579,(R Z7680 u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3840,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1095,Z5126,Z1095,Z1095⟩,⟨(R Z2032 u56 56),(R Z6139 u104 104),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u57 Z2948 57),(R Z7192 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z593 68),Z4228,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u30 Z1324 30),Z5379,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2311 101),(R (R Z6564 u98 98) u119 119),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3208 u94 94),Z7342,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z735,Z4464,Z735,Z735⟩,⟨(R u30 Z1511 30),Z5606,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2455,(R (R Z6938 u6 6) u104 104),Z2455,Z2455⟩,⟨Z3384,Z7507,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z866 65),Z4704,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1737,Z5845,Z1737,Z1737⟩,⟨(R u37 Z2703 37),Z7056,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3633,(R (R Z7757 u98 98) u119 119),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R (R Z7806 u104 104) u119 119),(R u65 Z32 65)⟩,⟨Z920,(R Z5008 u56 56),Z920,Z920⟩,⟨(R u37 Z1878 37),(R Z6033 u6 6),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2779 u56 56),(R Z7087 u104 104),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z459,Z3890,Z459,Z459⟩,⟨Z1167,(R Z5179 u56 56),Z1167,Z1167⟩,⟨Z2181,Z6302,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7235,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z643,Z4304,Z643,Z643⟩,⟨(R u91 Z1387 91),Z5442,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z6680,Z2367,Z2367⟩,⟨Z3265,(R Z7401 u98 98),Z3265,Z3265⟩⟩,⟨⟨Z770,(R Z4540 u56 56),Z770,Z770⟩,⟨(R u27 Z1566 27),Z5656,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2525 121),(R Z6979 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3445,(R Z7555 u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3757,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z973 91),Z5067,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6066 u6 6),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2830 u56 56),(R Z7134 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,⟨(R u8 Z1213 8),Z5239,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2255 108),(R Z6362 u98 98),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3110 57),(R (R Z7270 u104 104) u119 119),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u30 Z677 30),Z4360,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1404 27),Z5492,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,(R Z6898 u6 6),Z2392,Z2392⟩,⟨Z3297,(R (R Z7445 u98 98) u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u8 Z791 8),Z4604,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1620 30),(R Z5749 u56 56),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z7010 u6 6) u104 104),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3545,(R Z7658 u119 119),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3816,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1032 68),Z5090,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1969 37),(R (R Z6096 u6 6) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2935 121),(R Z7161 u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4176 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1251 u72 72),(R Z5303 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2271 108),Z6476,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u30 Z3178 30),(R Z7312 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z715,Z4416,Z715,Z715⟩,⟨(R u85 Z1493 85),(R Z5577 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2433,(R Z6920 u6 6),Z2433,Z2433⟩,⟨Z3313,Z7476,Z3313,Z3313⟩⟩,⟨⟨Z822,Z4664,Z822,Z822⟩,⟨Z1657,(R Z5784 u56 56),Z1657,Z1657⟩,⟨(R u52 Z2655 52),Z7039,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3598,(R (R Z7733 u98 98) u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3859,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u30 Z1113 30),Z5141,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2112,Z6148,Z2112,Z2112⟩,⟨(R u57 Z2952 57),Z7197,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z602 68),Z4244,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1355 u94 94),Z5403,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2320 101),Z6592,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3219,(R Z7357 u98 98),Z3219,Z3219⟩⟩,⟨⟨Z749,Z4476,Z749,Z749⟩,⟨(R u30 Z1515 30),Z5616,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u108 Z2462 108),(R (R Z6944 u6 6) u119 119),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3390,(R Z7522 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z884,(R Z4716 u56 56),Z884,Z884⟩,⟨Z1787,(R Z5853 u56 56),Z1787,Z1787⟩,⟨(R u37 Z2714 37),Z7062,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3642,(R Z7762 u98 98),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37113 ok37113)
