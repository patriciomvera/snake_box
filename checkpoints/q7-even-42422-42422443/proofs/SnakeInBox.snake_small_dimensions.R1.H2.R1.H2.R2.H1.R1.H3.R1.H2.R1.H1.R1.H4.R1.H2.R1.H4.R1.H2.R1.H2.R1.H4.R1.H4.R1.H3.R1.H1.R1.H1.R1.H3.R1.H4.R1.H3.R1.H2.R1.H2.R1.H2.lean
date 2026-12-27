import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s17712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135804451684444) (lf 57349) (lf 57349)) (node (lf 1515699) (lf 9445732861622180626480) (lf 1515699) (lf 1515699)) (lf 141303419363537) (lf 711654513232298008)) (node (node (lf 1204243) (lf 990900779202871310) (lf 1204243) (lf 1204243)) (lf 17114325179) (lf 9445881521099734106302) (lf 756691609286148126)) (node (node (lf 18144022454287) (lf 720660605190799386) (lf 18144022454287) (lf 18144022454287)) (lf 6510272537) (lf 3326229) (lf 9372026945722454507560)) (node (node (lf 11745468579) (lf 114362498154528) (lf 11745468579) (lf 11745468579)) (lf 70925010313249) (lf 3260781) (lf 135800021090330))) (node (node (node (lf 10872832134) (lf 5682263785514463297550) (lf 10872832134) (lf 10872832134)) (node (lf 8120639541) (lf 8781641074365243818044) (lf 8120639541) (lf 8120639541)) (lf 991351) (lf 7084261376612771282968)) (node (node (lf 810733705035423890) (lf 1071934784022609934) (lf 810733705035423890) (lf 810733705035423890)) (lf 9445602264933595545776) (lf 70926889590849) (lf 1008905283047260212)) (node (node (lf 8191210140627843104918) (lf 792718204060696602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14967070931) (lf 3260709) (lf 9298023803242437673012)) (node (node (lf 1548461) (lf 1153009474127888416) (lf 1548461) (lf 1548461)) (lf 13060772241828601151522) (lf 3391869) (lf 114361223086112))) (node (node (node (lf 221195) (lf 720654008121032718) (lf 221195) (lf 221195)) (node (lf 35738222026805) (lf 1153042464174506076) (lf 35738222026805) (lf 35738222026805)) (lf 17114816747) (lf 7895981166252251250712)) (node (node (lf 87971199107220) (lf 114359141695508) (lf 87971199107220) (lf 87971199107220)) (lf 12175328519692063621130) (lf 141304224751857) (lf 6641602578033813061672)) (node (node (lf 106113677893785) (lf 999913476821073946) (lf 106113677893785) (lf 106113677893785)) (lf 15101304989) (lf 3440955) (lf 9298240000213807661152)) (node (node (lf 62125695688749) (lf 120960238452772) (lf 62125695688749) (lf 62125695688749)) (lf 7449976939) (lf 1135039055815114819) (lf 140749501890596))) (node (node (node (lf 96217938927759) (lf 1071934784022020110) (lf 96217938927759) (lf 96217938927759)) (node (lf 106115557073053) (lf 8781650099156684619868) (lf 106115557073053) (lf 106115557073053)) (lf 140754468946140) (lf 9150422813661565763608)) (node (node (lf 88521223397525) (lf 8781496937186935144468) (lf 88521223397525) (lf 88521223397525)) (lf 14698602707) (lf 3178761) (lf 8264979106917989695528)) (node (node (lf 10773132750418941878306) (lf 1071944679626670112) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140202699612319) (lf 3342667) (lf 990890333842407438)) (node (node (lf 434227) (lf 114362498285616) (lf 434227) (lf 434227)) (lf 140203907735787) (lf 1144001176435408926) (lf 108864269082684)))) (node (node (node (node (lf 155655) (lf 16577593452) (lf 155655) (lf 155655)) (node (lf 2023609) (lf 114362498383932) (lf 2023609) (lf 2023609)) (lf 1153054011731607728) (lf 837755302798901272)) (node (node (lf 10403094675) (lf 1153030365788504078) (lf 10403094675) (lf 10403094675)) (lf 1581121) (lf 70927023841401) (lf 1116979579476443166)) (node (node (lf 52228882915343) (lf 720660610022637594) (lf 52228882915343) (lf 52228882915343)) (lf 794649) (lf 3277083) (lf 7084333445201925619756)) (node (node (lf 15772115117) (lf 1071965573703647264) (lf 15772115117) (lf 15772115117)) (lf 123710025212065) (lf 3285391) (lf 135803645935642))) (node (node (node (lf 122887) (lf 891794099609436174) (lf 122887) (lf 122887)) (node (lf 12416622761) (lf 9445732868219250393148) (lf 12416622761) (lf 12416622761)) (lf 2089207) (lf 6346436649659320827928)) (node (node (lf 14429659287) (lf 693635713723482132) (lf 14429659287) (lf 14429659287)) (lf 680003) (lf 70926621089889) (lf 1135024764311535702)) (node (node (lf 1297071879269629976) (lf 936852086921330714) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 16846119067) (lf 3178801) (lf 9150593969139103825978)) (node (node (lf 34637904994319) (lf 999895880608120868) (lf 34637904994319) (lf 34637904994319)) (lf 131407143297191) (lf 3408255) (lf 98417028988960))) (node (node (node (lf 1409168) (lf 936836692953006094) (lf 1409168) (lf 1409168)) (node (lf 68723570860085) (lf 130855172161644) (lf 68723570860085) (lf 68723570860085)) (lf 16846119099) (lf 9297933715856727310360)) (node (node (lf 101165808427156) (lf 1071938082556903444) (lf 101165808427156) (lf 101165808427156)) (lf 6375989263) (lf 141303956250849) (lf 8855211866882985787432)) (node (node (lf 106113677861009) (lf 8781641055673546145818) (lf 106113677861009) (lf 106113677861009)) (lf 53332690001999) (lf 3244349) (lf 9298276037806919712880)) (node (node (lf 62126769446953) (lf 140751448047652) (lf 62126769446953) (lf 62126769446953)) (lf 2056427) (lf 810731505474502680) (lf 114361020866608))) (node (node (node (lf 95668115996815) (lf 8117360104038119899150) (lf 95668115996815) (lf 95668115996815)) (lf 9298023808194401697964) (lf 140754468700348) (lf 9150548914451132366872)) (node (node (lf 14832345243) (lf 108861584146452) (lf 14832345243) (lf 14832345243)) (lf 14832787605) (lf 3293449) (lf 8265006128515753967656)) (node (node (lf 3154452519) (lf 936845490254118944) (lf 3154452519) (lf 3154452519)) (lf 1144037465621479582) (lf 3244381) (lf 1153019920428040206)) (node (node (lf 1466531) (lf 1153030368070205488) (lf 1466531) (lf 1466531)) (lf 1080995317913796782) (lf 810743600102408238) (lf 135803646214204)))) (node (node (node (node (lf 286731) (lf 1071977669606621276) (lf 286731) (lf 286731)) (node (lf 1564839) (lf 1071965575582695484) (lf 1564839) (lf 1564839)) (lf 2023635) (lf 1035913686403563544)) (node (node (lf 10182836929063844724740) (lf 1071971070053826574) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 70922862567473) (lf 70927023808625) (lf 963862689703706664)) (node (node (lf 88521357582479) (lf 114359544348698) (lf 88521357582479) (lf 88521357582479)) (lf 6376104027) (lf 3211553) (lf 7084387488397454164012)) (node (node (lf 128655344107682) (lf 114359947591712) (lf 128655344107682) (lf 128655344107682)) (lf 141302345474257) (lf 3539315) (lf 792721498770374688))) (node (node (node (lf 11208351879) (lf 5903651735997144842254) (lf 11208351879) (lf 11208351879)) (node (lf 16711688377) (lf 120960239321180) (lf 16711688377) (lf 16711688377)) (lf 17249018041) (lf 8264898033328603856920)) (node (node (lf 14429708439) (lf 6493974571253223391252) (lf 14429708439) (lf 14429708439)) (lf 15436669062) (lf 116061638510497148122693696) (lf 1135043456009207928)) (node (node (lf 1297089473536073752) (lf 8781496940485470027802) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 191321466445914) (lf 3309873) (lf 9371954901322555981888)) (node (node (lf 16040468655) (lf 990895278289027108) (lf 16040468655) (lf 16040468655)) (lf 1892521) (lf 105562780491840) (lf 98418102239268))) (node (node (node (lf 43432789794823) (lf 8781370833098833657870) (lf 43432789794823) (lf 43432789794823)) (node (lf 68723839311917) (lf 1071977671552778332) (lf 68723839311917) (lf 68723839311917)) (lf 70926889492541) (lf 9297942723055982067736)) (node (node (lf 10404369013426501148682) (lf 8117360107336654782484) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 15034097808) (lf 9482770506747171700928) (lf 7084333443002902364200)) (node (node (lf 8265006124671624773776) (lf 9445804907121590779930) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69825364418639) (lf 3350935) (lf 98415820439566)) (node (node (lf 11216124835161333661736) (lf 1071978764487606308) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1639371844329750572) (lf 1080947483117223960) (lf 990890336124108848))) (node (node (node (lf 14026940559) (lf 9445525677347623534606) (lf 14026940559) (lf 14026940559)) (lf 4228341791) (lf 115457138711704186634616894) (lf 9298167903037351002136)) (node (node (lf 12684894365) (lf 999913476418420756) (lf 12684894365) (lf 12684894365)) (lf 122609976631495) (lf 3260687) (lf 9298023796645367906344)) (node (node (lf 11342766215) (lf 8781442900588476366880) (lf 11342766215) (lf 11342766215)) (lf 6510338141) (lf 3162463) (lf 114361222987796)) (node (node (lf 33538661720085) (lf 1071971072335527984) (lf 33538661720085) (lf 33538661720085)) (lf 1974385) (lf 837768496401563700) (lf 1112511166368432188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1071978769118249054) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361316282518) (lf 114361826639932) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 137455463973042) (lf 1144000077460652056)) (node (node (lf 1243022085866012676) (lf 9445723835731228196878) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 106115557105825) (lf 70927023743041) (lf 1134999475544096808)) (node (node (lf 122606218076303) (lf 891809493577760794) (lf 122606218076303) (lf 122606218076303)) (lf 14967087323) (lf 3326241) (lf 7084387492795500675124)) (node (node (lf 59926672416805) (lf 8781641058972081029152) (lf 59926672416805) (lf 59926672416805)) (lf 1153045214564942032) (lf 3424633) (lf 846775146974248992))) (node (node (node (lf 891803995751956615) (lf 891797398144368654) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11585104751533025091634) (lf 140751448621184) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 8523833403) (lf 9371702677753190219800)) (node (node (lf 2214797333) (lf 8781370836397368541204) (lf 2214797333) (lf 2214797333)) (lf 876623) (lf 141304358969537) (lf 8855211861385427648542)) (node (node (lf 106113677910169) (lf 108861986799642) (lf 106113677910169) (lf 106113677910169)) (lf 15101305051) (lf 3359031) (lf 9298276011418640646208)) (node (node (lf 16040452239) (lf 13960265764) (lf 16040452239) (lf 16040452239)) (lf 1974441) (lf 810740296400142376) (lf 16577593380))) (node (node (node (lf 9961593097067773902854) (lf 114358739042318) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11658900736126696718380) (lf 1153043564357222494) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 114852675792889672658288700) (lf 8264952076524132401176)) (node (node (lf 981871590655615122) (lf 891816090244972564) (lf 981871590655615122) (lf 981871590655615122)) (lf 12470404365078690807826) (lf 3195139) (lf 9150395800859894513704)) (node (node (lf 6644080675) (lf 114359947001888) (lf 6644080675) (lf 6644080675)) (lf 123710025195735) (lf 3162443) (lf 108863664799758)) (node (node (lf 106114751733905) (lf 8191201142220318539824) (lf 106114751733905) (lf 106114751733905)) (lf 1957999) (lf 864777999537930270) (lf 1071955129416925232))) (node (node (node (lf 14027071633) (lf 846754802519474190) (lf 14027071633) (lf 14027071633)) (lf 12953575599) (lf 141304358887615) (lf 9372026936926361485336)) (node (node (lf 14832345237) (lf 8781641052375011262484) (lf 14832345237) (lf 14832345237)) (lf 1108007568553853078) (lf 3195157) (lf 9298167911833444024360)) (node (node (lf 10920724719606218145828) (lf 8191201133424225517600) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6510338081) (lf 3539303) (lf 1112519959777230868)) (node (node (lf 846777897163571348) (lf 8781641067768174051376) (lf 846777897163571348) (lf 846777897163571348)) (lf 70926084186161) (lf 1135009370343440442) (lf 13960265907))))) (node (node (node (node (node (lf 155653) (lf 122059750793310) (lf 155653) (lf 155653)) (node (lf 1564857) (lf 1071953475720282160) (lf 1564857) (lf 1564857)) (lf 17248952529) (lf 756690509506084888)) (node (node (lf 1543675923) (lf 999907978457628686) (lf 1543675923) (lf 1543675923)) (lf 12819226783) (lf 9445881521099733975230) (lf 864778000343236638)) (node (node (lf 52229017165851) (lf 6493974574551758274586) (lf 52229017165851) (lf 52229017165851)) (lf 991319) (lf 3162395) (lf 9298275998224501112872)) (node (node (lf 12550791341) (lf 990900780410830880) (lf 12550791341) (lf 12550791341)) (lf 8657838113) (lf 3309933) (lf 806241100657721370))) (node (node (node (lf 172037) (lf 5903624714399380570126) (lf 172037) (lf 172037)) (node (lf 4362543129) (lf 9445723861019995635772) (lf 4362543129) (lf 4362543129)) (lf 1040503) (lf 8264852997332330070040)) (node (node (lf 2080579607) (lf 1152999578523238414) (lf 2080579607) (lf 2080579607)) (lf 9445602264933595480224) (lf 70926889525345) (lf 1008911880117026880)) (node (node (lf 8191210140627843104910) (lf 8781442897289941483546) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 16846151899) (lf 3309861) (lf 9298239976024551850036)) (node (node (lf 12685025453) (lf 108863462703140) (lf 12685025453) (lf 12685025453)) (lf 1892455) (lf 3416479) (lf 114359947681824))) (node (node (node (lf 11611119761) (lf 6493974567954688507918) (lf 11611119761) (lf 11611119761)) (node (lf 35738222026797) (lf 122059079123038) (lf 35738222026797) (lf 35738222026797)) (lf 17114816731) (lf 8264916047727113371672)) (node (node (lf 828750302635278484) (lf 990873288056274964) (lf 828750302635278484) (lf 828750302635278484)) (lf 1925339) (lf 141304224751809) (lf 6862963506918730334248)) (node (node (lf 123705863938201) (lf 114359544938522) (lf 123705863938201) (lf 123705863938201)) (lf 16980353181) (lf 3522875) (lf 9372026976508780085344)) (node (node (lf 35737416622121) (lf 122059750096932) (lf 35737416622121) (lf 35737416622121)) (lf 8255283307) (lf 85772108693528) (lf 846775148047990832))) (node (node (node (lf 96217938911367) (lf 6936768483318561112078) (lf 96217938911367) (lf 96217938911367)) (node (lf 139101174472877) (lf 1071977664976093276) (lf 139101174472877) (lf 139101174472877)) (lf 140754468946108) (lf 8265006119719660945432)) (node (node (lf 10805813403) (lf 9445579723841686962196) (lf 10805813403) (lf 10805813403)) (lf 14430134419) (lf 3211529) (lf 9150422822457658785832)) (node (node (lf 10773096719422698307588) (lf 1153009474127298592) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140202699579551) (lf 3195219) (lf 1112510063769780238)) (node (node (lf 483379) (lf 990900781484572720) (lf 483379) (lf 483379)) (lf 132507192090799) (lf 864783497096069160) (lf 114361826246707)))) (node (node (node (node (lf 286727) (lf 130855843815534) (lf 286727) (lf 286727)) (node (lf 1564851) (lf 990900782289879100) (lf 1564851) (lf 1564851)) (lf 1007715) (lf 864776900563173400)) (node (node (lf 10403111059) (lf 990906276761010190) (lf 10403111059) (lf 10403111059)) (lf 35738356162593) (lf 70927023841393) (lf 810740302372831272)) (node (node (lf 52228882882575) (lf 8781370839695903424538) (lf 52228882882575) (lf 52228882882575)) (lf 8120967193) (lf 3293467) (lf 6862999537914772619308)) (node (node (lf 102266259734690) (lf 1153030366996463648) (lf 102266259734690) (lf 102266259734690)) (lf 141302345490641) (lf 3309935) (lf 1071955127940530202))) (node (node (node (lf 1543626759) (lf 936830095883141134) (lf 1543626759) (lf 1543626759)) (node (lf 16711622837) (lf 1071960072790048828) (lf 16711622837) (lf 16711622837)) (lf 2023655) (lf 6641584554839210524696)) (node (node (lf 10671546515) (lf 8781343814799604269076) (lf 10671546515) (lf 10671546515)) (lf 811075) (lf 70926621089857) (lf 1035951070067343456)) (node (node (lf 1297089471455674392) (lf 8117414153830718210074) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 9224371956933029675162) (lf 3211569) (lf 8855446067257749012544)) (node (node (lf 61026184060943) (lf 96764271394852) (lf 61026184060943) (lf 61026184060943)) (lf 1108016365720617126) (lf 3441023) (lf 135800424333344))) (node (node (node (lf 11544002704) (lf 8117288046444081840142) (lf 11544002704) (lf 11544002704)) (node (lf 68723570860077) (lf 140750776959084) (lf 68723570860077) (lf 68723570860077)) (lf 2072701) (lf 9371720692151699734552)) (node (node (lf 1269787) (lf 6936768486617095995412) (lf 1269787) (lf 1269787)) (lf 7449731087) (lf 141303956250817) (lf 9150359772062875484200)) (node (node (lf 123705863905425) (lf 8781650062872800903194) (lf 123705863905425) (lf 123705863905425)) (lf 53332690001951) (lf 3277117) (lf 9372063014101892137072)) (node (node (lf 11215908654132681343016) (lf 999920069864292388) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 68727060930667) (lf 864774701003046936) (lf 114361223217200))) (node (node (node (lf 95668115988614) (lf 8191147080333092323342) (lf 95668115988614) (lf 95668115988614)) (lf 9298023808194401697948) (lf 2089087) (lf 9298122867041077215256)) (node (node (lf 121508719730843) (lf 1071965572898340884) (lf 121508719730843) (lf 121508719730843)) (lf 1728661) (lf 3162383) (lf 8486367057400671240232)) (node (node (lf 6912548903) (lf 8117360113933724549152) (lf 6912548903) (lf 6912548903)) (lf 1144037465621446814) (lf 3277149) (lf 1153057303823384590)) (node (node (lf 1466515) (lf 990906279042711600) (lf 1466515) (lf 1466515)) (lf 1144046262788374702) (lf 837765197866680366) (lf 990895284127760444)))) (node (node (node (node (lf 286739) (lf 1112519964609069148) (lf 286739) (lf 286739)) (node (lf 1564823) (lf 1153030368875511868) (lf 1564823) (lf 1564823)) (lf 2056403) (lf 1080949682677350424)) (node (node (lf 1243006692703223812) (lf 1153035863346642958) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 70922862567457) (lf 70927023808609) (lf 1008898685977493544)) (node (node (lf 122606352326799) (lf 990876586591158298) (lf 122606352326799) (lf 122606352326799)) (lf 8255152219) (lf 3244321) (lf 9297996777246626889772)) (node (node (lf 128655344124066) (lf 1071971071261786144) (lf 128655344124066) (lf 128655344124066)) (lf 123709890896033) (lf 3252619) (lf 806241101060374560))) (node (node (node (lf 13355835527) (lf 693632410356760590) (lf 13355835527) (lf 13355835527)) (node (lf 12416524441) (lf 122059750948958) (lf 12416524441) (lf 12416524441)) (lf 140754200477880) (lf 8855193843688383250456)) (node (node (lf 1253401) (lf 891800697081954324) (lf 1253401) (lf 1253401)) (lf 126458200121478) (lf 141304359002353) (lf 9297915704756752678942)) (node (node (lf 88521357631633) (lf 9445579727140221845530) (lf 88521357631633) (lf 88521357631633)) (lf 1567320846489067610) (lf 3326257) (lf 9150666030031676768320)) (node (node (lf 131404458762415) (lf 999902477677985828) (lf 131404458762415) (lf 131404458762415)) (lf 16712081639) (lf 774702703288090648) (lf 103366105989156))) (node (node (node (lf 43433863536647) (lf 792711602964299790) (lf 43433863536647) (lf 43433863536647)) (node (lf 68723570810925) (lf 1153042464845594716) (lf 68723570810925) (lf 68723570810925)) (lf 70926889361469) (lf 9371729699350954491928)) (node (node (lf 10404369013426299748362) (lf 8191147083631627206676) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 16107839632) (lf 9482770506746634698944) (lf 6862999535715749363752)) (node (node (lf 8265006124671624741008) (lf 792721498568949792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69825364353055) (lf 3375425) (lf 806241099852414990)) (node (node (lf 106114751783057) (lf 891816092124020784) (lf 106114751783057) (lf 106114751783057)) (lf 13429788193594314407980) (lf 1116976280136253464) (lf 1112510066051481648))) (node (node (node (lf 97317584773263) (lf 891816089842319374) (lf 97317584773263) (lf 97317584773263)) (lf 8523341883) (lf 141304358985967) (lf 9371954879332323426328)) (node (node (lf 14832378013) (lf 114359142285332) (lf 14832378013) (lf 14832378013)) (lf 1108007568553951430) (lf 3293455) (lf 9371810772940340330536)) (node (node (lf 1384489) (lf 9445525687243228184608) (lf 1384489) (lf 1384489)) (lf 70925010329693) (lf 3277151) (lf 135803645886484)) (node (node (lf 64324987297813) (lf 1153035865628344368) (lf 64324987297813) (lf 64324987297813)) (lf 70926084202605) (lf 864790094165835828) (lf 1071960077420576828)))) (node (node (node (node (lf 1204359) (lf 130853897093228) (lf 1204359) (lf 1204359)) (node (lf 1515577) (lf 1071971073140834364) (lf 1515577) (lf 1515577)) (lf 8389599349) (lf 6346391613663047041048)) (node (node (lf 1243022086067363844) (lf 999877189850349582) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 141300197728433) (lf 70927023611969) (lf 1144006674798854184)) (node (node (lf 122608365592719) (lf 936845489851465754) (lf 122608365592719) (lf 122608365592719)) (lf 14832853203) (lf 3178789) (lf 8264979113515059462196)) (node (node (lf 59927477755949) (lf 999887085454999584) (lf 59927477755949) (lf 59927477755949)) (lf 1013431976714698912) (lf 3449251) (lf 1112492472791433248))) (node (node (node (lf 335897) (lf 936833394418073614) (lf 335897) (lf 335897)) (node (lf 16845856923) (lf 999920076843630684) (lf 16845856923) (lf 16845856923)) (lf 17114833147) (lf 6641602569237720039448)) (node (node (lf 204821) (lf 792714901499183124) (lf 204821) (lf 204821)) (lf 647179) (lf 141304358904033) (lf 9371720695450234617886)) (node (node (lf 106113677910161) (lf 1071965573300994074) (lf 106113677910161) (lf 106113677910161)) (lf 14832853149) (lf 3408183) (lf 9372062987713613070400)) (node (node (lf 8781505959783715618958) (lf 120959567364132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2039977) (lf 1116985074618007563) (lf 120958292295716))) (node (node (node (lf 9961593105863866925062) (lf 990869989521391630) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106115557187757) (lf 130855843250284) (lf 106115557187757) (lf 106115557187757)) (lf 141304224768221) (lf 8855247886883911794712)) (node (node (lf 981886983952629915) (lf 936852086518677524) (lf 981886983952629915) (lf 981886983952629915)) (lf 1761491) (lf 3227907) (lf 9297969753449839362088)) (node (node (lf 29139809902627) (lf 990879885126041632) (lf 29139809902627) (lf 29139809902627)) (lf 140202833862871) (lf 3195211) (lf 135802974748686)) (node (node (lf 132504104607913) (lf 846773494217146416) (lf 132504104607913) (lf 132504104607913)) (lf 69826438291503) (lf 1008893187614048286) (lf 1112519961656279088))) (node (node (node (lf 14027202705) (lf 8781496933888400261134) (lf 14027202705) (lf 14027202705)) (lf 12953575583) (lf 141304358756543) (lf 9298275989428408090648)) (node (node (lf 14832607389) (lf 8781650059574266019860) (lf 14832607389) (lf 14832607389)) (lf 9076798001593970114710) (lf 3227925) (lf 9371954888128416448552)) (node (node (lf 11879653543) (lf 846764698124124192) (lf 11879653543) (lf 11879653543)) (lf 70925010329633) (lf 3178861) (lf 806232304564568090)) (node (node (lf 103366442524850) (lf 9445723854422925869104) (lf 103366442524850) (lf 103366442524850)) (lf 17248952559) (lf 1008911879311720512) (lf 16577593542))))) (node (node (node (node (node (lf 286725) (lf 135804585902174) (lf 286725) (lf 286725)) (node (lf 1515687) (lf 1153018270220910640) (lf 1515687) (lf 1515687)) (lf 17248952497) (lf 783712107270357016)) (node (node (lf 1812111379) (lf 108861181493262) (lf 1812111379) (lf 1812111379)) (lf 17114325167) (lf 9445881518900173848766) (lf 963857192145567774)) (node (node (lf 18144022421519) (lf 891800697484607514) (lf 18144022421519) (lf 18144022421519)) (lf 712729) (lf 3195163) (lf 9372062974519473537064)) (node (node (lf 15772016813) (lf 999907979665588256) (lf 15772016813) (lf 15772016813)) (lf 123710025212113) (lf 3342701) (lf 1112485875318915098))) (node (node (node (lf 303109) (lf 666610812592488462) (lf 303109) (lf 303109)) (node (lf 8120705081) (lf 999902478617788476) (lf 8120705081) (lf 8120705081)) (lf 974951) (lf 8855148807692109463576)) (node (node (lf 5838725143) (lf 6493947549655459119124) (lf 5838725143) (lf 5838725143)) (lf 9445602264933327044768) (lf 70926889525313) (lf 1080969474155085888)) (node (node (lf 8191210140627843072142) (lf 9445525683944693301274) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14967070875) (lf 3326245) (lf 8265006138411358617658)) (node (node (lf 1433647) (lf 114361020842020) (lf 1433647) (lf 1433647)) (lf 13208400242012121219110) (lf 3359103) (lf 135803645984800))) (node (node (node (lf 11544002704) (lf 6936696425724523053070) (lf 11544002704) (lf 11544002704)) (node (lf 68723839311931) (lf 1071978770393317470) (lf 68723839311931) (lf 68723839311931)) (lf 17114816699) (lf 8855211858086892765208)) (node (node (lf 101165338640532) (lf 999880487445233684) (lf 101165338640532) (lf 101165338640532)) (lf 1917146) (lf 141304224686305) (lf 7084324435803647606824)) (node (node (lf 106113677893777) (lf 1071971070859132954) (lf 106113677893777) (lf 106113677893777)) (lf 1135030266232520860) (lf 3178813) (lf 9298276029010826690656)) (node (node (lf 62125695688745) (lf 13959528484) (lf 62125695688745) (lf 62125695688745)) (lf 16846282987) (lf 711652313672171544) (lf 1112492473865175088))) (node (node (node (lf 86871083442310) (lf 891809492772454414) (lf 86871083442310) (lf 86871083442310)) (node (lf 139100905906333) (lf 1071978764487721054) (lf 139100905906333) (lf 139100905906333)) (lf 1153060609606779068) (lf 8855301930079440338968)) (node (node (lf 10537361557) (lf 114362498056212) (lf 10537361557) (lf 10537361557)) (lf 14698569875) (lf 3227913) (lf 9297996775047603634216)) (node (node (lf 10773132750418740527108) (lf 6936768493214165762080) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1144037465621479638) (lf 3178845) (lf 98415821029390)) (node (node (lf 1482931) (lf 999907980739330096) (lf 1482931) (lf 1482931)) (lf 140203907735783) (lf 1008898685172187176) (lf 114361827221564)))) (node (node (node (node (lf 548871) (lf 135805659644014) (lf 548871) (lf 548871)) (node (lf 1466535) (lf 999907981544636476) (lf 1466535) (lf 1466535)) (lf 111830139851395718072385586) (lf 963856092365504536)) (node (node (lf 7748434236364146507923) (lf 999913476015767566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738222010401) (lf 70927023841377) (lf 837761900137103400)) (node (node (lf 88521357615247) (lf 792718200034066458) (lf 88521357615247) (lf 88521357615247)) (lf 991257) (lf 3326235) (lf 7084360466799689891884)) (node (node (lf 128654538801314) (lf 990906277968969760) (lf 128654538801314) (lf 128654538801314)) (lf 123710025113761) (lf 3482023) (lf 98417028399136))) (node (node (node (lf 2617368583) (lf 666610817424326670) (lf 2617368583) (lf 2617368583)) (node (lf 12953526441) (lf 1153024867290677308) (lf 12953526441) (lf 12953526441)) (lf 2023639) (lf 6862945483724127797272)) (node (node (lf 14429642899) (lf 9445426601454356086804) (lf 14429642899) (lf 14429642899)) (lf 15436792007) (lf 70926620958785) (lf 1135030261869674592)) (node (node (lf 1297089473536073758) (lf 8191201130125690634266) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 1810525) (lf 3244337) (lf 9150593972437638709312)) (node (node (lf 61026049777679) (lf 108864268107812) (lf 61026049777679) (lf 61026049777679)) (lf 1974503) (lf 3211649) (lf 1071955128343183392))) (node (node (node (lf 1409180) (lf 8191075022739054264334) (lf 1409180) (lf 1409180)) (node (lf 35738221977645) (lf 999920077514719324) (lf 35738221977645) (lf 35738221977645)) (lf 68727732019293) (lf 8264925054926368129048)) (node (node (lf 32437673615379) (lf 891809493175107604) (lf 32437673615379) (lf 32437673615379)) (lf 132506252353681) (lf 141303419248833) (lf 9297933724652820332584)) (node (node (lf 123708011454609) (lf 9445732849527552720922) (lf 123708011454609) (lf 123708011454609)) (lf 69825498701903) (lf 3309885) (lf 806232303759261710)) (node (node (lf 11216124826914795126824) (lf 120953527566372) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 68727060930605) (lf 963853892805378072) (lf 114361021423664))) (node (node (node (lf 10805715087) (lf 792711606990929934) (lf 10805715087) (lf 10805715087)) (lf 4362592315) (lf 70927023726687) (lf 8855446045267516456984)) (node (node (lf 10805813397) (lf 1153030366191157268) (lf 10805813397) (lf 10805813397)) (lf 1810581) (lf 3211535) (lf 8855301938875533361192)) (node (node (lf 11342766243) (lf 8191147090228696973344) (lf 11342766243) (lf 11342766243)) (lf 1144036915530088606) (lf 3293533) (lf 1112485874916261908)) (node (node (lf 1482805) (lf 999913478297468976) (lf 1482805) (lf 1482805)) (lf 1144046262788341934) (lf 864786795630952494) (lf 1112510066856788028)))) (node (node (node (node (lf 548883) (lf 1153042462899437660) (lf 548883) (lf 548883)) (node (lf 1368215) (lf 990906279848017980) (lf 1368215) (lf 1368215)) (lf 2056371) (lf 1116978479696379928)) (node (node (lf 1243022086067363858) (lf 990869990595592206) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 70922862469153) (lf 70927023808577) (lf 1080956280015552552)) (node (node (lf 122608365609119) (lf 84669643391002) (lf 122608365609119) (lf 122608365609119)) (lf 6241869851) (lf 3277089) (lf 8855301941074556616748)) (node (node (lf 1417261) (lf 1153035864554602528) (lf 1417261) (lf 1417261)) (lf 141302345474209) (lf 3375481) (lf 792721503333777440))) (node (node (node (lf 13355901063) (lf 6493947546356924235790) (lf 13355901063) (lf 13355901063)) (node (lf 9150449853405299277976) (lf 13960265836) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8523849851) (lf 9150341748868272947224)) (node (node (lf 1677910037) (lf 936836693355659284) (lf 1677910037) (lf 1677910037)) (lf 647235) (lf 141304359002305) (lf 7084324430306089467934)) (node (node (lf 106113677910173) (lf 114362498105370) (lf 106113677910173) (lf 106113677910173)) (lf 191323345494106) (lf 3391797) (lf 9298239982621621616704)) (node (node (lf 16040452263) (lf 103361341259812) (lf 16040452263) (lf 16040452263)) (lf 16175128745) (lf 92369446264872) (lf 135802302988324))) (node (node (node (lf 43433863667727) (lf 846754799298052110) (lf 43433863667727) (lf 43433863667727)) (node (lf 11658900736126696767532) (lf 122059750211678) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 68727329366109) (lf 7084360455804573614104)) (node (node (lf 120409073901723) (lf 8781442893991406600212) (lf 120409073901723) (lf 120409073901723)) (lf 131956429430928) (lf 9482761497348356702400) (lf 7084360464600666636328)) (node (node (lf 1335331) (lf 846764694902702112) (lf 1335331) (lf 1335331)) (lf 105784551419033653416149022) (lf 3440961) (lf 1112485874513608718)) (node (node (lf 132503030849681) (lf 936852088397725744) (lf 132503030849681) (lf 132503030849681)) (lf 1639378441399517228) (lf 1134990678645768216) (lf 999897535378866224))) (node (node (node (lf 114909770817679) (lf 936852086116024334) (lf 114909770817679) (lf 114909770817679)) (lf 8523341871) (lf 141304358985951) (lf 9150666008041444212760)) (node (node (lf 121508719763613) (lf 1071971070456479764) (lf 121508719763613) (lf 121508719763613)) (lf 1108007568553951382) (lf 3326223) (lf 8855401018067335692328)) (node (node (lf 31339370061861) (lf 891816091050278944) (lf 31339370061861) (lf 31339370061861)) (lf 53332690051105) (lf 3318163) (lf 135799619026964)) (node (node (lf 93091568025198314593337380) (lf 8191345257408394657840) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 62129856946225) (lf 1135006071808557108) (lf 1153024870713393212)))) (node (node (node (node (lf 1335431) (lf 135805658841196) (lf 1335431) (lf 1335431)) (node (lf 4362543157) (lf 1153035866433650748) (lf 4362543157) (lf 4362543157)) (lf 8121131061) (lf 6641539518842936737816)) (node (node (lf 99516339658901) (lf 8781650056275731136526) (lf 99516339658901) (lf 99516339658901)) (lf 141300197728417) (lf 70926889590897) (lf 864786796436258862)) (node (node (lf 7010483411371519295630) (lf 8117360110635189665818) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16846135515) (lf 3195173) (lf 9297996781644673400884)) (node (node (lf 59927477723173) (lf 8781650066171335786528) (lf 59927477723173) (lf 59927477723173)) (lf 1153045214564941984) (lf 3187075) (lf 135802974896160))) (node (node (node (lf 1188972293469028356) (lf 693632415188598798) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 9224227824150620029082) (lf 120959567495260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16980599019) (lf 6862963498122637312024)) (node (node (lf 270361) (lf 846758097832935444) (lf 270361) (lf 270361)) (lf 876611) (lf 141304358904001) (lf 8265006123018195828766)) (node (node (lf 123705863954577) (lf 1153030366593810458) (lf 123705863954577) (lf 123705863954577)) (lf 139103053766813) (lf 3424567) (lf 9150593984532266614870)) (node (node (lf 1450033) (lf 13288439844) (lf 1450033) (lf 1450033)) (lf 136355549855912) (lf 1116985074618228776) (lf 12013371428))) (node (node (node (lf 9961593105864873598986) (lf 999877188910350350) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106115557187741) (lf 140751448047724) (lf 106115557187741) (lf 106115557187741)) (lf 139105067049149) (lf 9150395792063801491480)) (node (node (lf 981886983818403986) (lf 8191201126827155750932) (lf 981886983818403986) (lf 981886983818403986)) (lf 1794259) (lf 3260675) (lf 9371756729744811786280)) (node (node (lf 29140078370853) (lf 999887084515000352) (lf 29140078370853) (lf 29140078370853)) (lf 140202833862815) (lf 3260747) (lf 114361222938638)) (node (node (lf 132504104607889) (lf 8781496952580097933360) (lf 132504104607889) (lf 132504104607889)) (lf 110620845065368920025317422) (lf 1116979578671136798) (lf 1153019922709741616))) (node (node (node (lf 114910844690577) (lf 9445579720543152078862) (lf 114910844690577) (lf 114910844690577)) (lf 17114341567) (lf 140204578824415) (lf 9372062965723380514840)) (node (node (lf 8117414157133615939732) (lf 1071938082557493268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 794711) (lf 3277077) (lf 9150666016837537234984)) (node (node (lf 12416589993) (lf 8781496943784004911136) (lf 12416589993) (lf 12416589993)) (lf 8657838173) (lf 3195245) (lf 1112477079225761818)) (node (node (lf 103366241173652) (lf 999895881548021808) (lf 103366241173652) (lf 103366241173652)) (lf 16175194321) (lf 1080969473349779520) (lf 135804585820254))))) (node (node (node (node (node (lf 548869) (lf 13960110188) (lf 548869) (lf 548869)) (node (lf 1515671) (lf 9445804919216218685488) (lf 1515671) (lf 1515671)) (lf 16174948529) (lf 810733705034629144)) (node (node (lf 5570207763) (lf 1071965572495687694) (lf 5570207763) (lf 5570207763)) (lf 17114325151) (lf 2105473) (lf 1008893188419354654)) (node (node (lf 52229017165839) (lf 936836693758312474) (lf 52229017165839) (lf 52229017165839)) (lf 991329) (lf 3244315) (lf 9372080988917983051816)) (node (node (lf 12550774947) (lf 108862389452832) (lf 12550774947) (lf 12550774947)) (lf 141302345490653) (lf 3162479) (lf 114361223036954))) (node (node (node (lf 2483200005) (lf 6493920524759159963662) (lf 2483200005) (lf 2483200005)) (node (lf 12953526453) (lf 8781650081564498575420) (lf 12953526453) (lf 12953526453)) (lf 2040055) (lf 9297870665461944008728)) (node (node (lf 10671562903) (lf 936833394820726804) (lf 10671562903) (lf 10671562903)) (lf 9445602263833815416992) (lf 70926889394241) (lf 1135012669683630144)) (node (node (lf 1318945) (lf 891816090647625754) (lf 1318945) (lf 1318945)) (lf 14698569883) (lf 3457321) (lf 9298023806540972556346)) (node (node (lf 26941189316623) (lf 990888681219162148) (lf 26941189316623) (lf 26941189316623)) (lf 16040911047) (lf 3383707) (lf 1112510064977739808))) (node (node (node (lf 1278096) (lf 891800696679301134) (lf 1278096) (lf 1278096)) (node (lf 33539064504365) (lf 1153043563686133854) (lf 33539064504365) (lf 33539064504365)) (lf 16846250171) (lf 9150359763266782461976)) (node (node (lf 101165808427158) (lf 81371108507668) (lf 101165808427158) (lf 101165808427158)) (lf 7449862223) (lf 141304224686273) (lf 8264916056523206393896)) (node (node (lf 123708011454621) (lf 1153035864151949338) (lf 123708011454621) (lf 123708011454621)) (lf 1826911) (lf 3195197) (lf 9372063005305799114848)) (node (node (lf 35737416605737) (lf 130855843250212) (lf 35737416605737) (lf 35737416605737)) (lf 1958123) (lf 756688309945958424) (lf 108863665078320))) (node (node (node (lf 95667176464518) (lf 936845489046159374) (lf 95667176464518) (lf 95667176464518)) (node (lf 7084401006900703232156) (lf 1153052355081388140) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 139104999932092) (lf 8265105198911463276568)) (node (node (lf 12684861595) (lf 999907978860281876) (lf 12684861595) (lf 12684861595)) (lf 1810643) (lf 3260681) (lf 9371783751342576058408)) (node (node (lf 10773132750418941878276) (lf 891809493980413984) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 1008928926708973726) (lf 3195229) (lf 135799216373774)) (node (node (lf 1532083) (lf 108863463194672) (lf 1532083) (lf 1532083)) (lf 1144046262788374758) (lf 1134999474738790440) (lf 114361826730044)))) (node (node (node (node (lf 155659) (lf 140751448465536) (lf 155659) (lf 155659)) (node (lf 1466519) (lf 108864268501052) (lf 1466519) (lf 1466519)) (lf 2056439) (lf 1008892088639291416)) (node (node (lf 1220629) (lf 114358739632142) (lf 1220629) (lf 1220629)) (lf 35738221944865) (lf 70927023841345) (lf 864783497901375528)) (node (node (lf 122606352326811) (lf 846761396367818778) (lf 122606352326811) (lf 122606352326811)) (lf 1794139) (lf 3178785) (lf 9297969755648862617644)) (node (node (lf 128655344124076) (lf 999913477223727136) (lf 128655344124076) (lf 128655344124076)) (lf 141302345490593) (lf 3391859) (lf 135800423743520))) (node (node (node (lf 10134610055) (lf 8781316789903305113614) (lf 10134610055) (lf 10134610055)) (node (lf 12953526425) (lf 9445804925813288452156) (lf 12953526425) (lf 12953526425)) (lf 13872528070710259515448) (lf 7084306412609045069848)) (node (node (lf 10671546503) (lf 720657306655916052) (lf 10671546503) (lf 10671546503)) (lf 14362927238) (lf 70926084087873) (lf 1117019161895043174)) (node (node (lf 10625756967207516225560) (lf 846761399589240858) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1567320846489067610) (lf 3260721) (lf 9298167925027583557696)) (node (node (lf 61027123585039) (lf 114361826246692) (lf 61027123585039) (lf 61027123585039)) (lf 2040039) (lf 92368640958504) (lf 1112519960582537248))) (node (node (node (lf 1171471) (lf 720654012952870926) (lf 1171471) (lf 1171471)) (node (lf 68723839311925) (lf 120960238583900) (lf 68723839311925) (lf 68723839311925)) (lf 70926889492573) (lf 9150368770466037219352)) (node (node (lf 10404368998033136959498) (lf 936845489448812564) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 16107962577) (lf 9482770506747171700960) (lf 9371720700947792756776)) (node (node (lf 8265006124671624773784) (lf 1071941381092376602) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 69825498701855) (lf 3326269) (lf 1112477078420455438)) (node (node (lf 11216124835161333678124) (lf 1071977664975962148) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1639378441600868458) (lf 1008889889079164952) (lf 135803646115888))) (node (node (node (lf 11879456911) (lf 8781442890692871716878) (lf 11879456911) (lf 11879456911)) (lf 8523358271) (lf 115457138711704186634747966) (lf 9150593950447406153752)) (node (node (lf 103914654638229) (lf 990906277163663380) (lf 103914654638229) (lf 103914654638229)) (lf 14765670548) (lf 3244303) (lf 9150449844055423057960)) (node (node (lf 11745435815) (lf 792721502595579936) (lf 11745435815) (lf 11745435815)) (lf 1843297) (lf 3342685) (lf 135802974797844)) (node (node (lf 31339638464533) (lf 114361021333552) (lf 31339638464533) (lf 31339638464533)) (lf 1144045712696983726) (lf 1008901983707070510) (lf 999902483382517820)))) (node (node (node (node (lf 548899) (lf 1153057309057876060) (lf 548899) (lf 548899)) (node (lf 2023591) (lf 999913479102775356) (lf 2023591) (lf 2023591)) (lf 1728691) (lf 1134992878205894680)) (node (node (lf 10182836929063844724740) (lf 8781641049076476379150) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 96718788228421268288241696) (lf 70927023743073) (lf 1116985077034582056)) (node (node (lf 87421577519247) (lf 6936768489915630878746) (lf 87421577519247) (lf 87421577519247)) (lf 6376087579) (lf 3293473) (lf 9298023798844391161900)) (node (node (lf 33538393350181) (lf 990879886200242208) (lf 33538393350181) (lf 33538393350181)) (lf 141302345375905) (lf 3408249) (lf 1112485875721568288))) (node (node (node (lf 13356032135) (lf 6936669404126758780942) (lf 13356032135) (lf 13356032135)) (node (lf 1531963) (lf 130855843971182) (lf 1531963) (lf 1531963)) (lf 8389615675) (lf 9297915701458217795608)) (node (node (lf 2214797333) (lf 720657311487754260) (lf 2214797333) (lf 2214797333)) (lf 745551) (lf 141304358969569) (lf 8264916051025648255006)) (node (node (lf 123705863954589) (lf 999907979262935066) (lf 123705863954589) (lf 123705863954589)) (lf 191323345518685) (lf 3473717) (lf 9372026958916594040896)) (node (node (lf 16040583343) (lf 1153024867290284068) (lf 16040583343) (lf 16040583343)) (lf 2040049) (lf 810740295393411083) (lf 13960110116))) (node (node (node (lf 9961448981879698046982) (lf 108861180903438) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11658900734477227950124) (lf 1071978771064406110) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 68726792364093) (lf 7896017195049270280216)) (node (node (lf 837756402579759250) (lf 9445525680646158417940) (lf 837756402579759250) (lf 837756402579759250)) (lf 131956429430928) (lf 3162371) (lf 8264952085320225423400)) (node (node (lf 2617548835) (lf 108862388863008) (lf 2617548835) (lf 2617548835)) (lf 105785658228184424664121374) (lf 3547567) (lf 846775145766289422)) (node (node (lf 106114751766673) (lf 8117414165925346115632) (lf 106114751766673) (lf 106114751766673)) (lf 1639378441600868396) (lf 105563586428992) (lf 98418102730800))) (node (node (node (lf 11879587985) (lf 8191201123528620867598) (lf 11879587985) (lf 11879587985)) (lf 12953575611) (lf 141304358887647) (lf 9298239960631389061144)) (node (node (lf 12684861589) (lf 1153035863749296148) (lf 12684861589) (lf 12684861589)) (lf 1108003719927611542) (lf 3178773) (lf 9150593959243499175976)) (node (node (lf 3288670245) (lf 936852087323983904) (lf 3288670245) (lf 3288670245)) (lf 8657838175) (lf 3309923) (lf 1071955127537877012)) (node (node (lf 93091568025198314593337364) (lf 990888682293264432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 70926084202545) (lf 864793392700719162) (lf 1153057306910392380)))) (node (node (node (node (lf 1335443) (lf 1153052358504087662) (lf 1335443) (lf 1335443)) (node (lf 3825639465) (lf 8191345264005464424508) (lf 3825639465) (lf 3825639465)) (lf 8389566517) (lf 6862900447727854010392)) (node (node (lf 10537345173) (lf 9445732842930482954254) (lf 10537345173) (lf 10537345173)) (lf 7121298999747529801888) (lf 70926889590881) (lf 963869286773473332)) (node (node (lf 8191075032088930599054) (lf 8191147086930162090010) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 14832853147) (lf 3227941) (lf 8265006135112823734324)) (node (node (lf 1450157) (lf 1071944679627259936) (lf 1450157) (lf 1450157)) (lf 1153045214430625952) (lf 3219847) (lf 114359947124768))) (node (node (node (lf 122891) (lf 8781343811501069385742) (lf 122891) (lf 122891)) (node (lf 1548349) (lf 1071977670881689692) (lf 1548349) (lf 1548349)) (lf 16980599003) (lf 7084324427007554584600)) (node (node (lf 828750302635278484) (lf 108861583556628) (lf 828750302635278484) (lf 828750302635278484)) (lf 876635) (lf 141304358772929) (lf 8855446048566051340318)) (node (node (lf 88521223381137) (lf 990906277566316570) (lf 88521223381137) (lf 88521223381137)) (lf 16980386013) (lf 3522871) (lf 9150666047623862812768)) (node (node (lf 26941189365801) (lf 130855172161572) (lf 26941189365801) (lf 26941189365801)) (lf 1925227) (lf 1135039055815114763) (lf 130853897093156))) (node (node (node (lf 87420906365063) (lf 78072573624334) (lf 87420906365063) (lf 87420906365063)) (node (lf 106115557138605) (lf 1153052360450244718) (lf 106115557138605) (lf 106115557138605)) (lf 141304224522429) (lf 9297969744653746339864)) (node (node (lf 981886983952621714) (lf 846758101054357524) (lf 981886983952621714) (lf 981886983952621714)) (lf 1728659) (lf 3326211) (lf 7084387486198430908456)) (node (node (lf 88253503491431971867082756) (lf 87968178274336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140202699612375) (lf 3293515) (lf 135803645837326)) (node (node (lf 8855301943827497320616) (lf 9445579739234849751088) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 110621361578709332567638062) (lf 1134993977180651550) (lf 1153057306105086000))) (node (node (node (lf 936845490254913678) (lf 114362498007054) (lf 936845490254913678) (lf 936845490254913678)) (lf 12819325087) (lf 9445881521099734106334) (lf 9372080980121890029592)) (node (node (lf 1302559) (lf 9445804903823055896596) (lf 1302559) (lf 1302559)) (lf 8120967255) (lf 3293461) (lf 9298239969427482083368)) (node (node (lf 101166882300070) (lf 9445579730438756728864) (lf 101166882300070) (lf 101166882300070)) (lf 6510321697) (lf 3244397) (lf 98416625745946)) (node (node (lf 93696104730989123072213014) (lf 8781650074967428808752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16175194289) (lf 1135012668878323776) (lf 120960239165532))))))
set_option maxRecDepth 524288 in
private def p17712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2c2be859f0a562b540e8817712ad2b56164898505962624148898b158b10041c582ce9567038c02349278dca090436d4353845e0a7a0a8c15106a6283c03682b9056e2b345058049032a0f4c2d6c5810b1215ac19a415195b20d4c03682b902a203fc089810d0b5a249c56483d3058e29245628a4b072e2aca493c35300da2b640a880ff022604342d68a89124e2b16036848705222b340238469026a17fa493c57b0b3a140c49382c7158a2a8c5868ad512792a8e15d82b715452b1656288ed15ab0e5c16a4ac591d610044764927948e175e1cb82d08b5b0aec15c82b7146a28cc49a83d3058e15ec2d68a3682a32b641a9806d05722b3403481a502a2175c57e82b70afa16042cf85890a5615ac0e7829105a20dbc1cb83331481175e1a9806d096205465668ad900da0aec15c82b7146a249c51883d3051215ec2bf85810b3a164c2c4850309f615ac199836f02a2054c07680e30166239449a80850046034c12080908b5b16742818ad48a2b01d4258c38d05a10d4e15c85150bae28345078975141201c456e83d30afa16042cf85890a2216b42b582c714222b14509829506f612c41a9812c958b0adc20082d506de0e441998a0a8baf2b6428a82b9056e175c1478aff01fe2c040388ac51616167c2be856715920f4c163893914922c241998a3d161f03a40234b0b80e21444094812d06de0b540238b0b058e0dec1ba8b0d01d229042008a3e961b24ec200893c961724dc05b80e511cd2b1628a85d715fe03fc5808071051e2b6415d82b9056e2b1456483d3058e2924584812d0a22167c2828567019e0ccc0428a3d150a23a2584c36f06f62c1616a840114952c061478ad9057228cc51a83d30afa167c288837902592bfe2eb828f15b2145415c892700e201a40d281cf0a56167c2be8afd95920f4c16381b91491249e56c82b9146a2c041e945d78a2a06f44c08acb130a01c42bd8581058e16742c489890a0615ac49380ff15fa241457f82a313160a442eb85ff01d211a257fc2b708020b541b783910666260a57ec2bb056e2b560dc80d100ce08dc572801d0586064a493c07115cd22ce49a88e515aa28c228ac515141e2b6c28a8a0900e222cc4938af582322c12459c2b90a2a283c1e9857d0b3e14ac2bd859d0a0628240388975037a0aec15b88b314260a8c14a85ff039e11a40d28a8500d2236407f8aa2916701c457e451585722b6457f80ff023222cc147851515ea24e228ac28f15b20ae456283d3146a01c44de817703a214bc2c48515160f04b4581c36f05a12b1614782bb056e15ec2be85810b3a167c2c485030a5615ac06781d1010a05dc4dc8071117e0adc5428335137522ce57f80ff15b20aec15b898115962b14038857b0afa16042ce859f0b12140c295856b019e02144598a8513060ccc4ab836f05aa2c0c0bb81d096070a44201898a95ff2b6457f828f16052c16192806500d2006c06f818300912c0e15c82b716020f4c51a807100d2069402481cf0a56167c2b38185058a0c6419a8a3c960315f42cf852b039e07440d2817700d201c44dc4aff9302261c5658071033615f4034859f034a14ac0e7829113162bf6201838b05a92bd61e9857d0b3e144457a4afb86320b1257cc1b9078e064c00e806695ef0fec23983ea95eb02f40944af38b121452578c59f0acd2bbe1fd8aed878e0faa575c31915c92ba60368ae7837201a2572c3c705892b8e18c836895bf0c6423b8ade95c30c6456fc38706d12b7656c8a0f15b706644d64ad9832e066c4de4ad7871203cc18c8369068a11f42314ad5811214e2569c3c703252b4619280d8959f1c5c02185fe95930ae45218ac914192b360368a8c95970ae44c389751593066c1e94ac7885a10a41b64285885a10a41b2411b82360a140354ac58226046448245098b121422561c47706d12b061e98abf8b0615b255ec1eb03d2008255dc1b900d52ae60dc8066956f15d42984ab582260d9a2c1c5750b050f861f082c4815b02b417a4a9788520a0454b44838852120a559c40105a903be07a80ef05dd2ac6275859d09c12abe1c483448ac315841604aad84fa0a822d2c59309c916362c685a49557167c2be4433884e10ca04fc09f01850476103820302392aa62a985a78b4e1692553c3170212033a552c213054905160a282a2954702140674aa1816207de16d82f68247048c0fb4a9f87f20fdc52d4a9d84f60a9254dc28507d1076e116827d03b60a820fbc1e103ed10ee214843b08fd16362d385948a4f163429345998aaa14d62cd859883fb07940fe41238a6a165a08fc11f0426048a54cc59f0a2114d62d18534952f111424141fb83ca07ea54ac4370473078c11c44fd8b1213f229cc31f01b107e60f281f8815310b405482db05e90a9e0ff85390aa5032620982ee8183032410380c085470a9c10182a295271cc43a184ab0e8d2a460878a8f81120362546c0f3008d2a2e06380c5151303b40234a87813e011a08ac0c7022a086209cc22f0272031a542c0f9008d2a0e2c4856a8a4715d42914a818642106253fc1ab00b529f619282c494f70ff41694a7980f629da02dc03f00b529de0cf804894eb167c27145398b4e14e2539c3a7056129c605b812a94df16742754a6d8b3a140a535c5050b3e13b228fc5930a3d29a61408445047905f61178149018d05ee0be817b0431) (ReplayFast.packedGroup 6 0xf1c0c745338aa214ca068c19b01a1163e2c7840c80a70aec15b80528d0b2b3c353454588ee2bba1bdc23704f10d36021871684f306e41e38b0484ab030430540d1832e2712029c25501a229b42a2402f80a600bc507834d04f20dec505844f14260e5c56c437b84f200bc029844b01e62abc50682c9159a21ca13cc34d005e283c029844b037a0dec505844f14261a1443982cb05922844506840108ee0e2c26984cf046209e2342c685071628341638a11080217ee03882d286f700bc561834d005e25d40de86b5141a01c454288d906f60e4450982a301720a5403880c10b950dee03882c7142225d40de82d50802284c151829506f617ea2e8c10306f202f409544e58172008c049434d941200be029844b037a00bc1a68b0d0ba22c2416582c9163a20a422b8a4b09ca2922414ca41147e13961c584770802134c26782d5046201e413cc29f04f609e41b482c309c91746029834d161a00bc41480710ba2292c1c58b1d058e292420082d28ba300bc029834d105201c4586845714820e5c1c58b1b14760a3c1638a3f080206f405e85d10bfa08bc14f82131515221e27184f98b3e13e2414c053069a00bc4148b0d0692292a441c0b302a520a6029834d161a115c5208349005d0d360178053069a24e4443845111da11441688079110606f441482c91112211c200828f06f202f4395866d02fb05f4117898b84260a7a414c829110524e60178071127224f61a0804692731a1401748ed872222241648a46910f22141648a429107220c16482c7110d220e44182cb148920a64148a4691670b9c588482988020b3a35cc2e716290d36017805308960e1418c83450d7203cc07c80e9069a22144c388e91272040435dc28f16250d361c2844b06320d1407480f901e61144459828f069a2224476893d02022c4a1a6c38506320d3423acadf08ee0d942168aa0869b112c1c28319068a03cc22888b3051e03a407c86bb10520b9c05c847501fe0d32459c319070a262c423879d05962b6c4c4483987fa0b3a23acac706ce0da417b8475041e106227dc59309f520a641c82cb12751aee41482cb11d51ae601786b5870a1a1603882d08a630f2420c434988060b3a017c053089628d4585819b08ae114451c8b1f14660b2443f8acd08962604147802f01fe14c4074831f068a0dbc05e8349025d14c607f851793020a3c49a83e396260bb4472434d95460bee09480cb8a061674287402f930228cc164887f02a200bc06580e9063e22cc06c808f016e006c060806b058a0f8c309402f94660b2443f8981051e05443fd8935020606e4034806b005e0bec1b78b070693145c2ba8531137d0bee1a68043068a1a1c18d834905f61a121a6c6b50d6e1ae41a684bd0d752c7e51c8b1f070e0c643fd887f059628dc56dcadf08ee2b6a58fca39070e0c641a280f313020a3c074893501f2239458f80ff16252c7e074893501f2239404280f313021fe45708a69016e008c04984fb0b2614b40e781a500d201ac021801d03152c7651d845714852c6e4c3845713052c660dc8aec955f0c6455745198aa2146258bc2e9162b2c441624b139546140c2ce850f016e04a20fbc42d03ed2c461e28418961b11442298a3c961728d422b8a309613221422b8880960f0a3c0964b05832600740354b01846e064a56dcaa106c915ae00e819282a328dc1638a3280a70544029887314120b24506856b14ea25d256cc07905a12b460878ad08ad7014c5078ad914162b6c15c82b707a616042c4856b06fe0cca56cc05302a22b0e5618872959302140484ac3859228341658aeb1421014e56c805302a20adc5618b01059213ac5828ac90b5a28ea582c053158629d603c84b08afb29d42be4b0185720adc44283d30b0216242b584eb066a2202275c07909d52b0e15c8a3507a616042c4856b158628c415b833495fb08dc0c84acb864a036a561c15110fe014c1648a33059628dc079838906320d145618463078a2bea561c87f059228cc18c8389059628dc3fc87fb08b611dc1b2854b85b610622a3c38f158513ae1c982d089cb100423b83ea80a72b640a882b9056e014c565828f0a960b2c57e84eb0b3e15f42a3856707a6096452489bd03e223a454284e489d7014c565815109d60a3c2a5805515fa14445834afd851e0ae451a83d30afa167c29589bf83a205dc4dc454b85720adc43f888507a6215c2c085890a9615ac12c81f110522a14168888106de0cca272ca3d06660e041b78b0480a7054415c8acb051e13ac0d28afd05960b2402a805309ca26fc2cf857d07a62b24524893915ff0f1c53e49bf851e0ae4288852b025207440598aff07a616042c4854b04aa096411b81ed137e0f1c0c781930086007c05080b71601139614782bb05720adc584859f0afa14142a383d31546033c068825914922bfc4748081000608dc0f683c703a2063c29680430b26028427280b300792c2614782bb05720adc288852b025207440598aff07a615ec2c0859d0b12140c2a58aa3019e034412c8081046e07b44df83c7031e010c0508b0182ee22fa4dfc177137d2bfe0bb89bc95fb0ae444283d30afa167c29581d102ee215a275c28f05760ae40e7852b0a52167c2ce857d09d60f4c44282cb059200a45248a4300ae0f1c0808a7d12712b76072808901412b561bc80bd02612b2e0a88981108e)) (q (ReplayFast.packedGroup 6 0x5dc00c892914fa285c05a88db0112055c2718af10319055e4d78025007a02cc05081fb045208ac1868696816b1f943f480b50102055606c814f864e0ca420c40b593aa26bc0bb802902aa0f0c05a810b935e00fc01489d502ee053c0ac81570fc61f9c0d4818f09c6138428e8af114de05d402c81ef03e6042c26c855905b20d2c198418f935e27540bb802501a5055601f802902ee009426f84e301a702ec01e40cd861e0b1200cc13f008e01dc4ea8a19110601340ca8029135e05dc0128471078e049c3f187e7062a006446d8155019a069402d84ed09e613bc0d38ab70b4a004c0ab81cd039600f406780d307f209b4111829701460a9a066c029135e009418a8155078e00fc3f287e9031e020400981a709c613b401e80590166033405081fb05d608a420c82c508921a320d3c51d02c5063e0a78aa101a505562838a6d0b4a1594534803c829f0094171851b02c5006618a8177004a00a40c78019016b016c27684f315e22adc28681cc80330f0c042831502ee0094014803f0fc61f9c0d281a9034e12fc2b7858f003205540c9823701a6142c2838ab70b4a00f40598ab5029d00660428177004a0b8c00c84e1016a00f20c7c315007e137c2b084ed097e069402d418d86e20cc20bac02702cd056e013815b01310066013808505c6006428d85090aea08e42a081ff03de05d40af4153889e0fe41e9413f81c624a407688db1106286423880290046168c4ea8153008604fc2d583c7031a02ec2d9418d810a0c5401f818d034a016c276850509ae15d40aa8afc831b06340c78155046e121428380d282a7168c4ea80291106038c494831501da236c01f8a1908e201240ca83c7135e05dc2c881a502a616bc50483a707720fa22c8c0230052016c27684f309de2bc455b85a50b1e16440e541538046021418a84bf0ade15842c781530a0a2a9c26b415389c614ac01e80b302a62ad614481d10a1b0f2c19a44bf810a143425f8aa78aea2a860aa8b00910728542388829142e2b3443a802911062a8450889289543042402c84ed0a0a033c04282ed11b5220e238830f15c911c6441887500da11c2534c3090661220e50d888314320fd42d189d49107286c2d189d50c3228641e0859d09da2aac1e846bb8a02161230cc5a313aa28642d5c199135d168e03b8a768b430fd41e083d08b3f0654026459d805229fa2cdc2c70596285c08988748a8f0fc41fc8a1d08ee151c1d382c307cd164e1758418857f0afc19945918512220c01e458f86de0cc22bbca6d062a15dc067458b83fe16aa2c4c30f0661161e536831501a615de00a84da8aeb0c5404280d28ae703fc2b8c02900b1159e5048a1b00662ae22b1c03300d5157e084842f0abb002402c455b878206ac1ef4557806629ca2a8c03300c901ce039847180ca00cc5044115814e0452237c3c515ed10be0208aa6874b10941d24421884210ba211c42308e107d6211846e81a7010406940cf8082033a02ec03f00b907860f081f480af00fc02b4059807e01622a1c5570a8507fe2cd81fe897f154425f454f8aa2153a292c5510a4914362a8850c8a03154428044f58aa213d216cc59f05b1137e2cf84de89af167c26b451d8b3e14722acc5a30b1d15362d185a0874315d41d0453d8aea1532242c5930909136e2ce84da85c71674171453b8b3a161a28bc59d0ae110362c8840c874315dc1d042d98ac60b62160c55d0581137e2ad82c089bb157c16044db8ab20b020ffc53d03fd136629d81fe8033137400c44d789b2006225fc4df0031121626d801885c7135c00c40ad85c602b20edc4bd03b511fe214847e890310a424043e388521212046c1eb01190eae21583aa85e710b417942f5885a0bd218ec5890ae5061e00f818701b904e618e813886f715d42c5435186320e2455a431b87820f7a17cc0771519054622b833280a702f41bf8130805f28240178ac3005e2a840a883f100a60c6c3fc8351021a0be21a8caa102a22b9c18dc06d00a50be617c8af8822f0a7c113822f0141034616e832a80a72a8408b8b0b02a2034415b8a33130228c41ba828f066615b42b385750b3e1534288825903da2604147812d026203fc05980b700a62b744724117822e03fc18d8981150a239435d8b0f12690c6e08b8aa10ff61fe40308151078e2b9457b81398636106208bc11702710be65348b1882732a840a880d114662b7c029c981051e24d4081837b00a5045e55083e301fe112c0a88a3313021fe43fd828f0a2e0c7c08b80e905f202f41a28aef097e04e430c83510c192bbe58b825495bf0c7c074853901b6006c026818300d50f8e550815114661fe43fd83e3063e03a429c82df16290f8e4c0828f126a040c1f14adb957e0f5229fc1ff0aae14fa550c02f15862a8401744d388ce134a550c3f1154211dc58c45058b3e141256cc22d053d2b5e1998acf82622a6654c8566958f14440984ac3946a0fe451c4aa1946a0fd451b4a8b852a113c2ff4a4b870a0b42524c1e714d1291600d80649487110c2414a4188ae0f4a51fc7030df2124c3834a3b830a0b12509c38d05ad236613d88d9024908f60f3827f0479284618f8ae49417115c2ff49bf87020cca49cc1e7047923b60dc83c703192366103829e85ef10b417b488995e604a2281c5030126167427b4873851e073a0c4c189058920a656f8ad68d6b) (ReplayFast.packedGroup 6 0xaba387c2130406031a0ebc1d705451c3608485708e170cfc230466981f6013207ac1e703ca03d2333c6670e2e1c3c12087128ccf199c38882490e19199e122824f0e1503d607a829d08be09aa2afca6d14de0b242af40578052015a2d4c4350fc611642a685a885fb0bf439e8667060e19a239ec30d06121cf217ec2fd06060c1433746898d121a1c185860087d310741f44883858621d6215842907cd157601a82b08073083c01c8abc834f069c535842e819f157406747e988ae0c54199443f8aca0cca0c7c315031d088e05b8085012613dc5378a6d04450f8e1f18203086510f621e843f058907d613a81f48fcf09dc49c47e58066019a3f1c43503e91a5613782968c3301ec025453789b615ec1e945278a4e14da0f9c1f3151d04361c3810c8b6b03e402645b3864a16c60728a8e8b5f0c5419845ab95060cba2cfc0e115210b0602883110581167617384188b3702ec049459180ee2a22292c5250b09163e53785288afb2adc0e84573870e0d122a1c32502491436157815b85ce0bd2041c3c702b5006650c8a090a8600cc00c804700de27544d7817705620eb41d383b114360fd434a401981060394494801912ee15cc50b810301f228541ba8315017a14322bac009007915ce04187e50fd215ae2c98567864607222a3c58309b9121605e84848a87006443a8547010601fc0238a8501ca2854494801912ee040418a80bd0a85151e04185470ab303942064547925200644bb810101060bb405e8a15062a150e1bf850d82562a6419844e18356017226fc2cb14fd13662278381066d0fa6110842087430d1421e841885c302141704313888a0a06140848083e709fc06e41ef83321682041ca09010600cc1f482af035f0b6c1774083941200644bb88db016e0fa450a87e50fd221d401482b5142e150c4948325058a020c0d6cb11010f0b6c06640839432286c46d8875003225dc05b80290046020c4ea850d135d020e1f48a1514360b2c46d8a09003225dc05b8029056a285c2a18929064a0b1401189af010600f40438173135e00644bb80b700520ad450b854312520c9416280230fca1fa40ca815d01360f2427b84fb083229bc28982db00b6014c15681a505120eb40ef4087803225dc46d80b701820bbc16d819f055a19041d783030c8d020e16583bf007e1f943f187e70fd2138c27484e109f229bc049809b00b6004c00a8087010607bc0f981ad035e137c26c83130ab20f241d0841907460b6c1564543803225dc28dc0b7010a0dfc16c42b5820e0dd415a450d87820fd40bb8199007a15f41e842c195060b0227ac055035213d42b7450b8272072a1f4c7e50fd20fa446d8023003225dc05c87e50fd224a404282e7012613dc53682e1142e142618c81ca844700a411143e9863e0fa416244d7820215c225fc06f14ed121601482ba88e303a4206c19f00990fa6173853087970b1c26d43c58a0215ba02ac37500a90d2e04480dc85c7150c20642e182060c5c06742d9862a040406780cb02550aee0838379056b06a4153c12b047b2bcc278422b806e08620d4c2c90351088e0808aa300b107ee0428092839710640e4c3c9058906a60838058834f0b24084805c831b0214217415b8372064a0acc073156200f209ec2dd06461062085c2e106be0bd205ac2db05e901ce165859c80ab0c4419840518622063200cc01900a201dc036887500e6186402a40738032014403688750592285c50482cb143601dc4ea810b14320fc41fc8547143a04f409d8477074e134c1e283e680ab0b2450b82cb1436275415c82b7143226bc0bb83c707a229f42bd8585125229b429981cd016a01540d34051808e0064028887500e6166c2b3407380e60062028c10b142a006415c82b714320b2c1648a1b142e0f1c02880ff026e04d40d4850b0b0601241628195033e0c8c1b089d502a60f4450e83f109a5014600c82c9142e28241658a1b01c624a407688db010a0aec15c82b7056a28640248195033e26bc4ea80270a8e0f442bd857f0b0a29b427d853303520154028848502b60732039c0730aa200bc4ea410b80321f943f480f30216166c50d8a8d027a01b443a82c9142e0c6455782c5078a2c4423182db021b11dc1b2410b80322b3443a82cb0592286c4148a168033042c43a806d008e006408588750226285c0868929062e01b407f8a1901da04d40d488db12520104284850b0a4601240ca819f13aa26bc01381590582072c09981c90b6105661df83c1143606e416280670ad6055e224823c8267005c0b140af815602bc010410b803203fc0fd807713aa15c42798ab709da2bc428e85050266055c0ac8a19007e167c4d78177004a058c009801709be0efc1e183c1143602d446d8335019e0f2c49481cd021e042c50b41fb808e00640ab815901fe06a428484f10ae5072e285858307a106a607180ed1252069e46d818f810a033a0acc315062224a40878a1682af2854014801901fe0be44ea805909de16944d7802502ee00f417680bb11b504fe22783f907ad011603b819f008903361d382ac803311c400c8ae910e902d63f287e905d6282453983a7006a0ab420c82c506460bd200cc4710fca1fa409f804700ee27541e389af02ee00642da8a09074e0b141dc82dd07ce110c20c401988e2220c50c813f008e01340ca807713aa00a41e380cd135e))) (q (q (ReplayFast.packedGroup 6 0x1682058c9b303de289c53d802509c205dc0388877005201e44bc81ef144e02c450f837f017a00f42718af10b122b920f7c4e1144a06640f7857b0b0216145378a830a662224099840305a601c40398876911302c450f844f11120b441b783369113138403c807112f221dc0d5893283df13844d981ef14491fc61d380b48fdf0a5409944e194f2276203ec07d0fed02c6058897900f202c4546897881ab2ae41e381b9003a0b1403480d515a509fe16584e081630bb446e80b1125a09fc11188768a732224278427f80e2056e02380db86820b42058ca0d01d202c201ac03502b502c63f787f101b5006e00d803304fe14e2045c03501160abc058853881b70c7c16280ab088e1672055c31f01b6037400d80ab0a1902d6156855d01692c361738aa09617083c20b82f4942b285402d4b0986f229c24eac0fb13a9291607889d4947703dc02348b3823229140c180688e8f0f041fa8a408e7728ec034436982320da2398c8b315f5179e0d0804887d70d841f544998d32010c2f342bf857e0f5224bc731092e1cb424c8746892f125c257873a8e6312ac25484910e61031610a8205018911d618c84748507019c141806482630e04098445980521162582c033056129fe0368a88853307a40f58a7e84cf079c0f281a30532099a57bc1a515ed17fe0f481e70105150e07385428323083410581e903ce062c0c883c7037517de0f381e50be717cc2fb82490bfd1efe0bb87be82cb009c0b249df8402083c0f281eb01f22c022a1c20b041e079c0f580d70a86277a3bbc4570eed2b2e0748aca948b0c94522434f883e0d3a580c0c701412b2e18f89de937f010c31d44318a1e04aa12bc1f1033a11442184237959608dc12b454f862a26fa218c4310a9e0f5a2c5c457066d0a36146858a8a4b14941e84091804e07c4048416583e2059210cc81b103a086222ec45d0831030e11780c295f3150c06e4aed820620ea3acc7590eb61062070c08901c2028213fc27f0249109e215842707792b0e1b782d691c7079457c474383622bb223cc29b03bd10c6228829304b10fb61d380cd0aba0f9c47182f50826120a0d9c44f03650416236810486ef0ddc23683f30e8506ce1f98ac282f710141d383ed0aba06cc0bd43ed880a0fb206fc14f01bd0fb61d38a73077a157401b8431043206ce0d9847907d926fe22789be95fb0e441a44131852a04c2499c3f912652be6113821895ef079c0f48ad280830b1c0204aef957e0f5a574c19b08ae0f5a4dbc06d037226da564c0b703e22b22573c3c107952b7e148899495bb115c5594acf86ea2b3c33542fb82060bec17045378336115c29b4915936a2ab448a4573863215ca561c3c107a50d2e072834a958310a421583df83720f7a55ac27b04c20a7a439c19b10e529060cd8a40948b046452280de827f0fe414a8aa7027d2ace0988a99066d14de1e083f50a6d153e2a785848027004c04c40a7814e022c29c4503816e0b8404285028023147c0088162954f2a9c0e84ab18cd6115c5604aad8342039c0264aa7955614aa551c0e914530c7c06d4041808228a24bfc32512fd2a861d082c4953706542d04a2f84f60a7a516c3750cd62a6458342b3885610b401982b294530c5c26d4a23862a0c444a049df83d6079c06e49b7822601a24bfc08901bd161e02085868aef01042bb455b87ea156a111c023044500e61068038886b01b4559426f84de10d221cc273087102b621680ac92670a540e743dd87ea0f721aac31106a9238e54d83e690fb02ec04847f7880e0b4a3fac0090a2213e404941a78356069a26ec029035104ce00c813314f2277a099c9b710fa28bc516802502ee04cc0cc87f70fea0b141e4841905d6238c05d85a10afe169428f8323807a002c0b14133878206643fb87f5061e0b7420c83230652168451489330afe160c16380410a3e04cc26e487d8fee1fd41fe82d3059e01e4038897f10fa00a42cf8a2315ca0b7420c832309ea28a22cfc2e706722c520abc3250b3d035606a81568c33067c30c44598592016221bc385059d0bce16d82f287970c441e542d5872e01e416a434f886e11620bcc273069d05a60b481788987130c1188432886b123c211c435084504161658104887310e4211434f88720d3c21144b9846212e45564a9184c20a8a2c7c05d0b1e073a547c0e9009929a618c8a6894ff00cc0104a69870a0da250ec07505a1286e0728046943302f401e4a1780e606ac50a412982020a3c05b81288e1b0b243864a158b1e0732504c07913ab068402540d382ee034a094cb13025208f42b849af81f625de0d0804c925301e402348ff80f22a2246dc28f00a51f8e119817e8ef308540bf43df878e0fba082c3df00b500ae015810500b10f7e279837b07bd1dde0f885f48e7b0e8c1564229845207e2131c26308d10d6e167835b019919ae1ba831102a1142647a866b0a120e1447d82c911d620bc01982af0e7a0b342a880b102b51cf647a866b0a120e1447d82c90bf620ba284c8f50cd61ddc3bc82d100e20b9c41782c90a1223ea385c2950e7919ae475866b11f60b24417803311ea01c42a882af05b602c417a466b91ea032447e88f905de0bc415683ad075e0b3c1c6838b1172030447f870b017a113c33583030cf508ae01a822a817f08cc05f473d870604c238bc0b70e2707c430347118066) (ReplayFast.packedGroup 6 0x27c1f88153039e07340bb87bf00e613b42798aab06f61f043de82950366156c3c687bb09360e4c03c85ee848306843df82a108c61fcc22886f084430a440d087f282a700a4105841509020834100820f0a5614a45558a6f00e6015c02d8219103e03fc15c82c902a620645348810843b17a412085ea82f306ac1658a1482830834100817e813f027c1da81410f9610c4405809f02e60fc450b875c82832c143fc409f8f9612c404f40f582ee1eca04fc7cb0baa121c21883f103ce079440588070782027c14481790282049c1108261003203d413587ff096613041e9857b04ca087413686e70dc6166434a426d843a09b414b85550aa614d42d383e90b7616f438283cb087109960f381e50b6e16e436986d90dba0f2c1128695155210e2130c1e703ca1a2c120868c8443105407880190bf203cc2334141813e1e841478019051217540f381e5028209ac22f84c50ffe0dfc3494179813e0a240f381e5089617d400c826b028303ec20b80f705dd048e1b182fc813f17541008417041e079c0f28141003205e422581230996132413586e90612027c317412382f20064243841703ce079413086d50dbe1bbc11083e90246165c047854d069e0cb41774261890e079414e84bd099a1e8413286c104c21a2a132c1e704ca1b2c130869684cb0fa42ca85970b4e153413286c304c21a32132c34f04e6098436782650d8d09ce349869b04cb0dd4139842282f300640bc84c70d9a098434c417980321b1437882650d1d05062ea814102f2132c26086f082f317540a0823f082a05e434786f10686119a0bcc23f090e082c10081e703ca12f426384cd053e1c1c37286db0e061be41f486990b2a04d42d381790d65050611f820b04021ad426584cd053e079c0f2862d0dae1b64345830b028218aa316c2490dc21b8c3468141061618b235ac1e703ca1b5412486de8bf3079c0f289270beb079c0f28245049e1b4a2eac4310811174614882950f3103be00d8415041608040f381e50542118c3e18451082217da04fc0ef013d166e22882910de110c62ff83fd07fe1f2c1f8875d15ee00a42188a15096305dc3db443187fa0ffc3e58af70eba0fec40783f1100e0adc218856d0b3613cc3ff84b100ad166e227837d065d12c607f82c91006079c551831907c21e1c571810107121e82218c2b903ce07942c18ab707a6054c0e7844b08a21ffc144801901f609aa208c5f5048217e21e8c443150108ce20882ee832729bc27b416d82da05fa00fc01f032505c624486fa81af2be406b416d82e205b205fc2330ef202fa15fc0230b35036e15f80db12ca0f440588a8d008e2a244eb80e31196245c01180850176024c27b8a6d031e10bc07f88630aa2274a1e8c01901b6259415f84b0866304042af843081b70cc44eb82ed119602e409382bf0182170c06d8018866300641968127057e0cc40588359017a0b441c5813308d2113c2ea8a8701810cc61988863020e0dd415f84dd09e22bcc53888cb1436174448b4331857e1ad4058831106ea006406a89dd05a60fc4024819506b20f041988abf07a11ad615f832d024e1f143e180470092159c459859301f914362b7851902550d261c58348857f00644e9807912ca01c44318029057e275c3e287c30a1a0bac20c856709ea02c2286c35912ca02f401482bf13ae030417780c9056a0b6c23380b1055a03341d689dd059e0e2c0998465889e0fcc33b42bf803201e4038886312ca0afc24280b08577041c15d87f516110afe4e9838506321f143e182ed161a222446580e910c6088c48b41b183621ad20b6c16d0041059e220847e82c3009401e400582ce00140b042818e061244383420395e22aac15f418d8422080c0bf408b81ee25da00dc08b1402006c46b87dd0fbe15aa045c9f313d2022c4b98485111221c20a1c56f0a321742045c01b11fe235a00dc01b011627ec27589f281570634535870c811727cc4f480bb065a006c047807912521624064888905a212c40788143026e2494232887114022814099810908ae189a00dc01b13e60b4c4b989f30036022c58789250a06292c500408b87e225cc00d8049032a27ec1bf808b140e28141e083d10b022a0c2c5871c81170ff44f9401b93e625cc00d89fb011e01c443880c905de0b7c16d80ab0446022c49240ab844624942428a01064a0dfc3ee87df0ade146453889e901fe0ab406f836d074e0a02045c37f140a162c38c401b90f225cc038887104462494074843713d2022c055801b0a1921e616689730fba1f7c03882e710e2106409c8223087a0d1407489248e3b06840994719955a04ca20ec5670831092e129824b0e31048e20e812307d116662cc83e88487090c128824d0e3908561028215018d0d3e124834e8fef04d455a45038046140a2adc2cb0ab5099e078826683e702240f943a185860e82343c44105891626071892886b300642c489db0d0e1fdc4bd8a0f136a05dc012888910f200a401e85a509de06a426f80b114562b9441c8359019922260388877960a0eb416947f780321a1c494807911fe038c07984b111be0bbc49780b100460b6c042809309ee29bc38688790e22283a343c019017a02ec4bd88ff11bd162600c87f700f600622c2c385080e0b3a2a3c2c9007e29bc26d800d035114ce1c580b089c3040434340b1816200620f7c3c10a8e)) (q (ReplayFast.packedGroup 6 0x107606d81f1104d0866024804d01c601fa032c21900c9105608084e100861ada067c5110a1e141453780ce83a702e40e9440d820e163a107c37104be1ada0f2c1eb03ca083c1008b0084bf041c12f4381852a0e04096440b88fa11cc1ce43e98a3a05d2172c019074a2b7c4b4408d86fe02f4331402180420b9404641938326016a022c0e30089062e2b3818a82eb065c0f8817487cb03c44bb43e181c62b420d1c1a307b703dc02643d38332065c1ac413d827a0b121e8c82f01ca20fa1e5c319050a2c5a1dac1950cd209021d5c4fb0a3e004a1d4c1f10c0e26fc2e443a5867a006c14980da83f3089c0fc4397955a21521c9c09500990dae1e383138ace0c4a1b4c13d15c9004e013819700250d8e22b8adb0b150d7e13280e700fe011a1adc08b13610d3e0f880b900050cf614787ee862721d454082c4857b0c4c1b64017802e0af429281628667066c185c45703c50c062b484fb00050bf63a18aff14910bde0d1866885b303e4206410d86320432141c29103a1063e1378954830f03fc08c818f03a9059607c85b5063e0252092c06d1489026e22b8282802707c40098164812b022406c81f3024a061c05740038136000c04a42b988b60d12150c1c30b3907660ec818c853f290c3438482853b0e141628285074109060ce8240844b106c112426f955a0752112c225084216341374207840e262a128c42907a1092e128824a84c70e1c23a421f804a2b220aec21f02b9097e08481d484730b341cf421b840e2a920ffc2e70839007e00f80dc83c72bbc19a41e184f604d414f414982920d4a0b4c32506d1057620f815d03c2149c0b441dd844e097c14f4169837e05a20edc3190689075e1a280c88147068405140a5814a12020b5c4430589028e05180a588861a1a051c1dd04fa12f40a281d70292053425c82d903ba09f425e814503ae052415c814d0972028c052866106121ca2052c30d0c11028e14481dd097a09f414e84b903b605140eb814d02921204241813b0d120bdc0b583d904fa12f4150821b09720a74572882906be098c05180a50cae196417f865c814b1a7c18086a0814709c40f18425014a028c29f81ff0af215041d2840b0472092435686b105fe1aa2052c27103c6109430680a50a7e07fc2bc8541074a102c11c82490c2d0bde34582fd0d2e0bdc34942fd8492118c34c42f7832a0fc409980db093e07442958aab07ae0d6216cc48107ca1abc308830b0d550ae62228a971492120419283e0853b089c12f82a0852f04745174283862a0674577833284e710f4230426d8e7e1d04250872a801b29bc1e084db001a137a135c139154109a6216842b0559099e09c86b8831b063456c426581ce068c0264261887a118a120c19901b508860a785b0843b06640f3c17703d103be0778359032e257a077c195155a07544af80ef011622dc42781770052021405d82bf110e0582077c0ef132107560f381d5120624040cc890884330a0c0904037806e0ea415841e7920224240ea890302ee241c0ea890303ce2414444883103d21fc4485420d8b5616020f3c90503aa240c3be877b111220c40f3890b03d30fd450b41e787fa06b41d3835b07cd075653c890683a7021416c41cd87820b2c2b041c380c6027a0c8c4a5094219d20c5c47709a5054e27d8141810a0afa031c4bf00c503d60f8865e80c700e420a81e903ce079414c80f5033e29dc53c880703161d743d081d30f6e05043c382230ee2277c04580628283201c20a81e703ca2b2c2a1806388ce018c00c40f5809610540f2807704ce0be42c882d3100e119c3ff877100321ddc3db409f8f96012c3e3809f0faa2c2c388875305a601e42428792813f1f1c106820102fe012c20a8201041e0b3c21b838b071a1f4400d84330f26031c1de80bd074e1f5c23084650fb1018e0ce86668097018c0ca809f01ea1f5c0a087b1033a036c0258190828303d404f87ca81eb027c031819501ea06640cd87b303221edc025c09f00c6065420a820b0402079c0f28403009503d604f8063032a1054105820103ce079440387bd0806065c1ac8191009701c402580fb01e21184152826881df01c4024409f80c6065404f40d78712044c571406380c6067c031809f83d2079c02481d50315018e04f80d700e2179c04f80d700e2012404f80d700e2011c04f80d7040201c420a820b082e083c14c806300d2061416280ef053e0a8421a839701e612f419582f706d503be0a0820d013e035c077820102fe01c40a981c301ea178a0e1c09f01ae01c42fb41538282083404f80ef040205fc3f082910bf2100c0bb87c08283105419e846680c710c404f80d701de01c455e820d05320eac100817f082a082c03187f708061204231814102a617e409985d1026e28720a9c1e703ca070c10e80f4828305042fb80f48283079c0f286d10dbe1bac36a86f30de20f6c12487f281df10c404f80d70fae01c43ec80470806006c168836f06821f4422781b3157e0cda06bc14107e21d4c3eb84310fb20b2c04f819103421f0c201801b08a20f5c2bd8a6f01de1d4c105820f03ce07ac03c80430f26035c26b87828283027c201814102a61d943b48415041608040c881a10ea20a84231875702ee166a0a9c20b082a10c40a0820d0402083c0a981ab0322086440f8221048106ee0788a0882a7083410584310376) (ReplayFast.packedGroup 6 0xa3608082a709ad09de0128023118d08560128023119107be0f8863a808301042bd41b184d207fa06cc0bd017622c2056c0ad05ea0c9c06c41ad833e0bf40d8417b817a07ba00fc419029e14c411d801e822b085408a407780ee2912059c17b04d202ca0bdc3ff019a0e9c13482f1035a0f9c23e841881670ffc0bd80b284eb16bc1e281fa84b303343f8820d8ace094a0fac3010b1506a654a8455089a0b8a0d3c2a308d21a120a9c7090d3a010c2f6412d84ee09ec4bf40cb88ae0834520405d810a069a015c02b001a27ba015c00d005601744f080bf85ce0b1a02ec02b02a6003400d825913c100b60658a708057054c00680bf005625a4433837900fe02f402380e90662246a015c153001a02fc3e687c912d227ac4338375062200ac083801907362ab448d811f086210542af86bf079a10fa015c2c906ea0c44335802b0aca0f042a3402b820e0c4433585650ade29bc28b85470a3206a4015805d06ae0f0c096802d03ea09d41464153801a006c05f8153072606841504153951a011c54489eb01c6233c028891b02a615a21c9c06d10ce013410c80ed0573246c05588ce8543036c3e781c313c21fc44d289f1033a0f0418b89eb072a03cc09c82b905410c5e22b8adb0871016612f8058861b0de41648317019e2c1a0f7c0bb116d04461d780a903dd0086019806d086a29fc02487e50aa20614088818100420b120f7c66d061a1cfa059c1ad07d9003600680bf14ba02cc4e2899102ee0de451a81ef05da23cc1738503058e250c03f8b0e83df264405e839b03de096403f42fb81ca053c1c94109816e0bea059c00d14ba02fc51a8807101202cc079839501c304e421240b3949e27140128177083e065423187f106e2223c52d82c9005201cc27684ef09e214742d2831d000a00f40f680b3060a02ec1aa88f3021203844a1441f8092013403680ed01c6223c47980ab1285099e4e081f111dd004e0838a2c802302f405d88b4801b02fc13380130fe200340798acd05ce01340ca841f084207a4406880b0022297a210c17302ee109c4e487b70021107e3af88930eba00461ca813905721062006c463083e1084188804d032a0044164800d138e2034405817707ca006421c856d0aca148c537855f02ea11644a288f501fe0552231ca7f05610036006857b0b41004642c80111121108618880f101c600640cd8457066a078c2b283f514de25143868890883f2704528821d1115004e00982ed05ce0304163807f008e2c3c1a0811f083e10c418485c4858f0acc14c850a80271fc41cd846306e2004c163807f143610c2163c39b0fe20964045899514be0fd421040138562004a12cc29904b1004e03f8013009200a40ca84f5058d118e4e08a530ffe29440cc817704b207a44454445851e2b3a21cc31106e20542133c0bf087211144dc80f3009a065456681770ff21fec43f81e904ce28da222c9b9088a03b453f87f90ff628c41f2887f06220dc400c84570b260cbc06e85650abe24d206ec23b01b9111651888e501760dc41f2801908ae07c41808336887302fc21c82ed130202f406087f90ff62394281893501d2099c51b83f50c2510e64dc8a31073610e417583110332004451c87f90ff628dc20c8b1108e610f41f383af099d10e651880c113020dc44dc80bd0b9e066432180430c1d0b1e21c899280230b1c008443986220b1c2d085811506004402a895880230fd40bb8025002e00420f7c5cf0bca08543f140118b4207bc008857e877b05fc1de4431823e107c2ed40139092216441584310ada15942b4852314da13ec17080130871072609c81c888730064556883a88630154424442b82022c1a212c34505ce116c20c4423833602c2158c2990e220324129425980660ac43888253087a0b6c1d7839b01920bd426a808b040d00d65398035019902fe4f68a55017e108c56680f3111a0134014819504b2295c1fa817902ee270a211ca5513da263c12c8a57138602f41fa819902ee26bc058828f03a214ac29684f90b4a058400482ed012223c212cc8051006099a05fca5914aa02fc4e189ed14aa29341f280b1033605dc2118a570e8e07a42bf888d0a3e29fc0ba88f0813302640b5c3c5066902fe52689ed14b2263c05f80b108ae066c14789c302ee09640b58a5707ea2a9c3a3425993da270c03f888d131e293412c88f114362a1c1cd8941023e0dfc05e81010c4505ae22b819b100a200c12c88f1163211cc2c940bf931e27b421589c3033205dc2128a5707ea068404586c911e202fc0b5442b931e223403f835f147610a64a0822311e1109652c8aad16322b9423980d084b30a3c0f8825907561522211ca33100a200c1d381ad019a0f9c239825282d702dc322416782ce05ac23f442185460e94395429d862e24fa123c497048e0a74256849b0e950a7612384970e6e124c399418786320a72089c113030d094e216854a844b1254112415d84a60572006c03f0019073601f81cc883f097c5768848853f128c14f4411947e123424f8704853f12a4257873884db09b414f874509561cba14fc4a5094612743964171947e05c437b4287850e0a7a06ec089029e03720aac08902a90916122824f04921c92122c71b048a1c7a125c5f30822091412785f0848f125c549873f092a1caa121c2430cce092c39082470e4d090e14482430ccd)))) (q (q (q (ReplayFast.packedGroup 6 0x13c04b8a4e80c70b2c1e08093017a03d40d1801900c60dfc14680ef090a03fc0a589110b66270a0a5c37f033a0d8a031c063009e025c4008485030503d60498063029603d20d9c45706fe02f40fa8ab3049a0d8a0a5c37f065a005c06080bd0782013c0a5835f0032115c1b180c903fa2acc233824d0cbd064e3218649073e1314322417986fe0e244dc414b859602f41bf828d002e0304014814b114e1e241c482b5003201440778941033e251c07f829b02f2159c2028419041a0b741b3836d055e0ab425b847b04560ec411a847903da06940c9800282f30b2c05e837f051a24d207ac017018202f40278097138223bc111893f033e2ab400c8267033a07f431d409380c6005c0278005012625640d18019065a005c3d2804f033a15640cf856b0736263c08f820e8127005c45a80bb01820cb43cf87a3009e2564064803f03aa0d7c00c846703fa115c07a403f8176008c1e082cb007e0c54049410f8a6604ca03ecaad003101461e083f3089e13642b68583079d005e00b804f024e0014196810f11fe01e4522835900fa0bbc16d819113ce01cc27689bd11d205dc1f44017809e049c002810f11fe01e400b8a45009216240ca85d707820b2c01f81790582014400a856d0aca15a42c18a6d09f606cc21782bf115901f603e810e82f302c422b83d50b022a0c19b833506fa0c544a6410f839a0f6400b81e7009e049c002810f00e613b455580290e8e27140cb817883cf0fc454f800c839b168c0278127000a005c4f683e5134a27bc1e0801904820c5a040c08107c1005e53a801681a71d1c22b85ac802f005c069810f87ca0062069c04f024e001403984ed15561d1c40388090ad601cc27785a50052034a00bca7507ca0b2c0278127000a00fc2d189ef078227bc3e780190386269412080170ad6233a00bc02508ae02ec0f8801700060c5427f891b0a7a043c0718236835323040a08910830f0f041ee41598806006a06ec40f01b90256072809480b30b2402c400d837a0032049c159002f115c19a85650ad2136c27d80150125001e0038016830715ac526415987820b2c0a0831509ee13ec28081cd0b0e15dc2b482ab055209c40d4833482a703a400c81fd0e25025e04b8004814f0094014817702b1025e093815305da03040f38acb01d20c7c053809705ce0bb44d781fd0306061c10e8358830f1c5c10e87750395060e06d871704d5029e0f382ed012e0b9c05e8a8f063e03a45658127018226bc0c381e9014e1ed40e540a783560654165828f014e231c46283f50819029e0ca80e9024e029c305818311b228a20f4c4851351079e09382ed0182056c04b89af03ce036c1ac821d117a088c48741e7935e07f417381e704c2065c0f4821d04ee22a20f4c0bd03d109861308921114a0ed413bc71703af010c0eb426185ce0404130833b044609ae04f876d0395098604f8127030e047c05e860083cf079c05e81e90efe1e042854153824e054c03f8a85161e052c121821d039d090e48d8223119d054e031847105ee0064093819f0b6a03040fe814b039e067424281d70ee607fc47840a781d2049c05c860502a6029c06141ef820e25020f4c28f020214e413f41e79176088c48641d7817207ba0e7c8f30446250a0a5c8c104462442077c2a70ae103860b3867880bb0e140ed4005800a038402e884b14f225ac4cb821d12b5017600280e101de017447f876100f2032412981911101017647f8a750b12017403c88ff05de0b6c0a5819185a60eb4156414b93c6087451e405d934e230c4e5805d122503be002807d01c3222c4c685a313d6270410e8a4e800b001407082ed01dd04161c2826103b503be077874d060103be0c8814b05962bf417381cf03ae06ac08280ef1342257c01483f7066104160d583c107ea08744ae8963005204120ebc1c305f9073e173815b04d22bf41c2843715f6012c20c826b087a111c07d8043028a07f4121835901b608744aa4191829621244b4807f005201cc54284ef116a169401180bb007a05360bb8958829729e4176899105ee22d406081fd12b2006405d82f481c303844238967130e08744ab40e19302025e203807b127a0b5a002c4eb03ce03cc17c82ed009a0654070882b10ce216401180bb02ee0d5c00c81f1000a148429184fd09d215d404b40e181e601340ca802901c206ac03984ed09e613bc5558ab706f6169406983f503d20f5c2ad814b039e05dc1ca848f1391034e47989c504ee034a0a5c07309da2aac1fa81e907ae05dc22587b90f6e04e41a240e185ce0be454683d90386233c3e789ef036202ec20c89ed01c20e5419f814d0296102400d83f308da19dc332867907c60642070c2f913da1f3c09c89ef01e60f6407081d70812006c21d837683cf21fc07982f9009a06544f08a3503ce26e2070c0f301c10f161748186878711b400d41a788a6069a1c9c31f072502660f88315010b021404c439381d20d121c4c1f1017207d21abc3e500fe179a112c64b044a191a198c17714290a0e0bb828282f305dc0bc432795562ba20e3c1c700a50bc61fd802a84c702f405d88b8821b03cc557838906320a14130826315f603cc1c48aaf07420984178810c86030b9c17ec2690a150336066842d0e621fc217ac19d03e2067c31d42e3810a009c0f8842f0a0e13ec43e42c78d76000a150c2231291) (ReplayFast.packedGroup 6 0x45207ac33d017a04cc04e837f102a205c2c9409d8e5e198c3878939048a02743514037814e05e402981c7009e06f4031818b15fe04142b381b5059a063c07a8201007200dc1d383bc836b11a419e80bd008e172c04e870f1272092c1ac813307f20ff42fe418f8866080407a410581f204120c5c4010716062c07c81e50795052656282a280c705e402982eb014e071c17683fd059e0e7453d804f090a1fc40e9811f016202f40de8ae5078e0cac441846f087a110c22481b5036e0f9c1d784d1040e05244718063031d074e01c80e5009a0bac04a832907fa220c20c417d8d0605f430041cf82020c320e3c08b02f106ae2a78a990701014e0bc80a7037a013c0d5807f038e006450d8049032a072c1bf805311b614440e68809100e15aa0e6c4570405072e3ff82591461071e05381bd009e01fc51d8178835b1fa454c842a83570bb40bc403f890e013c01f811f0bb6132426284cd097617742ef85d90bc2106c147828b0b5105e60bc8aeb035905e605981790182013c508811f009e00d401c80bd0ede239c2cf81aa836709644724087810e0bba0d6c1ad009e00e41198368835b09a4177841706d106261ab801882f302cc0bc817387fa05cc16741878b8a06f407d80430366108c30d417981822bac05381bd009e01fc05c8a11009e00fc08f85c481df0a3c56e40d9852a113c55940a7802e029c0c480d901de0bb446a40ef802e1f6c4f8809f0446248c074848513fe0e1453e82e7074103660bc80a705da062405380ef135e013c08f80c101b2061c0d681b3820e06ac1c883a5054618820d6c91f0446234a0d5c379020e188a0c4c0a7031206ac2c282d905ee005c05e80c111ea088c0a9c94502a6271a0d5c18914f2005c0cfc48514ad062605382d90311063e30e86270492187a0c4ca790182070c053817903121214214418985ee02f406688e502a626e20bccaeb014d03be50880a781de029c00b89f9013e09644f140ef814e03bc0bc8187890a27b20bcc9ef06fe013c03f8047017a05e407b80e50032063c48d4179809e090c467835f14fa00641df81b281df029c07780171406027c12c89e681df005c0778179090a27fa0bcc0ef013e096401484f513c903be077801702f21f6c04f856a82f3027c07ac3fd06d503be00b80ef01ea235400089fe81eb027c12c89e500022332077c01701ea2354111892314fa0efc07740f58ace030404f83fd04b20d2400d84610626113c1df89a3119a02f411180f51232039c30b40b385de0b7457240a7814e005c53c8a5b016628d2053ca790386061c0598a31016606240cf80a704ca29f400c83bf02f2052c460419f87fe068c0d6418f820214343f44189816612145194187802e29441bf80bd002e271c0c38189128a040428685ae8313099453e8019077e052a0c3c37f017a005c406804f14ae0b24000828d11ea0bec4a2417386722b92059c1c30165055609980df869202c2053c37f11ca074c49a40a186a607740504073864a06241a5400181720ad40008072812f2ab448d407381720aea029c04f0736047c2ed803f820207ba00bc03f00e613b427c8aab009e025c002801700a6029c4af88af0e8e05040c740a7814e08740bd4053807e01cc2768aab009e025c002801700a6257c3a385a112aa06541ed4053807e01cc278831d009e025c00280170596029c10e8309060a1eac3d4856b05f6266c12f8354807f025c029801712de254c1e08017012e014c3c88795009e001406f88b101b200fc0ea8aad01eb036c120845703e20b1c1ea40df80a6022c120804f012e0014029808b01b6115c1e080170f2e027c4b382eb0ad60f54049896d0af6157c0ea4097817a0b2c04b80df035601cc05384f306f603d417782db02aa27344dd873d030d055607a82ef05b602f4053807309e22bcc27785a509e60dec2768aab035600a4165837f11b60a3448a80bd030e0e8c2d081c7007a008c15688be81eb01cc2798ab7017a029c0d580f5139a0fd4439835a81eb02f4053807309e22bcc165837f051a236c175808b0f66243c04989ac812f013c04b40df80a6027c07a8017033e055406080c905de094c16e80df11a227dc4d38223123a2ab406d81fd048209da06fc2cb017a0dfc146805301be26ac48688bb078203be55681b301b5037e16580bd06fe0a34014805301be248415a81cb123d037e1bf8053013e02f416583d9155a036c24280ef01fe037c0b989fd06920af20b9c3c1029505561758053013e05543e984190ace12144fa4155859602f41bf828d05d6014c04f848501de05cc07f80e5012616cc3fe8154833f014c04f80bd059612140cf80c904a606444f189e713ca072e02883490035067e50d817316060a320b9c09f123e1e142b540f580a6005c07a896912b208744c840f5809e03d404bc32d012d03d605e8053009e005c03f80f500e6029c27689c515562a6c02440f580a6013c00b807f13d627bc4d283c10092052c0d0801881bf08cc17782df01bd024e134814f0395018e080893680b7174c33782cd0ce9014e53c80170596018c4c880bd00a6016c1bf828d01de12144a180ff0b66295202dc2ed149d014e00b80631322013c47981cf06be006404989c5002e264401180bd00520b2c1a7819f09ee13f427d8a6f09ce144c02d803d00a606940b982890526077c2028a5c8127)) (q (ReplayFast.packedGroup 6 0x6ec00b8023011224ec18a80ab13a202c422b8072805306bc0c8401f801a015c00b8a5114ae202c4068001003e23d42c889f103ce0f9400c832709da116438680ff0442251200fc00d00ae005c5288a570622000402780ab128a011410c89f1032a079c1f2830b0031003600b8057000203cc494800d002e015c00080f31252295c16482f913e2079c405880d009a065401480230176271c0bb82e7142a00f40d284e3003e13e40fd89448113015c00b8a611292288417189ce80af00040448057100e096451a40578002015c044c07914f5015e00080570ace027400c8089037a024c17680ed15ca0c8404a8457014205dc05381eb040205b42338698814f159c12c87fb083102863dc87b7083102563ff88010831024e02b809d15fe022400c8029078e2b9457d830f0396115c0498095004a01cc3b881b2812b05ac0d44093914e244405d817702c20fa4271408980ae159c00081c3011216443e78a8115c902260008057013a070c08680190112115c57f8ae5061e168c4d288cf1236009403940898b4627aa042c16b028101ce0f8808480af000403980ed009a06540448057012a024c04e801900b21fc451883270a5628e414189b8812b015c3f889e080e7015c0148095013a00640cd80590fe201ca04ec3e5000102560e1825913c1024e1f883f900550226176800101e6015c1f2801903fa02244e189ed11e205dc0f880bb0d16181c06287e28113284400083e50032015c079804d032a00a415c803500b201ce4dc88e502ee02ec0b08a3909d20a441fc857c80b3121c17840578b460002029c45108ae294a01fc38d107100de16686f68003005c000803f131200fc000801700a6267c01b808b12fa00a43d687af133215ac02b899d09da2bc421c4053800200fc00b896100a625c40bb80291172098c0b084e309f20fa40a0826f12f9015e3d687af0b26104c2b5809300b22672029ca79132500fe0008053130e00fc57283c700a6013c01c80370002260c3ce83fd029e0b74177831303aa022c4c289750abe159421c4053807e0f1c57283fd074e0ab41f3855d021500fe00087a104b2260201bc0370002005c3d68301131100de575804f007e00d41fe83c7006d00fe00087a1000203344c0403790ea0b1401c8138801b0bb447a4001802e029c01b800d00ae00fc0398001012a014c04480cf103a206c2b54089802e2044409856a80a70a3c00b808900a602b40d6809d1295025600b8a2112620d6408081ab0266121406f40738002039402680730002039402680a701420a3c01f8037002e013c02980ad012a0c3c06c809d14c903660a8856f0a32236a067c37f0027066c46d81cd0a2100060538037007e0284000801704c60a3c006801314c60dfc55984530692299a009c0a1014e00dc01f8001001a030400b8263051e015c0de819b019e036402180130c7d036606081bd0026172a067c0c10c16004e1a482a280030a3c00b8013015a018c00040ad802e0274530401391f2004c47e400180022992009c01311f5028601f800d00ae00dc053801714420d6424280bd06fe03640aa403f801a00fc05080f903ca0f12050c0a7006e00340568057007e0284147801704c6033c4558509020214e426b40cf814e003402b803f006e02b40508129002e1e2c0d8893a8143005c49887f30446238407c83c4807f02b402b8037014e06f400b804f023e00fc050828f019e2a1407c80bd02f9033e053803700ae02b40448017007e013c08f800d04c603040c38600815b0034565831f015a0e14061c28503fd02b602b800d006e029c0de8017009e059413180c101420a3c074860b0546081c46c8391015a0e4c307860d09860bfc30a40a180ae003405380b1013a2bf419e409d817a0de408384dd047a04ba044c01706b2253c0e78a6480af022c4d78037002e2ab402b88f90a1222ac1bf8101062a033c131812a80af26bc556800d006e029c00b80b900ae0a841bf851b129e03641a4895080af005c01b80b9001a029c027811f007e014c06085c50c460b3431286010256010c287861b14de070402b405386f20dfc530403f8202041c4a5400d806e029c0de801714b600340298a51007e0dfc00c801300c6295c47a80eb011204b4072811680a7003401b80a7037a005c02789af00320a8c02980f90b6a02744a28297039e295c2b984b515c1027618f808903e60282029c017006e029c4d78019001a06f410388f5018602e40948152801b005c01b8a5b014e003400c828f0336014c528837f0026115c52b868500c623d404e80eb835a251204ec325069608ec233406386fe02e40774053802e00dc52d80a7001a00640cd828f037a014c2048a5f153e17f438a80430d49014e053800d0032005c01b880b101a014c4a281cf14ae0e1c09488f501f2076c22d82e90831014e05381bd009e014c03f8a8480a703a400b8037014e003400c828f11ea02e412a400d806e029c0de8017009e00fc006840914be0a5454f807f0bf900fe00b803714a22ab44a2851b011623d2006c45f001a03ec2b9400d80a60cb42438017006e029c0de804f14ae00341bc807f007d014e22f80eb0ae6005c0cf8037814e06f402981c700c6052405e8063038e014c0bc80a7009e062c19e8aff020a159c234803701ea0e0c3978663013a0d64227892b0fda1fac08086bd023a) (ReplayFast.packedGroup 6 0x29e40b6400787ea000401c805d0332001c22b804101520c540f140a983aa23fc0c74041800200e41fa805d000e1d1c1d5857e800f06641fa8177000e010202ec16902a20c54199403987ea06ec04581a101da062c060819902ee02ec32283b90c51000601c800102a60c04075403981be000653c80050152049c01c809f03260bb405e80c1030e0b9c20c800107e20fcc21b801b02260e4422d8503072605b2000c09f032604e417382ed07b2000407d845d008e0d1402e82cd0722044c1e180e08003061c00080db03fa095c0ac865a80730fd40bb812715fa0bb406080bd00720de41c180a1021603140ff403985ce050c01c81b102ae07220a1c14302b602c431983b1016902c616680b0828710dc1c280b1877218c2054c00514f2067c1fa819902ee02f405881450692100c0b280b5075e0ec437e8633060602a437a40b1852a07442978af30e1501061e08151022e06642c48a750b4205f402080b0802b050c2d7400f802a003c573409195b60cba02ac14b00aa044a037c2c50792164a004c06f018202f411f828f0c160634301817703f2181c00485c3012201fa004c00904cd024605f89b880df030411f88cf134a07f438b4063818208fc11481d900c60a3c46787171349018e05e860a807b08fc0fe802700de013c01e823f03fa009c060806f009e22d446780bd02ee0a3c03180430c16063430140638c52076431f403d818207c405d89bf0c0d009e097811501fe029c0608717033a075a004c0631389000e0f88027032e05dc05b80090006057c27e800b09ce00f2004c0b70a42148c27e84e9012200240b0402d86ea0b84081802c838318f43f3863e836f0a3c0bb821f03a22adc27f4001800210720dac001072d06ce00083d0836300043ac41af80021d920d6c0010ecd06ae0008894835300043af41a7800222120d2c00110d9068e000884e833f0004434419380021d520c8c0011059063e00088208317000441141878002209a0c1c00110f505f6000883682f3000441f416d800220d20b5c001107505a6000883282cb0004440415780021d6a0aac00110a5054e000875082a3000442a414f800220920a5c00110850526000883c828b000444c4133800220ba097c001105504b6000889c82570004437412980022142092c001112d04760008890822f0004422411580022122089c00110d50446000884c821b000444d410b8002227a083c00110c9041600088468203000445040ff8002216207cc00110c103d6000885e81db000442040eb8002215a06fc00110b5036600088a281a7000442e40cf8002222a066c0010ec5032e000874e818b00043b540b980021d82056c0010eb902ae000887e814f000444740a180021da204ec0010e9902660008866812f0dfc05c802704e9004e000832d07b2004a04ac0010025020627d84e480ef19dc244867480e706f4093832d08d20a8c1d28a8b00e5011600f81450699004e009888b010201140d1826500ee025c41540938176008c04740458102004c44580930032223c22b882b00460114424837f07122162022c0451076026442c409380262244040888b111e006442c83c10b22052c42440818026222c448886701260204424837f012a004c049882b1116020404bc84901720dfc04e883a810320ac4338891012e20ec44781890e8e034c2bf831109f6223404082be812f219c18a888f01a60622049c8671116224404b884906fe223c04580930031025e4338891012e055c44683710622223c0f383c106ae032c00c409781da219c448883b111e06241fa8315009a06541854095911e01f4049c58b157e1d1a009c4bf0025023e1bf82748027023c0098093056228c2049c08b149e27ac00c819b131a0a3c52883f5138220043ff817703a214bc5798ad50305004e0478013012a25a41bf8093119e02e404b809d804609d204ac08f0126027404a83f5056228da04ac0130126030404a80bd013a06841bf80a103320ac44dc40a18c8619140c9839f0736133425d84c9068e089431f409581260ac44c040938116004e009896913e227bc1e0801906fe013c1b140138032004c0498019017a025404ec2b114690256147837f0336073456340939326264404988b507ea15ec2c08a6d0a762a0c06984390b160adc18a898f06de0754089816908d60c6c0d285631301004e04a809d00320dfc050801314b5028646d851115561d1c51a409d853202541bf82b30ad62c1438881e707360eb408840958032024c2c08a8313221e843d2856b0872263a049c9930e8e2642047c125003229fc049808f138e296c47a8215086a115c04c894481270084518408f8032023c4d288cf13de10d401284570132246a047c019004226e451a81770e8e15fc28f817511c902261fa8747051e2a9a039ca0b0265015e01c836a809f0064120819b1349007e15184690d4d005e4f7899100320a3c52781a714b9003600c84690546014c342400180ae000400b800d14b623fc2c488fd129e02ac53a8a64801b00040068a7500ae005c51b8057002e202c406800d003e15ac47a401f80ae005c00f8a511016000404789c70192094c15683e50b460ec400c824103fa119c4f8845703e205dc24c86c0803f003402b8017101620340ff400d80ae000400b800d003e01e447f802911d6015c006801f000201e447f80290b12))) (q (q (ReplayFast.packedGroup 6 0x9e02180e90686192431d8249049e0702008c017002100960018027004a01b2013c003012a0004001806c802f024400b8981017a28d4036808b00320a3c176809514622b941bf8457061e2b5a00bc025004d003602783d31389002e00680168013002c004401b8016006a031c00b00c5013e005804e80b3002c02c40a780162a7200bc00b002d0036005800c800302fc000408381060002050c2b10001008601080008057002c015409f80160b92032c0650001027600582068137002c0f040999576000204bc00b0435024653f8000811f2b34000408981aa0002043c5ff0001021655c8000810310d4000407f8fca000203dc00b152101e62a8800080ef2c64000402f805e000203ac2790001019e033800080d701ac000403180620002039c00b081101c60dc800080df002c151406d80162782034c00b02fd0186036800080bf01a4000404582320002020c05f000100ce0308000800b00cc00040038002002c020812700e2012402385fb08062a441688341073a068400183a5000a2a1c05e85ca80830004022807500822872022c00100e20b441b782d308060fc4024893d073a000c0d081d5008a1eac3c787a701361e6a02ec3df0001016e339805d00b5010600080470682012401f8435151204dc020873a80af002c1028211054901562e985cf05fe1732025c00107d601aa01ac8ed000100a62458076804f0bb404a40258aae0002011ca23053a293200fcac100010056136829f002a129c24f8732802b0a7c39a84ad0e91002e25f8000800f114c2278358800b011c2f380fc800700040388af48003000c0008005019a02e42b580030002009c00f4003800e06bc0018259034d001e0038003000a002c47f8015013a09640824015801629e400a809f04b2041a00ac00b017a20e41b7800514f20ff403f82eb11fe0cb40cc8177027e03bc00a81e50b260964588813d08160bcc1f383af07621a5c1818690802b0dbc002800b01ee0394087801502f9001e005800701f2054c12c80ea800b0094002800b07fa008c02b40258002009400f8001004a009e3f88164804b000c00080b280470004043401f8016008c0924001800205cc00540018016009400f832d000206bc1804025803e002c00381a68017002c039800480170094005811c804b009406780350155009600180ad04b202aa002c005000601ba002c003003e0014011c00703550016002803f0006007c17680c1086e00041dc81a502f603d40bb8054800b000c002858503550016003801e8007007c01180050016011c03d81a51252068c02681ad035e03d40bb81a106b2000c0c885930ace037408f80270292069c08180b507621a02011c01f000a008c00588ff00f20cb401481a68047007c002802306b2002c0d18a79034a02f446d85110a2614742d280f5004a05dc1e983228047001407b80f101ce06440a48005034602dc00581410a0613ec0138a790a260694098834901b1007e04081250122008c05d801f0096060c07880e70252023c0bc404b8202115c025817901c604a41bf838901f1007e040811d010a0224494801e811304740448081024a03e40488097155a05e2048c081024a04740998a7911fe04a41bf80bd0122022c00fc129017a04ac0928101023a060c22b828f088a007c1a4812c8123047409988ff025229e40958101036603dc18a818308ae0a3c56b4089837604a2042c6190239020608e808114f204aa040c11d010213ac094408185da049c06081330176040407c8199135e060c0fe83a880ff082410b817f084d01762448670807f29d402e803f065a0254039c3c7015a06a409e404b862a021201fc05d00de00fc1c7807f063203cc1a282d5058a012c259807306c901fe02e803f0692033a039c319050a0b6c1d0403f80ba01bc02e838d007e0c64572856700e60804105804b014210cc2408a13048e04ec5344073871a0c64061403f80ba06ac01f8007024901be067800b15d6047202ec51500e601bc4db805d06320d4416284410902084c08d803303ed01ce4db80d7012901be4db806f159a0252037c075071e0b4202ec9b7012901561db8635060e02c42e34051948e2964085807114b221dc0854045808e100c025839d027a0b0c2f3806f01f9010606480d08073190c32082ff0c8d009e002810c803705344b4401380ee19e2007c7010dfa122437f400b814e001600380ff000e001404c800b019e0b6417c8115025e02dc17b801903e207f406080270b91002e0038012800b001c1ec8005065a0252002c00503320fd40de8007024e01fc00580cf150a27540978019036e2c3c0b5400b800e06f40bb819901120622003c0070072003c0cc802502ee16842bf85a50a3e058c0058a18801f29e400380410002049c028801b0692044c02a85650ad2003c040404194f200e4003800107820dfc02080db04820d8a020ca790116061a01cc039047e06d400380010072022c0b48093029d00e601c8a7902a900e60a88001000e0fd40de8127065a0f0422b828f03362ac4069834900e611a40224007800e16240768007155a001c2c4805d000e162408b80cb013a00040bb87470afe160428f8a8302ea062c17584390a6229f40884007800e00e402e80790082291403c8a7701b5017653c814a8083000422b8315078201e4024819503c60fc456180908073) (ReplayFast.packedGroup 5 0x6c4e0829501190026004800b090e025c002809f001a004c007400d800a003401d801d093a122c382401d800a0a02006c00d0cfe124433d400d893a122c33e40098012121c13e801d00dd002e003800d00120b341f88487012e01bc00280290016027c01380228053121c13e801d803a0292013c03b004d007604c801d009d009e013867f093e19f2013c48d092619ea011c03b00b5004e01d8012801b0004004848700de0034026825d00ea0252004c001090e001c00482390012008c24380a7045e0014013802f0c7200a431b402f80060042013c009000a00ec0118487014e08bc00380330026009c0e28024804f193c32884890ca5008e243835d050d002624380a7045e089c00280090076001c01980230ce2193432c866f02ba122424e86430ce6028c3364023800e00cc011867b0ca212a424986770cfe028c32481bf0049008e00384a3091a127c33a864f0cfa1974051815d0c8d0026002800b090e09ec053822f012e002402282868013048c09040058006121c0118005004e0022011c007005e00cc020802315ca0f1c1b0804b07660fba017c487005e00d454b8075004500d6017800300020254572808704a100be011802780ee0ecc02e4023800202aa006c487034201ba002c00502cd002e2088170800f000c0008007012a00d400e80848013000404a4007808e00040ca8025090e0684044801908d202440398291001200fc04080230016001c2e085bf0e6a051c03d874100f20dcc0178a550a6e295a005c00108d2006400b8a4f014207f4029872280130004243800a800b0a1c54b80748003000c0478011002e030401289af00320004002860302ee006c004806c800b023c0008047135e006400b8063132200f44ac40018002023c002800c8003005c02680010019001600280e90086019403c807f030202ba006c08f135e003400b81fd00320304012802700222604147805f013a07da013c08f002e03040138afb135e003400b81fd003200940088981051e017c01c805900dd00e6054804900e6132c2668055008600e202fc63f0caa010c056808303e22562024c019004a00ac243829100de1992013c08f002e03040138043030a017c00889af00320b9c1a08049015a0154118809a80931e843d28530804f023c00883c9135e003400b81fd00320304013804880cb019c032818515f502b6012828f0b9501ee09a807a8157000c04a409f845e031a013c23f004d002e04f800a8053112c01440a1802e099a000c00101410036006802480e301c42a240a983ce0092017c02f0049024654f80248117005c47b4083802e22d2036c0171181013e01a825b0105)) (q (ReplayFast.packedGroup 3 0x44004400f800a00fc00740118002001401f8095001f01640108a38801b001c5294009800600244c7800500022654005c071012900260028001068e2654003c059012900160008005090e09ca002c007000a0024116800b027601a4018816f00d5002e243800900ae00141168068801300141dd83b9002a000c2438001073e00fc1cc4005800e01840048005000e002c006800f00221c0c25684ab0df20b3437f4011800e128425284a7006e1bf2007c005000e1bbc378849d093e1bb416686e8801b005c0058009000a004406086370c6a1284317400b8002121c0058003073d002e00480030002005c01280c102ee) (q (ReplayFast.packedGroup 2 0x2a02002c001012a001c002802b0012003c1fd89950116297402880b702122b3c03e894680130014000800c800f000400480030016001a004c001000a002c0018009004a0a3c00c8aad14a6022c4a3802d00a1002e000800500060024012828f00322ab40058a530116024c4a3400b8002000c00540098006) (ReplayFast.packedGroup 0 0xc0008095000a159c0438ae5003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17712 : (runProg 6 (evenMask 217) (s17712,get4 s17712 0) p17712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h36 h38 h44 h68 h70 h85 h98 h102 h103 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u116 (R u114 (R u98 Z2570 98) 114) 116)
  have u118 := (R u116 (R u114 (R u98 Z2579 98) 114) 116)
  have u122 := (R u116 (R u114 (R u98 Z2581 98) 114) 116)
  have u82 := (R u116 (R u114 (R u98 Z2583 98) 114) 116)
  have good : Claims4 f s17712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6608 u40 40),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1378 91),Z7681,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2893,(R Z4904 u14 14)⟩,⟨⟨Z406,(R Z7139 u35 35),Z406,Z406⟩,(R u91 Z1592 91),Z3259,(R Z5057 u14 14)⟩,⟨⟨Z726,(R Z7293 u82 82),Z726,Z726⟩,(R u44 Z2230 44),Z3420,Z5414⟩,⟨⟨(R u85 Z1069 85),(R (R Z7453 u35 35) u40 40),(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z2451,Z3814,(R Z6240 u82 82)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z7037,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u27 Z1398 27),Z7721,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 (R u27 Z3003 27) 57),Z4926⟩,⟨⟨(R Z506 u66 66),(R Z7170 u118 118),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1654,Z3277,(R Z5120 u14 14)⟩,⟨⟨Z773,(R Z7340 u118 118),Z773,Z773⟩,(R u101 Z2313 101),Z3493,Z5606⟩,⟨⟨(R u85 (R u70 Z1129 70) 85),(R Z7487 u118 118),(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,(R Z2511 u50 50),Z3874,(R Z6318 u40 40)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7068 u82 82),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1501,(R Z7786 u35 35),Z1501,Z1501⟩,(R u121 Z3142 121),Z4958⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z7207 u40 40) u82 82),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,(R (R u37 Z1888 37) u38 38),Z3301,Z5314⟩,⟨⟨Z815,(R Z7372 u40 40),Z815,Z815⟩,(R u106 Z2368 106),Z3593,Z5848⟩,⟨⟨Z1205,(R (R Z7540 u40 40) u82 82),Z1205,Z1205⟩,(R u37 Z2703 37),Z4715,(R Z6398 u82 82)⟩⟩,⟨⟨⟨Z334,(R Z7093 u82 82),Z334,Z334⟩,⟨Z1540,Z7835,Z1540,Z1540⟩,(R (R Z3205 u118 118) u122 122),Z4999⟩,⟨⟨Z698,Z7246,Z698,Z698⟩,(R u121 Z2102 121),Z3351,Z5356⟩,⟨⟨(R Z905 u50 50),(R Z7409 u82 82),(R Z905 u50 50),(R Z905 u50 50)⟩,Z2424,Z3670,Z6146⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7652 u35 35) u40 40),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2834,(R Z4783 u8 8),(R Z6498 u35 35)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6620 u40 40) u118 118),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1382 91),(R (R Z7697 u35 35) u40 40),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2909 u118 118),(R Z4909 u14 14)⟩,⟨⟨(R u65 Z437 65),(R Z7144 u35 35),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1606,Z3265,(R Z5070 u14 14)⟩,⟨⟨Z739,(R Z7304 u118 118),Z739,Z739⟩,(R u44 (R u36 Z2241 36) 44),Z3446,Z5420⟩,⟨⟨(R u85 Z1077 85),(R Z7459 u35 35),(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2465,Z3823,(R Z6264 u40 40)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7044 u35 35),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z1422 91),Z7726,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 (R u91 Z3038 91) 121),Z4937⟩,⟨⟨(R u91 Z548 91),(R Z7185 u118 118),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u37 (R u1 Z1677 1) 37),Z3281,(R Z5170 u14 14)⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z7345 u40 40),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,(R u101 Z2322 101),Z3545,Z5690⟩,⟨⟨Z1156,(R Z7507 u82 82),Z1156,Z1156⟩,Z2639,Z3882,(R Z6338 u118 118)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R Z7074 u40 40),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102)⟩,⟨Z1507,(R (R Z7794 u35 35) u118 118),Z1507,Z1507⟩,(R u121 Z3150 121),Z4964⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z7213 u82 82),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,(R u37 Z1973 37),Z3307,Z5323⟩,⟨⟨Z820,Z7386,Z820,Z820⟩,Z2387,Z3601,Z5869⟩,⟨⟨Z1219,(R (R Z7545 u40 40) u82 82),Z1219,Z1219⟩,(R u101 (R u85 Z2746 85) 101),(R Z4738 u8 8),(R Z6461 u40 40)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u103 103),Z7112,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,Z1548,(R (R Z3210 u118 118) u122 122),Z5033⟩,⟨⟨(R u70 Z706 70),(R (R Z7262 u35 35) u118 118),(R u70 Z706 70),(R u70 Z706 70)⟩,(R u106 Z2150 106),Z3357,Z5366⟩,⟨⟨(R u27 Z941 27),(R Z7426 u40 40),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2432 u103 103),Z3745,Z6166⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7659 u35 35),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2855 u103 103),(R Z4813 u8 8),(R Z6504 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6666,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z1387 91),(R Z7703 u35 35),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2937 121),(R Z4916 u14 14)⟩,⟨⟨(R Z480 u14 14),(R Z7150 u40 40),(R Z480 u14 14),(R Z480 u14 14)⟩,Z1621,Z3269,(R Z5080 u14 14)⟩,⟨⟨Z755,(R (R Z7312 u40 40) u82 82),Z755,Z755⟩,(R u37 Z2278 37),Z3470,Z5443⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7465 u40 40) u118 118),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2475,Z3841,Z6301⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7053,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1427 91),(R (R Z7770 u35 35) u40 40),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u116 Z3096 116),Z4945⟩,⟨⟨(R u91 Z557 91),Z7190,(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),Z3288,(R Z5190 u14 14)⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z7351,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,(R (R (R Z2351 u14 14) u38 38) u42 42),Z3550,Z5737⟩,⟨⟨(R u85 Z1178 85),(R Z7516 u82 82),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u116 (R u114 Z2677 114) 116),(R Z4007 u8 8),(R Z6354 u82 82)⟩⟩,⟨⟨⟨Z318,Z7080,Z318,Z318⟩,⟨Z1515,(R Z7806 u40 40),Z1515,Z1515⟩,Z3173,Z4977⟩,⟨⟨(R Z642 u14 14),Z7232,(R Z642 u14 14),(R Z642 u14 14)⟩,(R (R (R Z2059 u100 100) u102 102) u103 103),Z3312,Z5329⟩,⟨⟨Z827,Z7397,Z827,Z827⟩,Z2399,Z3613,(R Z6114 u82 82)⟩,⟨⟨(R Z1227 u8 8),(R Z7559 u82 82),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R (R Z2776 u38 38) u50 50),(R Z4747 u8 8),Z6470⟩⟩,⟨⟨⟨(R u70 Z383 70),Z7117,(R u70 Z383 70),(R u70 Z383 70)⟩,(R u27 Z1565 27),Z3234,Z5040⟩,⟨⟨(R u70 Z711 70),(R Z7267 u40 40),(R u70 Z711 70),(R u70 Z711 70)⟩,Z2207,Z3386,Z5371⟩,⟨⟨(R u91 Z970 91),Z7432,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u44 Z2436 44),Z3750,(R Z6202 u40 40)⟩,⟨⟨Z1324,(R Z7665 u40 40),Z1324,Z1324⟩,Z2859,(R Z4826 u8 8),Z6516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z1393 91),(R (R Z7709 u40 40) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z4920 u14 14)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z7162,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,Z1646,Z3273,(R Z5086 u14 14)⟩,⟨⟨Z765,(R Z7334 u35 35),Z765,Z765⟩,(R u101 Z2304 101),Z3475,Z5587⟩,⟨⟨Z1108,Z7477,Z1108,Z1108⟩,(R Z2482 u108 108),Z3860,Z6306⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z7059 u35 35),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1469 u21 21),(R (R Z7775 u35 35) u40 40),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u57 Z3118 57),Z4951⟩,⟨⟨(R u44 Z578 44),Z7200,(R u44 Z578 44),(R u44 Z578 44)⟩,(R u37 Z1880 37),Z3297,Z5218⟩,⟨⟨Z809,(R (R Z7367 u35 35) u118 118),Z809,Z809⟩,(R u106 Z2356 106),Z3572,Z5750⟩,⟨⟨(R u85 Z1190 85),(R (R (R Z7531 u35 35) u40 40) u82 82),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u116 (R u114 Z2686 114) 116),Z4263,(R (R Z6372 u40 40) u82 82)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z7087 u40 40) u82 82),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1526 u14 14),(R Z7811 u40 40),(R Z1526 u14 14),(R Z1526 u14 14)⟩,Z3181,Z4984⟩,⟨⟨(R Z666 u69 69),(R Z7239 u35 35),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z2086 u42 42),Z3319,Z5349⟩,⟨⟨(R u1 Z840 1),(R (R Z7403 u40 40) u82 82),(R u1 Z840 1),(R u1 Z840 1)⟩,Z2409,Z3661,(R Z6134 u35 35)⟩,⟨⟨Z1244,Z7638,Z1244,Z1244⟩,Z2806,(R Z4773 u8 8),Z6486⟩⟩,⟨⟨⟨(R u70 Z394 70),(R Z7125 u118 118),(R u70 Z394 70),(R u70 Z394 70)⟩,(R u91 Z1584 91),Z3246,Z5053⟩,⟨⟨(R u70 Z715 70),Z7281,(R u70 Z715 70),(R u70 Z715 70)⟩,(R Z2221 u108 108),Z3413,Z5401⟩,⟨⟨(R Z1011 u52 52),Z7439,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u44 Z2442 44),Z3792,Z6228⟩,⟨⟨(R Z1354 u82 82),Z7676,(R Z1354 u82 82),(R Z1354 u82 82)⟩,Z2874,(R Z4847 u8 8),(R (R Z6570 u35 35) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6610 u40 40),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1379 91),(R Z7685 u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u116 Z2902 116),(R Z4905 u14 14)⟩,⟨⟨(R u1 Z408 1),(R Z7140 u35 35),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1596 91),Z3260,(R Z5062 u14 14)⟩,⟨⟨Z728,Z7295,Z728,Z728⟩,(R u44 (R u36 Z2231 36) 44),Z3441,Z5415⟩,⟨⟨(R u85 Z1070 85),(R Z7455 u35 35),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u44 Z2454 44),Z3816,Z6246⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7038,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z1400 27),Z7722,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u57 (R u27 Z3012 27) 57),Z4930⟩,⟨⟨(R u27 Z518 27),(R Z7171 u118 118),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1656,Z3278,(R Z5141 u14 14)⟩,⟨⟨Z774,Z7341,Z774,Z774⟩,(R u101 Z2316 101),Z3495,Z5648⟩,⟨⟨(R u70 Z1135 70),(R (R Z7503 u35 35) u82 82),(R u70 Z1135 70),(R u70 Z1135 70)⟩,Z2594,Z3875,(R Z6319 u40 40)⟩⟩,⟨⟨⟨(R u70 Z287 70),Z7070,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1502,(R (R Z7788 u35 35) u118 118),Z1502,Z1502⟩,(R u121 Z3143 121),Z4959⟩,⟨⟨(R Z614 u108 108),(R Z7209 u82 82),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u101 Z1901 101),Z3303,Z5315⟩,⟨⟨Z816,(R (R Z7374 u40 40) u118 118),Z816,Z816⟩,(R u106 Z2374 106),Z3596,Z5849⟩,⟨⟨Z1206,(R (R Z7541 u40 40) u82 82),Z1206,Z1206⟩,(R u37 Z2708 37),(R (R Z4733 u8 8) u14 14),Z6450⟩⟩,⟨⟨⟨Z343,Z7107,Z343,Z343⟩,⟨Z1541,(R Z7840 u118 118),Z1541,Z1541⟩,(R (R Z3206 u118 118) u122 122),Z5005⟩,⟨⟨(R u70 Z699 70),Z7247,(R u70 Z699 70),(R u70 Z699 70)⟩,(R u121 Z2106 121),Z3352,Z5360⟩,⟨⟨(R Z906 u50 50),(R Z7410 u82 82),(R Z906 u50 50),(R Z906 u50 50)⟩,Z2427,Z3699,Z6148⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7654 u35 35),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2836,(R Z4788 u8 8),(R Z6501 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6622 u40 40),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1383 91),(R Z7699 u35 35),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u57 Z2923 57),(R Z4910 u14 14)⟩,⟨⟨(R u65 Z443 65),(R Z7146 u40 40),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1614,Z3266,(R Z5075 u14 14)⟩,⟨⟨Z742,Z7305,Z742,Z742⟩,(R u44 Z2242 44),Z3447,Z5431⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7460 u35 35),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2469,Z3824,Z6286⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7045 u40 40),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1424 91),(R Z7730 u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 (R u91 Z3040 91) 121),Z4939⟩,⟨⟨(R u91 Z550 91),Z7186,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u37 (R u1 Z1678 1) 37),Z3282,(R Z5173 u14 14)⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z7347,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,Z2325,Z3546,Z5734⟩,⟨⟨Z1158,(R (R Z7509 u82 82) u118 118),Z1158,Z1158⟩,(R Z2646 u113 113),Z3883,(R Z6340 u118 118)⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z7076,(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨Z1509,(R (R Z7795 u35 35) u118 118),Z1509,Z1509⟩,Z3158,Z4965⟩,⟨⟨Z618,Z7227,Z618,Z618⟩,(R u37 Z1974 37),Z3308,Z5324⟩,⟨⟨Z821,Z7390,Z821,Z821⟩,Z2389,Z3602,Z5870⟩,⟨⟨(R Z1222 u8 8),(R Z7552 u82 82),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2755,(R Z4740 u8 8),(R Z6462 u40 40)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z7113,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1549,Z3211,Z5034⟩,⟨⟨Z707,(R Z7263 u35 35),Z707,Z707⟩,(R u106 (R u98 Z2152 98) 106),Z3382,Z5368⟩,⟨⟨(R u27 Z945 27),Z7428,(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2433 u103 103),Z3746,Z6168⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7661 u40 40),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2856 u103 103),(R Z4814 u8 8),Z6510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6668,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1388 91),(R Z7704 u35 35),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2940 121),(R Z4917 u14 14)⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z7151 u40 40),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,Z1622,Z3270,(R Z5081 u14 14)⟩,⟨⟨Z759,(R Z7314 u82 82),Z759,Z759⟩,(R u37 Z2284 37),Z3471,Z5452⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z7466 u40 40),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2476,Z3854,Z6302⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7054 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1428 91),(R (R Z7771 u35 35) u40 40),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z3101 u108 108) u122 122),Z4948⟩,⟨⟨Z565,(R Z7193 u35 35),Z565,Z565⟩,(R (R Z1817 u97 97) u103 103),Z3292,Z5206⟩,⟨⟨Z805,Z7352,Z805,Z805⟩,(R (R Z2353 u14 14) u38 38),Z3551,Z5747⟩,⟨⟨Z1183,(R Z7517 u82 82),Z1183,Z1183⟩,(R u116 Z2678 116),Z4063,(R Z6358 u82 82)⟩⟩,⟨⟨⟨Z319,(R Z7083 u82 82),Z319,Z319⟩,⟨Z1518,(R Z7807 u40 40),Z1518,Z1518⟩,Z3174,Z4978⟩,⟨⟨(R Z643 u14 14),Z7233,(R Z643 u14 14),(R Z643 u14 14)⟩,(R (R (R Z2060 u100 100) u102 102) u103 103),Z3314,Z5340⟩,⟨⟨Z828,(R Z7399 u82 82),Z828,Z828⟩,Z2402,Z3614,Z6122⟩,⟨⟨Z1235,(R Z7634 u35 35),Z1235,Z1235⟩,(R Z2777 u38 38),(R Z4748 u8 8),Z6472⟩⟩,⟨⟨⟨Z387,(R Z7119 u35 35),Z387,Z387⟩,(R u27 Z1566 27),Z3239,Z5041⟩,⟨⟨(R u70 Z712 70),(R (R Z7269 u40 40) u118 118),(R u70 Z712 70),(R u70 Z712 70)⟩,(R Z2217 u108 108),Z3388,Z5372⟩,⟨⟨Z989,Z7433,Z989,Z989⟩,Z2438,Z3754,(R Z6204 u40 40)⟩,⟨⟨Z1327,(R Z7666 u40 40),Z1327,Z1327⟩,Z2861,(R Z4827 u8 8),Z6526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6702 u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1394,(R Z7710 u40 40),Z1394,Z1394⟩,(R u57 Z2947 57),Z4922⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R Z7164 u118 118),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,Z1647,Z3274,(R Z5087 u14 14)⟩,⟨⟨Z770,(R Z7335 u40 40),Z770,Z770⟩,(R u101 Z2307 101),Z3488,Z5591⟩,⟨⟨Z1110,(R Z7480 u118 118),Z1110,Z1110⟩,(R Z2483 u108 108),Z3861,Z6308⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),(R Z7060 u40 40),(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨(R u85 Z1493 85),(R Z7782 u35 35),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u121 Z3132 121),Z4953⟩,⟨⟨(R u44 (R u4 Z580 4) 44),(R Z7203 u82 82),(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,(R u37 Z1881 37),Z3298,Z5221⟩,⟨⟨Z811,(R Z7368 u35 35),Z811,Z811⟩,(R u106 Z2362 106),Z3574,Z5751⟩,⟨⟨Z1199,(R (R Z7533 u35 35) u82 82),Z1199,Z1199⟩,(R u116 (R u114 Z2688 114) 116),Z4301,(R Z6378 u82 82)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z7089 u82 82),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1528,(R (R Z7815 u40 40) u118 118),Z1528,Z1528⟩,Z3187,Z4987⟩,⟨⟨(R Z668 u69 69),(R Z7240 u40 40),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u121 (R u106 Z2093 106) 121),Z3321,Z5350⟩,⟨⟨Z885,(R Z7405 u82 82),Z885,Z885⟩,Z2414,Z3663,(R Z6136 u35 35)⟩,⟨⟨Z1245,(R Z7640 u118 118),Z1245,Z1245⟩,Z2824,(R Z4777 u8 8),Z6488⟩⟩,⟨⟨⟨(R u70 Z395 70),Z7126,(R u70 Z395 70),(R u70 Z395 70)⟩,(R u91 Z1585 91),Z3247,Z5054⟩,⟨⟨(R u70 Z717 70),Z7285,(R u70 Z717 70),(R u70 Z717 70)⟩,Z2222,Z3415,Z5402⟩,⟨⟨(R u116 Z1022 116),(R Z7441 u118 118),(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2445,Z3810,Z6234⟩,⟨⟨(R (R Z1355 u82 82) u122 122),Z7677,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,(R u116 Z2890 116),(R Z4852 u8 8),(R (R Z6572 u35 35) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6612 u40 40),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1380 91),(R Z7686 u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u116 Z2903 116),(R Z4907 u14 14)⟩,⟨⟨(R u1 Z411 1),(R (R Z7142 u35 35) u118 118),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1597 91),Z3262,(R Z5065 u14 14)⟩,⟨⟨Z729,(R Z7298 u35 35),Z729,Z729⟩,(R u44 (R u36 Z2232 36) 44),Z3443,Z5416⟩,⟨⟨(R u85 Z1072 85),(R Z7456 u35 35),(R u85 Z1072 85),(R u85 Z1072 85)⟩,Z2463,Z3817,Z6248⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7039 u82 82),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u27 Z1401 27),(R Z7724 u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 (R u27 Z3014 27) 57),Z4933⟩,⟨⟨(R u27 Z531 27),Z7176,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1657,Z3279,(R Z5144 u14 14)⟩,⟨⟨Z775,Z7342,Z775,Z775⟩,(R u101 Z2317 101),Z3496,Z5656⟩,⟨⟨Z1148,(R (R Z7504 u40 40) u82 82),Z1148,Z1148⟩,(R Z2616 u52 52),Z3880,(R Z6320 u40 40)⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z7071,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨Z1504,(R Z7789 u35 35),Z1504,Z1504⟩,(R u121 Z3144 121),Z4962⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z7210 u82 82),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z3304,Z5316⟩,⟨⟨Z817,(R Z7375 u40 40),Z817,Z817⟩,(R Z2379 u102 102),Z3598,Z5850⟩,⟨⟨Z1208,(R (R (R Z7543 u40 40) u82 82) u118 118),Z1208,Z1208⟩,(R u101 Z2740 101),(R Z4734 u8 8),Z6452⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u103 103),(R Z7109 u35 35),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1546,(R Z7846 u118 118),Z1546,Z1546⟩,(R Z3207 u122 122),Z5008⟩,⟨⟨(R u70 Z702 70),(R (R Z7257 u35 35) u40 40),(R u70 Z702 70),(R u70 Z702 70)⟩,(R u121 Z2109 121),Z3353,Z5361⟩,⟨⟨(R Z908 u50 50),Z7423,(R Z908 u50 50),(R Z908 u50 50)⟩,(R Z2429 u103 103),Z3742,(R Z6158 u118 118)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7655 u35 35),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2837,(R Z4792 u8 8),(R Z6502 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6624 u40 40),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1384 91),(R Z7700 u35 35),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2929 57),(R Z4913 u14 14)⟩,⟨⟨Z455,(R Z7147 u40 40),Z455,Z455⟩,Z1618,Z3267,(R Z5076 u14 14)⟩,⟨⟨Z752,(R Z7308 u82 82),Z752,Z752⟩,(R u44 (R u36 Z2243 36) 44),Z3449,Z5432⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z7462 u40 40),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2470,Z3830,(R Z6294 u82 82)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7050 u118 118),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1425 91),(R Z7731 u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 (R u91 Z3041 91) 121),Z4940⟩,⟨⟨(R u91 Z554 91),Z7187,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3283,(R Z5176 u14 14)⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z7348,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,Z2329,Z3547,Z5735⟩,⟨⟨Z1167,(R (R Z7513 u35 35) u82 82),Z1167,Z1167⟩,(R u116 (R u114 Z2674 114) 116),Z3888,Z6342⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),Z7077,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102)⟩,⟨Z1511,(R Z7803 u40 40),Z1511,Z1511⟩,Z3166,Z4972⟩,⟨⟨Z630,(R Z7229 u35 35),Z630,Z630⟩,Z2057,Z3310,Z5325⟩,⟨⟨Z823,Z7391,Z823,Z823⟩,Z2390,Z3603,Z6110⟩,⟨⟨(R Z1224 u8 8),(R (R Z7554 u82 82) u118 118),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2768,(R Z4743 u8 8),(R Z6463 u40 40)⟩⟩,⟨⟨⟨(R u70 Z381 70),(R Z7115 u118 118),(R u70 Z381 70),(R u70 Z381 70)⟩,(R u27 Z1554 27),Z3219,Z5038⟩,⟨⟨(R u70 Z708 70),(R Z7264 u35 35),(R u70 Z708 70),(R u70 Z708 70)⟩,(R u106 (R u98 Z2161 98) 106),Z3384,Z5369⟩,⟨⟨(R u91 Z964 91),Z7429,(R u91 Z964 91),(R u91 Z964 91)⟩,(R Z2434 u103 103),Z3747,Z6188⟩,⟨⟨Z1307,(R Z7662 u40 40),Z1307,Z1307⟩,(R Z2857 u103 103),(R Z4815 u8 8),Z6512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1390 91),(R Z7706 u40 40),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2941 121),(R Z4918 u14 14)⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R Z7160 u118 118),(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,Z1626,Z3271,(R Z5084 u14 14)⟩,⟨⟨Z760,(R (R Z7317 u82 82) u118 118),Z760,Z760⟩,(R u37 Z2285 37),Z3472,Z5460⟩,⟨⟨Z1095,(R Z7467 u40 40),Z1095,Z1095⟩,Z2477,Z3858,Z6303⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7056,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1446,(R (R (R Z7773 u35 35) u40 40) u118 118),Z1446,Z1446⟩,(R u57 Z3106 57),Z4949⟩,⟨⟨(R u4 Z567 4),(R Z7194 u40 40),(R u4 Z567 4),(R u4 Z567 4)⟩,(R u37 Z1878 37),Z3294,Z5211⟩,⟨⟨Z806,(R (R Z7362 u35 35) u40 40),Z806,Z806⟩,(R (R (R Z2354 u14 14) u38 38) u42 42),Z3564,Z5748⟩,⟨⟨(R u85 Z1187 85),(R (R Z7519 u82 82) u118 118),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u116 Z2680 116),(R Z4127 u14 14),(R Z6360 u82 82)⟩⟩,⟨⟨⟨Z320,(R Z7084 u82 82),Z320,Z320⟩,⟨(R Z1524 u14 14),(R (R Z7809 u40 40) u118 118),(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z3175,Z4980⟩,⟨⟨Z660,Z7236,Z660,Z660⟩,(R (R Z2061 u102 102) u103 103),Z3316,Z5341⟩,⟨⟨Z830,(R Z7400 u82 82),Z830,Z830⟩,Z2404,Z3616,Z6124⟩,⟨⟨Z1237,(R Z7635 u40 40),Z1237,Z1237⟩,(R (R Z2778 u38 38) u50 50),(R Z4749 u8 8),Z6474⟩⟩,⟨⟨⟨Z388,(R Z7120 u40 40),Z388,Z388⟩,(R u27 Z1571 27),Z3240,Z5051⟩,⟨⟨Z713,(R Z7270 u40 40),Z713,Z713⟩,(R Z2219 u108 108),Z3390,Z5393⟩,⟨⟨Z1000,(R Z7435 u35 35),Z1000,Z1000⟩,Z2439,Z3756,(R Z6224 u118 118)⟩,⟨⟨Z1329,Z7673,Z1329,Z1329⟩,Z2863,(R Z4836 u8 8),Z6530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6704 u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1395 27),(R Z7711 u40 40),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u57 Z2950 57),Z4924⟩,⟨⟨Z497,Z7165,Z497,Z497⟩,Z1648,Z3275,(R Z5104 u14 14)⟩,⟨⟨Z771,Z7337,Z771,Z771⟩,(R u101 Z2310 101),Z3489,Z5596⟩,⟨⟨Z1113,Z7481,Z1113,Z1113⟩,(R Z2484 u108 108),Z3866,(R Z6316 u35 35)⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),(R Z7065 u118 118),(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1496,(R (R Z7784 u35 35) u118 118),Z1496,Z1496⟩,(R u121 Z3136 121),Z4954⟩,⟨⟨(R u44 (R u4 Z583 4) 44),(R Z7204 u82 82),(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,(R u37 Z1883 37),Z3299,Z5261⟩,⟨⟨Z812,(R Z7369 u35 35),Z812,Z812⟩,Z2365,Z3575,Z5820⟩,⟨⟨Z1201,(R (R (R Z7536 u35 35) u82 82) u118 118),Z1201,Z1201⟩,(R u116 (R Z2698 u100 100) 116),Z4303,(R (R Z6390 u82 82) u118 118)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z7090 u82 82),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1529,(R (R Z7816 u40 40) u118 118),Z1529,Z1529⟩,Z3194,Z4988⟩,⟨⟨(R Z669 u69 69),Z7243,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u121 (R u106 Z2096 106) 121),Z3323,Z5351⟩,⟨⟨Z894,(R Z7406 u82 82),Z894,Z894⟩,Z2418,Z3666,(R Z6138 u40 40)⟩,⟨⟨Z1247,Z7641,Z1247,Z1247⟩,Z2829,(R Z4781 u8 8),Z6490⟩⟩,⟨⟨⟨Z399,Z7127,Z399,Z399⟩,(R u91 Z1586 91),Z3251,Z5055⟩,⟨⟨Z720,(R Z7290 u118 118),Z720,Z720⟩,(R u44 (R u36 Z2228 36) 44),Z3417,Z5412⟩,⟨⟨(R u116 Z1033 116),Z7442,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u44 Z2447 44),Z3811,Z6236⟩,⟨⟨(R (R Z1358 u82 82) u122 122),(R Z7679 u118 118),(R (R Z1358 u82 82) u122 122),(R (R Z1358 u82 82) u122 122)⟩,(R u116 Z2891 116),(R Z4855 u8 8),(R Z6584 u35 35)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6618 u40 40) u118 118),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1381 91),Z7687,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u116 Z2904 116),(R Z4908 u14 14)⟩,⟨⟨(R u1 Z415 1),(R Z7143 u35 35),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u91 Z1598 91),Z3264,(R Z5066 u14 14)⟩,⟨⟨Z733,(R Z7299 u40 40),Z733,Z733⟩,(R u44 (R u36 Z2240 36) 44),Z3445,Z5417⟩,⟨⟨(R u85 Z1073 85),(R (R Z7458 u35 35) u118 118),(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2464,Z3818,(R Z6262 u40 40)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7041,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1421 91),Z7725,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 (R u91 Z3029 91) 121),Z4935⟩,⟨⟨(R u91 Z544 91),(R Z7180 u40 40),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1658,Z3280,(R Z5146 u14 14)⟩,⟨⟨Z777,(R Z7344 u35 35),Z777,Z777⟩,(R u101 Z2320 101),Z3512,Z5661⟩,⟨⟨Z1154,(R Z7506 u82 82),Z1154,Z1154⟩,(R u116 Z2626 116),Z3881,Z6328⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),(R Z7073 u35 35),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102)⟩,⟨Z1505,(R Z7790 u35 35),Z1505,Z1505⟩,(R u121 Z3149 121),Z4963⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z7212 u82 82) u118 118),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,(R u37 Z1972 37),Z3305,Z5320⟩,⟨⟨Z819,(R Z7376 u40 40),Z819,Z819⟩,Z2382,Z3599,Z5851⟩,⟨⟨Z1212,(R (R Z7544 u40 40) u82 82),Z1212,Z1212⟩,(R u101 (R u85 Z2742 85) 101),(R Z4735 u8 8),(R Z6458 u35 35)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u103 103),(R Z7110 u40 40),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1547,(R Z7852 u118 118),Z1547,Z1547⟩,(R (R Z3209 u118 118) u122 122),Z5029⟩,⟨⟨(R u70 Z705 70),(R Z7260 u35 35),(R u70 Z705 70),(R u70 Z705 70)⟩,(R u106 (R u98 Z2148 98) 106),Z3355,Z5362⟩,⟨⟨(R Z909 u50 50),(R Z7425 u35 35),(R Z909 u50 50),(R Z909 u50 50)⟩,(R Z2430 u103 103),Z3743,(R Z6160 u118 118)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7657 u35 35) u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2853 u103 103),(R Z4797 u8 8),(R Z6503 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6626 u40 40),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z1385 91),(R (R Z7702 u35 35) u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2935 121),(R Z4914 u14 14)⟩,⟨⟨Z459,(R (R Z7149 u40 40) u118 118),Z459,Z459⟩,Z1620,Z3268,(R Z5077 u14 14)⟩,⟨⟨Z754,(R Z7309 u82 82),Z754,Z754⟩,Z2276,Z3469,Z5441⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z7463 u40 40),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2471,Z3835,(R Z6296 u82 82)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7051,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1426 91),Z7732,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z3074 u52 52),Z4941⟩,⟨⟨(R u91 Z555 91),(R Z7188 u82 82),(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),Z3284,(R Z5184 u14 14)⟩,⟨⟨(R Z802 u8 8),(R Z7350 u118 118),(R Z802 u8 8),(R Z802 u8 8)⟩,(R (R Z2350 u38 38) u42 42),Z3548,Z5736⟩,⟨⟨Z1168,(R (R Z7514 u40 40) u82 82),Z1168,Z1168⟩,(R u116 (R u114 Z2675 114) 116),(R Z3987 u8 8),Z6344⟩⟩,⟨⟨⟨Z300,(R Z7079 u118 118),Z300,Z300⟩,⟨Z1513,(R (R Z7805 u40 40) u118 118),Z1513,Z1513⟩,Z3172,Z4976⟩,⟨⟨(R Z640 u14 14),(R Z7230 u40 40),(R Z640 u14 14),(R Z640 u14 14)⟩,(R (R (R Z2058 u100 100) u102 102) u103 103),Z3311,Z5326⟩,⟨⟨Z826,(R Z7395 u118 118),Z826,Z826⟩,Z2392,Z3604,Z6112⟩,⟨⟨(R Z1225 u8 8),(R Z7555 u82 82),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R (R Z2774 u38 38) u50 50),(R Z4744 u8 8),(R Z6464 u40 40)⟩⟩,⟨⟨⟨(R u70 Z382 70),Z7116,(R u70 Z382 70),(R u70 Z382 70)⟩,(R u27 Z1560 27),Z3233,Z5039⟩,⟨⟨Z709,(R Z7266 u40 40),Z709,Z709⟩,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3385,Z5370⟩,⟨⟨(R u91 Z967 91),(R Z7431 u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2435,Z3749,(R Z6200 u35 35)⟩,⟨⟨Z1321,(R (R Z7664 u40 40) u118 118),Z1321,Z1321⟩,(R Z2858 u103 103),(R Z4819 u8 8),Z6514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6672,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1391 91),(R Z7707 u40 40),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2944 121),(R Z4919 u14 14)⟩,⟨⟨(R Z483 u42 42),Z7161,(R Z483 u42 42),(R Z483 u42 42)⟩,Z1629,Z3272,(R Z5085 u14 14)⟩,⟨⟨Z761,Z7332,Z761,Z761⟩,(R u37 Z2291 37),Z3473,Z5462⟩,⟨⟨Z1106,(R Z7476 u118 118),Z1106,Z1106⟩,Z2481,Z3859,Z6304⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7057,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1447,(R (R Z7774 u35 35) u40 40),Z1447,Z1447⟩,(R u57 Z3112 57),Z4950⟩,⟨⟨(R u4 Z576 4),(R Z7199 u118 118),(R u4 Z576 4),(R u4 Z576 4)⟩,(R u37 Z1879 37),Z3296,Z5215⟩,⟨⟨Z807,(R Z7365 u35 35),Z807,Z807⟩,(R (R (R Z2355 u14 14) u38 38) u42 42),Z3568,Z5749⟩,⟨⟨(R u85 Z1189 85),(R Z7521 u82 82),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u116 (R u114 Z2684 114) 116),Z4261,(R (R Z6370 u40 40) u82 82)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z7086 u35 35) u82 82),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1525 u14 14),(R Z7810 u40 40),(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z3178,Z4983⟩,⟨⟨(R Z665 u69 69),Z7237,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z2063 u100 100) u102 102),Z3317,Z5345⟩,⟨⟨(R u1 Z833 1),(R (R Z7402 u35 35) u82 82),(R u1 Z833 1),(R u1 Z833 1)⟩,Z2406,Z3620,Z6126⟩,⟨⟨Z1241,Z7637,Z1241,Z1241⟩,(R (R Z2779 u38 38) u50 50),(R (R Z4757 u8 8) u14 14),(R Z6482 u118 118)⟩⟩,⟨⟨⟨(R u70 Z393 70),Z7123,(R u70 Z393 70),(R u70 Z393 70)⟩,(R u91 Z1580 91),Z3245,Z5052⟩,⟨⟨(R u70 Z714 70),(R Z7271 u40 40),(R u70 Z714 70),(R u70 Z714 70)⟩,(R Z2220 u108 108),Z3412,Z5400⟩,⟨⟨(R u4 Z1001 4),(R Z7436 u40 40),(R u4 Z1001 4),(R u4 Z1001 4)⟩,(R u44 Z2441 44),Z3773,Z6226⟩,⟨⟨Z1330,(R Z7675 u118 118),Z1330,Z1330⟩,Z2868,(R Z4838 u8 8),Z6532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1396 27),Z7718,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u57 Z2953 57),Z4925⟩,⟨⟨(R u106 Z498 106),Z7166,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1653,Z3276,(R Z5119 u14 14)⟩,⟨⟨Z772,Z7338,Z772,Z772⟩,(R u101 Z2311 101),Z3491,Z5601⟩,⟨⟨(R u85 (R u70 Z1124 70) 85),(R Z7486 u118 118),(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,(R Z2487 u108 108),Z3868,(R Z6317 u40 40)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7066,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1500,(R Z7785 u35 35),Z1500,Z1500⟩,(R u121 Z3137 121),Z4955⟩,⟨⟨(R Z612 u68 68),(R (R Z7206 u35 35) u82 82),(R Z612 u68 68),(R Z612 u68 68)⟩,(R u37 Z1885 37),Z3300,Z5294⟩,⟨⟨Z814,(R Z7371 u40 40),Z814,Z814⟩,(R u106 Z2367 106),Z3579,Z5847⟩,⟨⟨Z1202,(R (R Z7537 u35 35) u82 82),Z1202,Z1202⟩,Z2700,Z4713,(R Z6394 u82 82)⟩⟩,⟨⟨⟨Z331,(R (R Z7092 u82 82) u118 118),Z331,Z331⟩,⟨Z1537,(R Z7817 u40 40),Z1537,Z1537⟩,Z3200,Z4989⟩,⟨⟨(R Z670 u69 69),(R Z7245 u118 118),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u121 (R u106 Z2100 106) 121),Z3327,Z5352⟩,⟨⟨Z904,(R (R Z7408 u82 82) u118 118),Z904,Z904⟩,Z2420,Z3668,(R Z6140 u40 40)⟩,⟨⟨Z1249,Z7642,Z1249,Z1249⟩,Z2830,(R Z4782 u8 8),Z6492⟩⟩,⟨⟨⟨(R Z404 u68 68),(R (R Z7137 u35 35) u40 40),(R Z404 u68 68),(R Z404 u68 68)⟩,(R u91 Z1591 91),Z3258,Z5056⟩,⟨⟨Z724,Z7292,Z724,Z724⟩,(R u44 Z2229 44),Z3418,Z5413⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z7443,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,(R u44 Z2448 44),Z3813,(R Z6238 u82 82)⟩,⟨⟨(R u27 Z1377 27),Z7680,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u116 Z2892 116),(R Z4857 u8 8),(R Z6606 u40 40)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17712 ok17712)
