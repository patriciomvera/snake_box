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
private def s28991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999920173121560) (lf 57349) (lf 57349)) (node (lf 11342766245) (lf 7379508371979579588652) (lf 11342766245) (lf 11342766245)) (node (lf 6510223433) (lf 9445471634152094990350) (lf 6510223433) (lf 6510223433)) (lf 16980549845)) (node (node (lf 1812111379) (lf 878307492130979886) (lf 1812111379) (lf 1812111379)) (node (lf 434227) (lf 9298194951023394340936) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 999880487445594132) (lf 6376087579) (lf 6376087579)) (lf 2105473)) (node (node (lf 10404369013426366930962) (lf 131955758227542) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362559533) (lf 135800021352474) (lf 4362559533) (lf 4362559533)) (node (lf 15101321377) (lf 999887084515360800) (lf 15101321377) (lf 15101321377)) (lf 3162395)) (node (node (lf 4362346525) (lf 9150368772665060474908) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 12013387844) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590604) (lf 129749620490308) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178845))) (node (node (node (lf 2483200005) (lf 131954482839580) (lf 2483200005) (lf 2483200005)) (node (lf 7315267629) (lf 9298167914032467279916) (lf 7315267629) (lf 7315267629)) (node (lf 12544308438262509879316) (lf 891790796914212878) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17249018101)) (node (node (lf 83418980840616371454885892) (lf 1008913530995081268) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 828761849185206420) (lf 1117024664285020260) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139103322218709) (lf 6493992588950267789338) (lf 139103322218709) (lf 139103322218709)) (lf 141304359002337)) (node (node (lf 6241361947) (lf 1117019164512288870) (lf 6241361947) (lf 6241361947)) (node (lf 8389042221) (lf 999887084515123232) (lf 8389042221) (lf 8389042221)) (node (lf 7315693605) (lf 8707655926492527198244) (lf 7315693605) (lf 7315693605)) (lf 3522869)) (node (node (lf 864779649745649816) (lf 9371846795140289593372) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8486466154191170060422) (lf 16576790608) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368015970476) (lf 1062970465587003472) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3211625))) (node (node (node (lf 11342651527) (lf 1135014319085289502) (lf 11342651527) (lf 11342651527)) (node (lf 12819243183) (lf 9371810779537410097204) (lf 12819243183) (lf 12819243183)) (node (lf 14967038151) (lf 1062927584767868942) (lf 14967038151) (lf 14967038151)) (lf 2072701)) (node (node (lf 5838659591) (lf 1135014320964337722) (lf 5838659591) (lf 5838659591)) (node (lf 1564823) (lf 738668412200583182) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 84669777969178) (lf 69825364418591) (lf 69825364418591)) (lf 9482770506747171700960)) (node (node (lf 120957017759892) (lf 9371846792941266337816) (lf 120957017759892) (lf 120957017759892)) (node (lf 8523341855) (lf 135800692785188) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 9445795905419894161444) (lf 7449927751) (lf 7449927751)) (lf 3522881)) (node (node (lf 55528894341157) (lf 1135039057962696732) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695939) (lf 666610815545278478) (lf 1695939) (lf 1695939)) (lf 1007699) (lf 3375481))) (node (node (node (lf 113811198828687) (lf 1144021519011135528) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524526761) (lf 9371846814931498893376) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711852233) (lf 738671707312914452) (lf 16711852233) (lf 16711852233)) (lf 1153060609606910172)) (node (node (lf 10268893333) (lf 1035937878545055816) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 98415821045774) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 8191147090228696973344) (lf 70925010329693) (lf 70925010329693)) (lf 3195149)) (node (node (lf 122608365609119) (lf 8264898035527627112476) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268019740704) (lf 999897535378866224) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8120770601) (lf 1062946276331094064) (lf 8120770601) (lf 8120770601)) (lf 3293515)) (node (node (lf 1026919682362613922) (lf 7084387486198430908456) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 893005) (lf 720654010268516366) (lf 893005) (lf 893005)) (lf 2007157) (lf 3211649)))) (node (node (node (node (lf 286739) (lf 878294296783290396) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 7084387488397454164012) (lf 12416589993) (lf 12416589993)) (node (lf 14295916691) (lf 8117360104038119899150) (lf 14295916691) (lf 14295916691)) (lf 16443416757)) (node (node (lf 10403094675) (lf 1008913530592428078) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 9372081006510169096264) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 8191345242015231868948) (lf 14832853147) (lf 14832853147)) (lf 70927023808609)) (node (node (lf 981871590655615122) (lf 1026943873429831776) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959857181) (lf 1112479278651703328) (lf 3959857181) (lf 3959857181)) (node (lf 141302345474209) (lf 8191345248612301635616) (lf 141302345474209) (lf 141302345474209)) (lf 3293467)) (node (node (lf 53330676293657) (lf 8486313007608072929308) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115943860034904130) (lf 135802974240838) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 110016824868412175078228012) (lf 1062971565098647620) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293533))) (node (node (node (lf 4764852231) (lf 878294296917508126) (lf 4764852231) (lf 4764852231)) (node (lf 7315234853) (lf 1080990365949673516) (lf 7315234853) (lf 7315234853)) (node (lf 16443482325) (lf 9445624756539425865742) (lf 16443482325) (lf 16443482325)) (lf 2056315)) (node (node (lf 117108525703317) (lf 1116999922052169780) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098977826827436180) (lf 1135039062928752742) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9298167940976811344076) (lf 7305703371390492999706) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358904033)) (node (node (lf 6241394717) (lf 138554572824700) (lf 6241394717) (lf 6241394717)) (node (lf 11658900736126495391772) (lf 1153009474127421472) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 59930162274341) (lf 990882084149559332) (lf 59930162274341) (lf 59930162274341)) (lf 3506487)) (node (node (lf 1008911880453079192) (lf 9150539909450900865052) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4899528773) (lf 1112518865097424988) (lf 4899528773) (lf 4899528773)) (node (lf 13503584176538450182222) (lf 122053173428304) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3244397))) (node (node (node (lf 11275534470) (lf 878300894658461736) (lf 11275534470) (lf 11275534470)) (node (lf 11745419407) (lf 9298167918430513791028) (lf 11745419407) (lf 11745419407)) (node (lf 14430150857) (lf 693635711039127572) (lf 14430150857) (lf 14430150857)) (lf 8389501021)) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 1112485874513608718) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424395685918) (lf 6493992592248802672672) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9482770504547611443392)) (node (node (lf 52228882915351) (lf 9298194924635115274264) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114341567) (lf 96765009756208) (lf 17114341567) (lf 17114341567)) (node (lf 1108012517094375590) (lf 999895880608284720) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3227973)) (node (node (lf 88255274414891845003001860) (lf 9372080982320913285148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1925315) (lf 666610817558544398) (lf 1925315) (lf 1925315)) (lf 2007267) (lf 3506553))) (node (node (node (lf 927837191354310790) (lf 878307491996762156) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030849705) (lf 9371954901322555981888) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101141145) (lf 7305703368091958116372) (lf 15101141145) (lf 15101141145)) (lf 70927023726687)) (node (node (lf 10805780629) (lf 1144024269602144328) (lf 10805780629) (lf 10805780629)) (node (lf 12953526441) (lf 792714901700608020) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 891800691847757856) (lf 70925010329633) (lf 70925010329633)) (lf 3326221)) (node (node (lf 122606218043535) (lf 9150341751067296202780) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288670369) (lf 98418102747184) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843262521384) (lf 8707854091473201627184) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3244369)) (node (node (lf 3154452519) (lf 1080973873006575656) (lf 3154452519) (lf 3154452519)) (node (lf 6376005711) (lf 8191075022739054264334) (lf 6376005711) (lf 6376005711)) (lf 8121131061) (lf 878296495538143256)))) (node (node (node (node (lf 1597575) (lf 878304192388087836) (lf 1597575) (lf 1597575)) (node (lf 128654538801314) (lf 8412616112101741101100) (lf 128654538801314) (lf 128654538801314)) (node (lf 51132995625029) (lf 9445525677347623534606) (lf 51132995625029) (lf 51132995625029)) (lf 974951)) (node (node (lf 7748434236364146507923) (lf 1116999921649516590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9150621006130030886998) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 1153002877058138132) (lf 1810525) (lf 1810525)) (lf 70926889590849)) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 8389091357) (lf 135800424005664) (lf 8389091357) (lf 8389091357)) (node (lf 15504023779) (lf 9445732852826087604256) (lf 15504023779) (lf 15504023779)) (lf 3309861)) (node (node (lf 123705863954589) (lf 7379562406379015110684) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681115943859833552900) (lf 120958292295760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104396091621) (lf 999907975236288582) (lf 139104396091621) (lf 139104396091621)) (lf 3318163))) (node (node (node (lf 1237127) (lf 878307491057238046) (lf 1237127) (lf 1237127)) (node (lf 15906218149) (lf 1144046258291195948) (lf 15906218149) (lf 15906218149)) (node (lf 1761367) (lf 78072708202510) (lf 1761367) (lf 1761367)) (lf 17114833147)) (node (node (lf 954848893111279762) (lf 900827140340645946) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1515699) (lf 1144052859924365436) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 8707655920994969059354) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224751809)) (node (node (lf 761885) (lf 1144052856904466556) (lf 761885) (lf 761885)) (node (lf 4362592315) (lf 1112485875990003748) (lf 4362592315) (lf 4362592315)) (node (lf 134156258156770) (lf 8707755005684329529380) (lf 134156258156770) (lf 134156258156770)) (lf 3195197)) (node (node (lf 1351843) (lf 9150593952646429409308) (lf 1351843) (lf 1351843)) (node (lf 876621) (lf 140749501890670) (lf 876621) (lf 876621)) (node (lf 141303419347121) (lf 140746079191120) (lf 141303419347121) (lf 141303419347121)) (lf 3285391))) (node (node (node (lf 13423149208) (lf 954870334661230632) (lf 13423149208) (lf 13423149208)) (node (lf 26941189365801) (lf 9298194940028278063156) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950551) (lf 6493974571253223391252) (lf 16711950551) (lf 16711950551)) (lf 139105067180253)) (node (node (lf 7895918115861830975622) (lf 131954483134528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 135799216046094) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 8191093047033168429088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227907)) (node (node (lf 88521357615255) (lf 8412426952121298173980) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 891809491229130800) (lf 12819226783) (lf 12819226783)) (node (lf 6913040457) (lf 891809488611885104) (lf 6913040457) (lf 6913040457)) (lf 3162439)) (node (node (lf 99517145063587) (lf 8486403080700132130846) (lf 99517145063587) (lf 99517145063587)) (node (lf 6241787981) (lf 693632412504244238) (lf 6241787981) (lf 6241787981)) (lf 2023651) (lf 3391869))) (node (node (node (lf 3288604687) (lf 1008913530458210348) (lf 3288604687) (lf 3288604687)) (node (lf 132504104607917) (lf 1144046259633373248) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867253227672) (lf 8707655917696434176020) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 115457138711704186634616894)) (node (node (lf 12416458905) (lf 1035944475614822484) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 81369229582356) (lf 16711622825) (lf 16711622825)) (node (lf 70925010214945) (lf 1062937480237973536) (lf 70925010214945) (lf 70925010214945)) (lf 3227925)) (node (node (lf 8191210140627843072142) (lf 7084324429206577840156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 869299194036617376) (lf 135802974158916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8255299691) (lf 999895881682239536) (lf 8255299691) (lf 8255299691)) (lf 3391829)) (node (node (lf 15503532199) (lf 9150611973642008690728) (lf 15503532199) (lf 15503532199)) (node (lf 5302181903) (lf 6493992582353198022670) (lf 5302181903) (lf 5302181903)) (lf 7852564565) (lf 878307490654584856)))) (node (node (node (node (lf 106663500726406) (lf 963877533110681628) (lf 106663500726406) (lf 106663500726406)) (node (lf 1417261) (lf 8265105209906579554348) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 999877188910612494) (lf 51132995510293) (lf 51132995510293)) (lf 2023655)) (node (node (lf 46732801155093) (lf 878307492533633076) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 1135039062526099552) (lf 3557072917) (lf 3557072917)) (node (lf 105181121531399715726917660) (lf 7305631313796454940698) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 14167680482238421270592)) (node (node (lf 1946378261) (lf 1117018065000661092) (lf 1946378261) (lf 1946378261)) (node (lf 4362444829) (lf 98417028759584) (lf 4362444829) (lf 4362444829)) (node (lf 8634112179769926238370) (lf 7305703376888051138596) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309873)) (node (node (lf 106113677893785) (lf 8412616103305648078876) (lf 106113677893785) (lf 106113677893785)) (node (lf 98530627489893313900199942) (lf 129754385449040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127590573) (lf 8191345269503022563398) (lf 139104127590573) (lf 139104127590573)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 1026927928028200990) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 7084387492795500675124) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104419007622332438) (lf 990869990729809934) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816731)) (node (node (lf 1237015) (lf 1026927929907249210) (lf 1237015) (lf 1237015)) (node (lf 2023609) (lf 720654009127665678) (lf 2023609) (lf 2023609)) (node (lf 53332690034719) (lf 891797393983979546) (lf 53332690034719) (lf 53332690034719)) (lf 141303956250849)) (node (node (lf 121506840682645) (lf 7084360455804573614104) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341791) (lf 98417297195044) (lf 4228341791) (lf 4228341791)) (node (lf 134156258156708) (lf 90167336108068) (lf 134156258156708) (lf 134156258156708)) (lf 3375425)) (node (node (lf 1351717) (lf 9298185919634883772444) (lf 1351717) (lf 1351717)) (node (lf 1695949) (lf 6051198666989325418510) (lf 1695949) (lf 1695949)) (lf 17181843632) (lf 3391859))) (node (node (node (lf 2080497671) (lf 1035935127954047016) (lf 2080497671) (lf 2080497671)) (node (lf 3288703017) (lf 9371846811632964010042) (lf 3288703017) (lf 3288703017)) (node (lf 16711868569) (lf 8117288049742616723476) (lf 16711868569) (lf 16711868569)) (lf 139104664527069)) (node (node (lf 10330428900450345598996) (lf 954873085252239432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 78073312182286) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918370892693662) (lf 792721499911225376) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3514795)) (node (node (lf 88521357582479) (lf 6420223628153316507676) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362477601) (lf 135801497845808) (lf 4362477601) (lf 4362477601)) (node (lf 6912811049) (lf 891809490625151024) (lf 6912811049) (lf 6912811049)) (lf 3342663)) (node (node (lf 125906229469349) (lf 6862999535715749363752) (lf 125906229469349) (lf 125906229469349)) (node (lf 7315497029) (lf 8707556835206096961550) (lf 7315497029) (lf 7315497029)) (lf 2056403) (lf 3408255))) (node (node (node (lf 663585) (lf 1116999921515298860) (lf 663585) (lf 663585)) (node (lf 1080969475564880044) (lf 9371954905720602493000) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794139) (lf 990873288056537108) (lf 1794139) (lf 1794139)) (lf 1153061709118619838)) (node (node (lf 1269787) (lf 1144030866671910996) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 1112510064172433428) (lf 12819325083) (lf 12819325083)) (node (lf 15101321437) (lf 8117459193125526880288) (lf 15101321437) (lf 15101321437)) (lf 3424537)) (node (node (lf 53328528793625) (lf 8486276978811053899804) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933327044768) (lf 16576544836) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1925347) (lf 1153018270220927024) (lf 1925347) (lf 1925347)) (lf 3408215)) (node (node (lf 8486285992611741450374) (lf 1144046258022760488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972615) (lf 8117306060842591354894) (lf 14966972615) (lf 14966972615)) (lf 16712114405) (lf 1008913529116033048))))) (node (node (node (node (node (lf 286725) (lf 1135014318682636312) (lf 286725) (lf 286725)) (node (lf 11879653543) (lf 8264952087519248678956) (lf 11879653543) (lf 11879653543)) (node (lf 12396644407632502292552) (lf 792711604306575374) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16980549813)) (node (node (lf 5570207763) (lf 900827139535339566) (lf 5570207763) (lf 5570207763)) (node (lf 483379) (lf 9371981927318366765128) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 1062930883168305172) (lf 14967087323) (lf 14967087323)) (lf 70927023841401)) (node (node (lf 102815008792731) (lf 1117010368419266646) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362559517) (lf 84667764465690) (lf 4362559517) (lf 4362559517)) (node (lf 141302345490593) (lf 1062937480238071840) (lf 141302345490593) (lf 141302345490593)) (lf 3195163)) (node (node (lf 6509830173) (lf 6862999529118679597084) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 16576790596) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 7382630468) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195229))) (node (node (node (lf 4630683653) (lf 1116999920441557020) (lf 4630683653) (lf 4630683653)) (node (lf 7315267629) (lf 9371954890327439704108) (lf 7315267629) (lf 7315267629)) (node (lf 12544308434414017740820) (lf 8117459183229922230286) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712114361)) (node (node (lf 83418980840616371656237060) (lf 1026927929504596020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098979476296319140) (lf 1135039062794535012) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890928797) (lf 738675005847797786) (lf 123709890928797) (lf 123709890928797)) (lf 141304359002305)) (node (node (lf 2214830101) (lf 1135033563021803622) (lf 2214830101) (lf 2214830101)) (node (lf 8389042205) (lf 1112511164489383968) (lf 8389042205) (lf 8389042205)) (node (lf 7852564549) (lf 792723701753053220) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 1008894837821505688) (lf 8412670146501176623132) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8486466157489704943750) (lf 140746078945331) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298226494919463764140) (lf 120953661784144) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3228009))) (node (node (node (lf 13490135175) (lf 1144021518340046878) (lf 13490135175) (lf 13490135175)) (node (lf 11879702671) (lf 8486403092794760036404) (lf 11879702671) (lf 11879702671)) (node (lf 14967038103) (lf 9445795893325266255886) (lf 14967038103) (lf 14967038103)) (lf 70926889492573)) (node (node (lf 10671562903) (lf 1144021520219095098) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 1112479277443743758) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 1153006175592775706) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9482770506747171700928)) (node (node (lf 1302559) (lf 8486511163792654336024) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 1153057305299779620) (lf 12953575611) (lf 12953575611)) (node (lf 6912794663) (lf 891809487940780080) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 1144046257217454108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794255) (lf 8117234003248553295886) (lf 1794255) (lf 1794255)) (lf 111830139851395718072385586) (lf 3408249))) (node (node (node (lf 95668115988614) (lf 878297596391964716) (lf 95668115988614) (lf 95668115988614)) (node (lf 106114751783085) (lf 9371900858127027437632) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295834777) (lf 738671708118220820) (lf 14295834777) (lf 14295834777)) (lf 1139548161054703836)) (node (node (lf 10268893333) (lf 131954818703432) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 135799216390158) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051105) (lf 8707655924293503942688) (lf 53332690051105) (lf 53332690051105)) (lf 3244301)) (node (node (lf 87421577519247) (lf 8412471988117571960860) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691323553) (lf 1112511165563125808) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361843396968520) (lf 96764405874736) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3342667)) (node (node (lf 1026919682631049378) (lf 9297996775047603634216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15906611405) (lf 7305631307199385174030) (lf 15906611405) (lf 15906611405)) (lf 8389599349) (lf 3309953)))) (node (node (node (node (lf 9518817198302440767492) (lf 878296495806578716) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802173604) (lf 8265006130714777223212) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14430134419) (lf 8191147080333092323342) (lf 14430134419) (lf 14430134419)) (lf 9298276040562678857908)) (node (node (lf 14161191059) (lf 1026927929101942830) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 1080990368634028116) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 8707854076080038838292) (lf 14967070875) (lf 14967070875)) (lf 70927023808577)) (node (node (lf 981886983952629915) (lf 1035951072684589152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389091381) (lf 792721498770374688) (lf 8389091381) (lf 8389091381)) (node (lf 17248821409) (lf 8707854082677108604960) (lf 17248821409) (lf 17248821409)) (lf 3326235)) (node (node (lf 6510092321) (lf 1080962877084827676) (lf 6510092321) (lf 6510092321)) (node (lf 97926090784102505085681668) (lf 1112511167039520838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13429788191944442740780) (lf 122053173428292) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3342685))) (node (node (node (lf 4764917767) (lf 878296495940796446) (lf 4764917767) (lf 4764917767)) (node (lf 892973) (lf 9371981911925203976236) (lf 892973) (lf 892973)) (node (lf 14832803989) (lf 990869989521752078) (lf 14832803989) (lf 14832803989)) (lf 8523849851)) (node (node (lf 117110136316053) (lf 1135014320561684532) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 1144046262183510118) (lf 466967) (lf 466967)) (node (lf 8265136760400524181660) (lf 792718202181648410) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358904001)) (node (node (lf 237589) (lf 139654084452478) (lf 237589) (lf 237589)) (node (lf 11658900736126495326236) (lf 792723697793630244) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 107598678076771388835266596) (lf 999889283538518052) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522871)) (node (node (lf 1008911880453062808) (lf 1080981568782778396) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5436416071) (lf 1112518865231642718) (lf 5436416071) (lf 5436416071)) (node (lf 13503516619794991923246) (lf 1153043558988234832) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3309933))) (node (node (node (lf 13423018118) (lf 878304193193394216) (lf 13423018118) (lf 13423018118)) (node (lf 12819226767) (lf 8486529193584326639668) (lf 12819226767) (lf 12819226767)) (node (lf 16711868629) (lf 693635711844433940) (lf 16711868629) (lf 16711868629)) (lf 114852675792889672658419804)) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 78069889392654) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 738678304382681120) (lf 140202833862871) (lf 140202833862871)) (lf 9482761497348356702400)) (node (node (lf 52228882915343) (lf 1144046256949018648) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 135801497747504) (lf 12819325103) (lf 12819325103)) (node (lf 135255433986214) (lf 1062946276330995760) (lf 135255433986214) (lf 135255433986214)) (lf 3260741)) (node (node (lf 88255274414894044026257412) (lf 7895981169550786134046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925339) (lf 5903651735997144842254) (lf 1925339) (lf 1925339)) (lf 2007251) (lf 3539321))) (node (node (node (lf 270351) (lf 900827139401121836) (lf 270351) (lf 270351)) (node (lf 132504104607919) (lf 1080989267780206656) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950489) (lf 792714903646765076) (lf 16711950489) (lf 16711950489)) (lf 69826438225983)) (node (node (lf 10805780629) (lf 963886881576763476) (lf 10805780629) (lf 10805780629)) (node (lf 12953526425) (lf 806241100255068180) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 87966299488288) (lf 70925010313297) (lf 70925010313297)) (lf 3162383)) (node (node (lf 8191075032088930599054) (lf 9297915703657241051164) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695665) (lf 135801498091568) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925227) (lf 990888682427482160) (lf 1925227) (lf 1925227)) (lf 3260753)) (node (node (lf 6912548903) (lf 9371846801737359360040) (lf 6912548903) (lf 6912548903)) (node (lf 7449747535) (lf 8707583856803861233678) (lf 7449747535) (lf 7449747535)) (lf 8389566565) (lf 878297595049787416)))) (node (node (node (node (lf 1335443) (lf 878307490923020316) (lf 1335443) (lf 1335443)) (node (lf 128655344124076) (lf 8486403088396713525292) (lf 128655344124076) (lf 128655344124076)) (node (lf 51132995624981) (lf 891790796243107854) (lf 51132995624981) (lf 51132995624981)) (lf 974935)) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 3825639461) (lf 1144046261109768278) (lf 3825639461) (lf 3825639461)) (node (lf 68725987057749) (lf 6051252716781923729434) (lf 68725987057749) (lf 68725987057749)) (lf 70926889394241)) (node (node (lf 18143888236565) (lf 1144037463741677664) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362510381) (lf 891800691847618592) (lf 4362510381) (lf 4362510381)) (node (lf 15772459235) (lf 1062937480372518944) (lf 15772459235) (lf 15772459235)) (lf 3457321)) (node (node (lf 106113677910169) (lf 7822284264148849655836) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 135804450734160) (lf 1630279) (lf 1630279)) (node (lf 132507057823949) (lf 1062958370958999622) (lf 132507057823949) (lf 132507057823949)) (lf 3375457))) (node (node (node (lf 1368199) (lf 900827138461597726) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1080969475362652206) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470535) (lf 1152999578523009038) (lf 52232641470535) (lf 52232641470535)) (lf 16980599019)) (node (node (lf 954862087250813074) (lf 954870335869190202) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564857) (lf 135801497608240) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 9445525683944693301274) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224686305)) (node (node (lf 88521223397525) (lf 7084252369413516525592) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592303) (lf 135800692441124) (lf 4362592303) (lf 4362592303)) (node (lf 129757741858980) (lf 990882084149657636) (lf 129757741858980) (lf 129757741858980)) (lf 3277117)) (node (node (lf 15235063971) (lf 9298167905236374257692) (lf 15235063971) (lf 15235063971)) (node (lf 876623) (lf 140754065293422) (lf 876623) (lf 876623)) (node (lf 17181843692) (lf 9445732885811436437596) (lf 17181843692) (lf 17181843692)) (lf 3309935))) (node (node (node (lf 368669) (lf 963877533915988008) (lf 368669) (lf 368669)) (node (lf 3288719405) (lf 9371981916323250487348) (lf 3288719405) (lf 3288719405)) (node (lf 15101255833) (lf 720657308803399700) (lf 15101255833) (lf 15101255833)) (lf 141304224719085)) (node (node (lf 1253401) (lf 1116999922857476160) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 1112497969141694478) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 8707601881097975398432) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260675)) (node (node (lf 88521357615247) (lf 1080950782456741916) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 1112497971423395888) (lf 17114325167) (lf 17114325167)) (node (lf 6913040425) (lf 8117459201921619902512) (lf 6913040425) (lf 6913040425)) (lf 3211591)) (node (node (lf 125906229436579) (lf 9371846796239801221150) (lf 125906229436579) (lf 125906229436579)) (node (lf 7315529805) (lf 7305604285601620901902) (lf 7315529805) (lf 7315529805)) (lf 2023635) (lf 3416479))) (node (node (node (lf 5436088335) (lf 1026927928967725100) (lf 5436088335) (lf 5436088335)) (node (lf 132504104607913) (lf 9371900862525073948744) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117010369560772760) (lf 792714905660030996) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 115457138711701987074490430)) (node (node (lf 1319065) (lf 131955624009812) (lf 1319065) (lf 1319065)) (node (lf 1531963) (lf 98416223453204) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 87968312754208) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3277077)) (node (node (lf 8191210140077751713934) (lf 7379472334386467536924) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119024) (lf 5369266227) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726115) (lf 9445732861622180626480) (lf 15906726115) (lf 15906726115)) (lf 3424597)) (node (node (lf 15503515811) (lf 1080990365681238056) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 738668408778031118) (lf 7449862223) (lf 7449862223)) (lf 7852564533) (lf 900827138058944536)))) (node (node (node (node (lf 172037) (lf 1008913529384468508) (lf 172037) (lf 172037)) (node (lf 3288703013) (lf 9371909854331165917228) (lf 3288703013) (lf 3288703013)) (node (lf 64327672045589) (lf 1062927584633323534) (lf 64327672045589) (lf 64327672045589)) (lf 2023639)) (node (node (lf 46732801187861) (lf 900827139937992756) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568007182266614972436) (lf 1144046261780856928) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 105181121517887267174711324) (lf 720660608143589402) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 14167680482238152835136)) (node (node (lf 51129237069845) (lf 1135032463510175844) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389140525) (lf 135800424103968) (lf 8389140525) (lf 8389140525)) (node (lf 1876069) (lf 792723699739787300) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 123705863938201) (lf 8486403079600620503068) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217785703672605851654) (lf 135805524607056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007368016167116) (lf 999907976310145094) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 1035935127282958366) (lf 13355835527) (lf 13355835527)) (node (lf 61027123601455) (lf 7822284277342989189172) (lf 61027123601455) (lf 61027123601455)) (node (lf 12618104422856248573974) (lf 9445723835731228196878) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114816699)) (node (node (lf 2080579607) (lf 1035935129162006586) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 806232303759261710) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 990876586591518746) (lf 69825498701911) (lf 69825498701911)) (lf 141303956250817)) (node (node (lf 87971467575444) (lf 8486313005409049673752) (lf 87971467575444) (lf 87971467575444)) (node (lf 8523341883) (lf 90167940087844) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1153011673150914596) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 29140078370853) (lf 1080990364875931676) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679555) (lf 6493920524759159963662) (lf 1679555) (lf 1679555)) (lf 140753663525040) (lf 3506547))) (node (node (node (lf 3154370575) (lf 131954482937896) (lf 3154370575) (lf 3154370575)) (node (lf 4362477613) (lf 9371900854828492554298) (lf 4362477613) (lf 4362477613)) (node (lf 15101239497) (lf 8707583860102396117012) (lf 15101239497) (lf 15101239497)) (lf 9445872513900345131228)) (node (node (lf 1261038683667218452) (lf 963880284506996808) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825541145) (lf 135799216144398) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 7305703374689027883040) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3547567)) (node (node (lf 122606352326807) (lf 6641584557038233780252) (lf 122606352326807) (lf 122606352326807)) (node (lf 8657575985) (lf 990888681219186736) (lf 8657575985) (lf 8657575985)) (node (lf 8121000009) (lf 9445624775231123537968) (lf 8121000009) (lf 8121000009)) (lf 3162443)) (node (node (lf 125906229502117) (lf 7084360464600666636328) (lf 125906229502117) (lf 125906229502117)) (node (lf 630853) (lf 693632415322816526) (lf 630853) (lf 630853)) (lf 2056371) (lf 3441023))) (node (node (node (lf 663601) (lf 1135014320024813612) (lf 663601) (lf 663601)) (node (lf 1080969475564880040) (lf 1080989268317077576) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376104027) (lf 1062930883168206868) (lf 6376104027) (lf 6376104027)) (lf 9445881521099733975230)) (node (node (lf 10404224882845128286226) (lf 1008923977362178134) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16845856923) (lf 1112511163684077588) (lf 16845856923) (lf 16845856923)) (node (lf 141302345490653) (lf 8707755003485306273824) (lf 141302345490653) (lf 141302345490653)) (lf 3473689)) (node (node (lf 4362346527) (lf 1080958479038251036) (lf 4362346527) (lf 4362346527)) (node (lf 1153027619828400288) (lf 135804584968260) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2056427) (lf 108857020432452) (lf 2056427) (lf 2056427)) (lf 3424599)) (node (node (lf 1384489) (lf 1080959579623637036) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 8191093037137563779086) (lf 13893165199) (lf 13893165199)) (lf 16712114389) (lf 1026927927625547800))))) (node (node (node (node (node (lf 155655) (lf 1144021517937393688) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 8486313016404165951532) (lf 11879653541) (lf 11879653541)) (node (lf 5839167571) (lf 7305703364793423233038) (lf 5839167571) (lf 5839167571)) (lf 16443547861)) (node (node (lf 1812127763) (lf 954870335063883822) (lf 1812127763) (lf 1812127763)) (node (lf 417827) (lf 1117024662405972040) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 81371243085844) (lf 14832853203) (lf 14832853203)) (lf 70927023841377)) (node (node (lf 102815008776339) (lf 1135024766928781398) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389140539) (lf 135800021450778) (lf 8389140539) (lf 8389140539)) (node (lf 17248821469) (lf 87968312852512) (lf 17248821469) (lf 17248821469)) (lf 3244315)) (node (node (lf 4362346521) (lf 7084360458003596869660) (lf 4362346521) (lf 4362346521)) (node (lf 1859779) (lf 108857020432435) (lf 1859779) (lf 1859779)) (node (lf 13429720636300764741676) (lf 140746078945348) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3244381))) (node (node (node (lf 4630814725) (lf 1135014318951071772) (lf 4630814725) (lf 4630814725)) (node (lf 368677) (lf 8486529189186280128556) (lf 368677) (lf 368677)) (node (lf 14832804051) (lf 8707754993589701623822) (lf 14832804051) (lf 14832804051)) (lf 17249018041)) (node (node (lf 99516071190675) (lf 1035935128759353396) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 1144046262049292388) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218653) (lf 738675006653104154) (lf 139103322218653) (lf 139103322218653)) (lf 141304358969585)) (node (node (lf 51129505521685) (lf 1144040762276560998) (lf 51129505521685) (lf 51129505521685)) (node (lf 8388976669) (lf 1112518861070893088) (lf 8388976669) (lf 8388976669)) (node (lf 7852564517) (lf 9445525689442251440164) (lf 7852564517) (lf 7852564517)) (lf 3408183)) (node (node (lf 8265006124671624773784) (lf 8486457122796149047324) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1646665) (lf 140749501890640) (lf 1646665) (lf 1646665)) (node (lf 9298240007367613317292) (lf 1153042459476590672) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309929))) (node (node (node (lf 13490266247) (lf 878296496611885096) (lf 13490266247) (lf 13490266247)) (node (lf 97318524477583) (lf 9371846808334429126708) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430036119) (lf 1152999578523254798) (lf 14430036119) (lf 14430036119)) (lf 8658067565)) (node (node (lf 14429659287) (lf 900827140743299136) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 792711603165724686) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 8191345245313766752282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9482770506747171569856)) (node (node (lf 52229017165851) (lf 1080987066072563736) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 96761587064880) (lf 12953575599) (lf 12953575599)) (node (lf 135255434215622) (lf 96762392510512) (lf 135255434215622) (lf 135255434215622)) (lf 3178821)) (node (node (lf 88255274414894044227608610) (lf 9298275991627431346204) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1925327) (lf 8191020979543525720078) (lf 1925327) (lf 1925327)) (lf 2023669) (lf 3424633))) (node (node (node (lf 113260302033030) (lf 878300894926897196) (lf 113260302033030) (lf 113260302033030)) (node (lf 132503030849709) (lf 1080987068756918336) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711852185) (lf 8707601874500905631764) (lf 16711852185) (lf 16711852185)) (lf 1153060609204256988)) (node (node (lf 10805780631) (lf 1117002671837872200) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 1153057303823384590) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 792721502729797664) (lf 70925010329681) (lf 70925010329681)) (lf 3260685)) (node (node (lf 105014032031887) (lf 8486258964412544385052) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744817) (lf 1062947930162167856) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621351947657871400) (lf 1153018270220681264) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3178833)) (node (node (lf 1026919682631073957) (lf 8486367057400671240232) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1695823) (lf 720654011073822734) (lf 1695823) (lf 1695823)) (lf 8121131109) (lf 878287699444989976)))) (node (node (node (node (lf 1204359) (lf 878297595318222876) (lf 1204359) (lf 1204359)) (node (lf 12550791341) (lf 1080969475228434476) (lf 12550791341) (lf 12550791341)) (node (lf 8043744303020015894674) (lf 8707655914397899292686) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991351)) (node (node (lf 10403111059) (lf 1035935128356700206) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 1144046260975550548) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 9445723839029763080212) (lf 14698569883) (lf 14698569883)) (lf 70927023611969)) (node (node (lf 981886983818403986) (lf 131956429316192) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3959791645) (lf 806241101060374560) (lf 3959791645) (lf 3959791645)) (node (lf 1153045214564941984) (lf 990879886334459936) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359007)) (node (node (lf 88521357631641) (lf 9371756723147742019612) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681079912863791333380) (lf 1112518863621029958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057873125) (lf 1153051255569743940) (lf 132507057873125) (lf 132507057873125)) (lf 3162463))) (node (node (node (lf 4765048839) (lf 878297595452440606) (lf 4765048839) (lf 4765048839)) (node (lf 11879686309) (lf 1117024660526923820) (lf 11879686309) (lf 11879686309)) (node (lf 134705007206549) (lf 999877188910710798) (lf 134705007206549) (lf 134705007206549)) (lf 8389615675)) (node (node (lf 117110136348821) (lf 1144021519816441908) (lf 117110136348821) (lf 117110136348821)) (node (lf 516119) (lf 1135043461646352504) (lf 516119) (lf 516119)) (node (lf 9298167940976811344028) (lf 8117360110635189665818) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224751857)) (node (node (lf 6241361941) (lf 1135043458626453624) (lf 6241361941) (lf 6241361941)) (node (lf 11658900736126092673052) (lf 806241101328810020) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 130307497681061) (lf 1062939679261229092) (lf 130307497681061) (lf 130307497681061)) (lf 3391803)) (node (node (lf 1335331) (lf 8412724189696705167388) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 129754385465452) (lf 5436416069) (lf 5436416069)) (node (lf 13503584176538449985582) (lf 129749754937424) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342701))) (node (node (node (lf 13423149190) (lf 878307491728326696) (lf 13423149190) (lf 13423149190)) (node (lf 855780697969049742) (lf 1080989266974900276) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430150809) (lf 8117261028144852451348) (lf 14430150809) (lf 14430150809)) (lf 141304224768237)) (node (node (lf 14429708439) (lf 1026927930309902400) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 98415820701710) (lf 1515577) (lf 1515577)) (node (lf 140202833862815) (lf 7305649331493499338784) (lf 140202833862815) (lf 140202833862815)) (lf 3162371)) (node (node (lf 52231030431771) (lf 6198817663272125448220) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 891809487940640816) (lf 12819325087) (lf 12819325087)) (node (lf 1108012517094375590) (lf 96764405776432) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293509)) (node (node (lf 88255274414894044227608580) (lf 8264916051025648255006) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1053962173398220994) (lf 6051225688587089690638) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2007219) (lf 3187075))) (node (node (node (lf 401423) (lf 954870334929666092) (lf 401423) (lf 401423)) (node (lf 106114751766697) (lf 1117024661869101120) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711753881) (lf 8117360107336654782484) (lf 16711753881) (lf 16711753881)) (lf 115457138711704186634747998)) (node (node (lf 12416393365) (lf 1008922877850550356) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 1112485874916261908) (lf 16711688377) (lf 16711688377)) (node (lf 53332555735073) (lf 990879885126303776) (lf 53332555735073) (lf 53332555735073)) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 6641602571436743295004) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695649) (lf 1153019922709741616) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976939) (lf 9445723854422925869104) (lf 7449976939) (lf 7449976939)) (lf 3293521)) (node (node (lf 6912598055) (lf 8486529186987256873000) (lf 6912598055) (lf 6912598055)) (node (lf 6375989319) (lf 720654013087088654) (lf 6375989319) (lf 6375989319)) (lf 8389566549) (lf 878300893584719896)))) (node (node (node (node (lf 1597587) (lf 900827138327379996) (lf 1597587) (lf 1597587)) (node (lf 128655344107682) (lf 9150485875051465343020) (lf 128655344107682) (lf 128655344107682)) (node (lf 46734814781461) (lf 78070694838286) (lf 46734814781461) (lf 46734814781461)) (lf 2040055)) (node (node (lf 29139004497941) (lf 1144021519413788718) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639445) (lf 1080989269927690336) (lf 3825639445) (lf 3825639445)) (node (lf 53332555767837) (lf 6493974574551758274586) (lf 53332555767837) (lf 53332555767837)) (lf 70926620958785)) (node (node (lf 2214830107) (lf 1035953271707844708) (lf 2214830107) (lf 2214830107)) (node (lf 4362510365) (lf 1112497970349654048) (lf 4362510365) (lf 4362510365)) (node (lf 15369789603) (lf 9445795903220870905888) (lf 15369789603) (lf 15369789603)) (lf 3440943)) (node (node (lf 123705863954585) (lf 1080969474154692636) (lf 123705863954585) (lf 123705863954585)) (node (lf 56630687899719) (lf 122052099571763) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057823917) (lf 108859033780294) (lf 132507057823917) (lf 132507057823917)) (lf 3408225))) (node (node (node (lf 1630343) (lf 954870333990141982) (lf 1630343) (lf 1630343)) (node (lf 129754184655012) (lf 9371846805035894243374) (lf 129754184655012) (lf 129754184655012)) (node (lf 52232641372183) (lf 8191345238716696985614) (lf 52232641372183) (lf 52232641372183)) (lf 16980598971)) (node (node (lf 954862087519248530) (lf 963877535123947578) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515687) (lf 16576544819) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 84667764604954) (lf 1826911) (lf 1826911)) (lf 141304224686273)) (node (node (lf 121506840682651) (lf 1080949682676662296) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592287) (lf 1112497970618089508) (lf 4362592287) (lf 4362592287)) (node (lf 134155788370084) (lf 999889283538616356) (lf 134155788370084) (lf 134155788370084)) (lf 3309885)) (node (node (lf 1368227) (lf 9371954881531346681884) (lf 1368227) (lf 1368227)) (node (lf 876635) (lf 5682263785514463297550) (lf 876635) (lf 876635)) (node (lf 16175169712) (lf 1153043558988365918) (lf 16175169712) (lf 16175169712)) (lf 3482023))) (node (node (node (lf 1207006484530167812) (lf 1008913530189774888) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 3288719401) (lf 1144046258828066868) (lf 3288719401) (lf 3288719401)) (node (lf 16711868617) (lf 7305631310497920057364) (lf 16711868617) (lf 16711868617)) (lf 141304224719069)) (node (node (lf 10330428900450345598996) (lf 1135014321366990912) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 78070694699022) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 738678307201253408) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3318163)) (node (node (lf 105014166282395) (lf 9150296715071022415900) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 96762392371248) (lf 17114325151) (lf 17114325151)) (node (lf 8121016393) (lf 8191246178216592326704) (lf 8121016393) (lf 8121016393)) (lf 3227975)) (node (node (lf 99517413531813) (lf 1080990365010149406) (lf 99517413531813) (lf 99517413531813)) (node (lf 663629) (lf 693632413309550606) (lf 663629) (lf 663629)) (lf 2023603) (lf 3359103))) (node (node (node (lf 5436219407) (lf 1035935128222482476) (lf 5436219407) (lf 5436219407)) (node (lf 864788446912544936) (lf 9371909869724328706120) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253129368) (lf 9445525680646158417940) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304358985951)) (node (node (lf 12416458905) (lf 1117009268907638868) (lf 12416458905) (lf 12416458905)) (node (lf 8254873627) (lf 135799618797588) (lf 8254873627) (lf 8254873627)) (node (lf 12987084341976450596896) (lf 1153009474127560736) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3375385)) (node (node (lf 1318945) (lf 7822194192156302082076) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 12013142084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 1062946276465541168) (lf 16846266603) (lf 16846266603)) (lf 3490133)) (node (node (lf 11745419399) (lf 9150620980841263448104) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 7305649321597894688782) (lf 6375989263) (lf 6375989263)) (lf 7852433461) (lf 954870333587488792)))) (node (node (node (node (lf 303109) (lf 1026927927893983260) (lf 303109) (lf 303109)) (node (lf 3288703013) (lf 8486511174787770613804) (lf 3288703013) (lf 3288703013)) (node (lf 64327135043605) (lf 78072708104206) (lf 64327135043605) (lf 64327135043605)) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 954870335466537012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 1080990369707769956) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053766869) (lf 8117288053041151606810) (lf 139103053766869) (lf 139103053766869)) (lf 141304359002361)) (node (node (lf 237595) (lf 1144039662764933220) (lf 237595) (lf 237595)) (node (lf 8389140509) (lf 990879885126164512) (lf 8389140509) (lf 8389140509)) (node (lf 6778806341) (lf 8117360116132747804708) (lf 6778806341) (lf 6778806341)) (lf 3424565)) (node (node (lf 123708011454621) (lf 9150485866255372320796) (lf 123708011454621) (lf 123708011454621)) (node (lf 7896134315035445444742) (lf 7382630451) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298240007368016167084) (lf 9445795924111591833670) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539297))) (node (node (node (lf 13355901063) (lf 131954482855966) (lf 13355901063) (lf 13355901063)) (node (lf 11142112670088899641358) (lf 8265006135112823734324) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14967038163) (lf 999877189984567310) (lf 14967038163) (lf 14967038163)) (lf 16846119099)) (node (node (lf 5838675991) (lf 131954483085370) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 1112477078420455438) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 999883785980477466) (lf 53332690001951) (lf 53332690001951)) (lf 141303956119745)) (node (node (lf 120957017759898) (lf 7822284261949826400280) (lf 120957017759898) (lf 120957017759898)) (node (lf 4228243487) (lf 135800692539428) (lf 4228243487) (lf 4228243487)) (node (lf 7449927779) (lf 8707854084876131860516) (lf 7449927779) (lf 7449927779)) (lf 3440961)) (node (node (lf 55528357437477) (lf 9150620974244193681436) (lf 55528357437477) (lf 55528357437477)) (node (lf 1794253) (lf 666610814739972110) (lf 1794253) (lf 1794253)) (lf 958547) (lf 3539315))) (node (node (node (lf 9961593105864873598982) (lf 1116999921246863400) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362477609) (lf 1080987068354265146) (lf 4362477609) (lf 4362477609)) (node (lf 16711950549) (lf 720657311621971988) (lf 16711950549) (lf 16711950549)) (lf 1153060609606975724)) (node (node (lf 1261038684137005078) (lf 1008916280780783688) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8120639529) (lf 1062947927880466446) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 792721500716531744) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 105014166282383) (lf 7379454319987958022172) (lf 105014166282383) (lf 105014166282383)) (node (lf 8657575969) (lf 1112510066051481648) (lf 8657575969) (lf 8657575969)) (node (lf 8120999977) (lf 990888681219424304) (lf 8120999977) (lf 8120999977)) (lf 3195211)) (node (node (lf 810742502202319010) (lf 8486313014205142695976) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7315628109) (lf 6051252710184853962766) (lf 7315628109) (lf 7315628109)) (lf 1859763) (lf 3506559))) (node (node (node (lf 5436219425) (lf 1144021519279570988) (lf 5436219425) (lf 5436219425)) (node (lf 1080969475564863656) (lf 9371972920119112007752) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6241869851) (lf 891794095449096212) (lf 6241869851) (lf 6241869851)) (lf 1153061708849987774)) (node (node (lf 10404368998033204142098) (lf 1026938375871692886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 792718200235491354) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212065) (lf 891800694532128800) (lf 123710025212065) (lf 123710025212065)) (lf 3490073)) (node (node (lf 6509830175) (lf 9371720694350722990108) (lf 6509830175) (lf 6509830175)) (node (lf 565315) (lf 129754385449028) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 120952453726276) (lf 1941613) (lf 1941613)) (lf 3490135)) (node (node (lf 3288670245) (lf 6862999537914772619308) (lf 3288670245) (lf 3288670245)) (node (lf 14966972559) (lf 8707601871202370748430) (lf 14966972559) (lf 14966972559)) (lf 16712114357) (lf 1035935126880305176))))) (node (node (node (node (node (lf 286727) (lf 878288799225069596) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 9371756731943835041836) (lf 12416524453) (lf 12416524453)) (node (lf 102157552558725185994768402) (lf 792711605111881742) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16443547829)) (node (node (lf 10134659219) (lf 963877534318641198) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 1144046260170244168) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 1153002877057892372) (lf 16846135515) (lf 16846135515)) (lf 70927023841345)) (node (node (lf 837756402579759250) (lf 1144031966183538774) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959857197) (lf 738678303241830432) (lf 3959857197) (lf 3959857197)) (node (lf 15101304993) (lf 1153009474127659040) (lf 15101304993) (lf 15101304993)) (lf 3277083)) (node (node (lf 6509830169) (lf 7822230220953321111580) (lf 6509830169) (lf 6509830169)) (node (lf 55531042054213) (lf 108863664291910) (lf 55531042054213) (lf 55531042054213)) (node (lf 13429788191944845393964) (lf 1062970465587003460) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3277149))) (node (node (node (lf 1105927) (lf 1144021518205829148) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 1080989266438029356) (lf 7315234853) (lf 7315234853)) (node (lf 121510330785941) (lf 891790798927478798) (lf 121510330785941) (lf 121510330785941)) (lf 1153058410315284664)) (node (node (lf 99516339658901) (lf 131954483036212) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 1117024664419237990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717661) (lf 792718201376342042) (lf 139103053717661) (lf 139103053717661)) (lf 141304358969537)) (node (node (lf 270365) (lf 136355549569144) (lf 270365) (lf 270365)) (node (lf 11658630516849915559964) (lf 87968312614944) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 6778560549) (lf 90165322743844) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 1008911880453079196) (lf 1080980469271134236) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120453701) (lf 140754065293392) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 1062971565098647632) (lf 69826438291503) (lf 69826438291503)) (lf 3178861))) (node (node (node (lf 13490266265) (lf 878297596123529256) (lf 13490266265) (lf 13490266265)) (node (lf 105015240155279) (lf 8486511179185817124916) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076798001593970114710) (lf 6493947549655459119124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067549)) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 806241099852414990) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664121374) (lf 1153006175593021466) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9482770506746634698944)) (node (node (lf 52229017165839) (lf 1080990364607496216) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575583) (lf 98418102403120) (lf 12953575583) (lf 12953575583)) (node (lf 135255434215590) (lf 990888681219326000) (lf 135255434215590) (lf 135255434215590)) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 9372062967922403770396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794243) (lf 8707529813608332689422) (lf 1794243) (lf 1794243)) (lf 2056437) (lf 3449251))) (node (node (node (lf 113261375774854) (lf 878304193461829676) (lf 113261375774854) (lf 113261375774854)) (node (lf 106114751783081) (lf 9298167925027583557696) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950537) (lf 792714902841458708) (lf 16711950537) (lf 16711950537)) (lf 2089087)) (node (node (lf 1253527) (lf 1135017070347386952) (lf 1253527) (lf 1253527)) (node (lf 16711622837) (lf 1112477078823108628) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 9445525687243228184608) (lf 53332689952801) (lf 53332689952801)) (lf 3293453)) (node (node (lf 122606218076303) (lf 1080956280014962716) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744801) (lf 1112518862144634928) (lf 141300197744801) (lf 141300197744801)) (node (lf 1621361843396739112) (lf 8191345257408394657840) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3211601)) (node (node (lf 1368103) (lf 9298023796645367906344) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 8117288046444081840142) (lf 5436465223) (lf 5436465223)) (lf 8121131093) (lf 878288798956634136)))) (node (node (node (node (lf 1335431) (lf 878300893853155356) (lf 1335431) (lf 1335431)) (node (lf 102266259734690) (lf 9371810775139363586092) (lf 102266259734690) (lf 102266259734690)) (node (lf 1744981) (lf 792711607125147662) (lf 1744981) (lf 1744981)) (lf 1040503)) (node (node (lf 14161240211) (lf 131954482987054) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 1080990368768245846) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 9445795896623801139220) (lf 16846119067) (lf 16846119067)) (lf 70926889590881)) (node (node (lf 981886983952621714) (lf 1117015865977405536) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389091373) (lf 1112485875721568288) (lf 8389091373) (lf 8389091373)) (node (lf 6913040483) (lf 9445723845626832846880) (lf 6913040483) (lf 6913040483)) (lf 3227941)) (node (node (lf 106113677910173) (lf 7084387479601361141788) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115941660810297348) (lf 120952453726259) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091627) (lf 990900775847329862) (lf 139104396091627) (lf 139104396091627)) (lf 3211615))) (node (node (node (lf 1171591) (lf 878300893987373086) (lf 1171591) (lf 1171591)) (node (lf 15906250925) (lf 1135039059036438572) (lf 15906250925) (lf 15906250925)) (node (lf 1098999269653364884) (lf 1062927584633421838) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8523833403)) (node (node (lf 810733705035423890) (lf 878307492936286266) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93696104730989123072213014) (lf 1144050660901109880) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 8191147086930162090010) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224751841)) (node (node (lf 6241361941) (lf 1144050657881211000) (lf 6241361941) (lf 6241361941)) (node (lf 1564735) (lf 792723702357032996) (lf 1564735) (lf 1564735)) (node (lf 134706081079461) (lf 891802891542118436) (lf 134706081079461) (lf 134706081079461)) (lf 3440955)) (node (node (lf 11208532131) (lf 1080987066340999196) (lf 11208532131) (lf 11208532131)) (node (lf 1646791) (lf 135805524623468) (lf 1646791) (lf 1646791)) (node (lf 13503584176538181550126) (lf 1153051255569743952) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3162479))) (node (node (node (lf 109962438312070) (lf 900827139132686376) (lf 109962438312070) (lf 109962438312070)) (node (lf 1450033) (lf 9150620987438333214772) (lf 1450033) (lf 1450033)) (node (lf 15101255881) (lf 6051252713483388846100) (lf 15101255881) (lf 15101255881)) (lf 141304224768221)) (node (node (lf 14429642887) (lf 1035935129564659776) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 78073312083982) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 738678305187987488) (lf 140202699579551) (lf 140202699579551)) (lf 3195139)) (node (node (lf 86441664369572614550765582) (lf 6346391615862070296604) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 891811144321777712) (lf 17114325179) (lf 17114325179)) (node (lf 8121016421) (lf 1153018270220582960) (lf 8121016421) (lf 8121016421)) (lf 3342661)) (node (node (lf 95119098552483) (lf 9371720695450234617886) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436448837) (lf 6493947546356924235790) (lf 5436448837) (lf 5436448837)) (lf 2056439) (lf 3219847))) (node (node (node (lf 663567) (lf 963877534184423468) (lf 663567) (lf 663567)) (node (lf 132503030833321) (lf 1135039060378615872) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008923978503880856) (lf 8191147083631627206676) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 115457138711704186634747966)) (node (node (lf 1253525) (lf 1026937276360065108) (lf 1253525) (lf 1253525)) (node (lf 12416524441) (lf 98416223354900) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313249) (lf 999887084515262496) (lf 70925010313249) (lf 70925010313249)) (lf 3326223)) (node (node (lf 8191210140627843104910) (lf 6862963500321660567580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197630113) (lf 1153057306105086000) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449960547) (lf 8707863098672456384560) (lf 7449960547) (lf 7449960547)) (lf 3342675)) (node (node (lf 11745435815) (lf 1080989266169593896) (lf 11745435815) (lf 11745435815)) (node (lf 7449731143) (lf 9445453619753585475598) (lf 7449731143) (lf 7449731143)) (lf 8389566517) (lf 878304192119652376)))) (node (node (node (node (lf 1597603) (lf 954870333855924252) (lf 1597603) (lf 1597603)) (node (lf 128655344124066) (lf 9371846803936382615596) (lf 128655344124066) (lf 128655344124066)) (node (lf 64327672045637) (lf 990869989521653774) (lf 64327672045637) (lf 64327672045637)) (lf 2089207)) (node (node (lf 46731190542357) (lf 878304193998700596) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 1080990369439334496) (lf 31339638464533) (lf 31339638464533)) (node (lf 105180088500219139439820828) (lf 720660607338283034) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 14167680482238421467232)) (node (node (lf 1946378261) (lf 131956697751652) (lf 1946378261) (lf 1946378261)) (node (lf 8389140533) (lf 87966299349024) (lf 8389140533) (lf 8389140533)) (node (lf 15504007331) (lf 792723698934480932) (lf 15504007331) (lf 15504007331)) (lf 3211569)) (node (node (lf 123708011454623) (lf 9371810766343270563868) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768226848834) (lf 135804584968272) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091565) (lf 1153030364848586822) (lf 139104396091565) (lf 139104396091565)) (lf 3440993))) (node (node (node (lf 10134610055) (lf 1008913529518686238) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 1144046258425413678) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 8707854072781503954958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816747)) (node (node (lf 954862087519273109) (lf 1008913531397734458) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1515671) (lf 16576790579) (lf 1515671) (lf 1515671)) (node (lf 53332690034775) (lf 990876586591420442) (lf 53332690034775) (lf 53332690034775)) (lf 141304224555201)) (node (node (lf 121506572230805) (lf 8486276976612030644248) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523358271) (lf 90165322604580) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260004) (lf 1062939679261327396) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3350935)) (node (node (lf 1859747) (lf 9150611967044938924060) (lf 1859747) (lf 1859747)) (node (lf 12175328519692063703106) (lf 5903624714399380570126) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 140753663525040) (lf 3359091))) (node (node (node (lf 1171471) (lf 1026927928699289640) (lf 1171471) (lf 1171471)) (node (lf 4362477615) (lf 1080969476167958586) (lf 4362477615) (lf 4362477615)) (node (lf 14430052505) (lf 720657309608706068) (lf 14430052505) (lf 14430052505)) (lf 141304224653533)) (node (node (lf 1261025489527685140) (lf 1144021520621748288) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362543129) (lf 98415820800014) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161129118) (lf 9445471644047699640352) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326211)) (node (node (lf 122606352326811) (lf 9371657643955939688476) (lf 122606352326811) (lf 122606352326811)) (node (lf 1581121) (lf 98418102501424) (lf 1581121) (lf 1581121)) (node (lf 8121016361) (lf 8707755012281399296048) (lf 8121016361) (lf 8121016361)) (lf 3293511)) (node (node (lf 125905692598437) (lf 1144046257351671838) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241755205) (lf 8117261024846317568014) (lf 6241755205) (lf 6241755205)) (lf 2056419) (lf 3383707))) (node (node (node (lf 401441) (lf 131954482970668) (lf 401441) (lf 401441)) (node (lf 1080961229026328744) (lf 8486511190180933402696) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117015867118911640) (lf 81369229721620) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1153061709118619870)) (node (node (lf 1515673) (lf 1135023667417153620) (lf 1515673) (lf 1515673)) (node (lf 11585104751532957909018) (lf 990890334245060628) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976316379168) (lf 891800692518862880) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3408153)) (node (node (lf 2214846489) (lf 7895981168451274506268) (lf 2214846489) (lf 2214846489)) (node (lf 1153027620231053472) (lf 7986610244) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1941739) (lf 9445795912016963928112) (lf 1941739) (lf 1941739)) (lf 3359063)) (node (node (lf 15503581351) (lf 1117024660258488360) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 738668409583337486) (lf 7449731087) (lf 7449731087)) (lf 16980582645) (lf 963877532842246168)))) (node (node (node (node (lf 565253) (lf 1035935127148740636) (lf 565253) (lf 565253)) (node (lf 401453) (lf 1080987067414741036) (lf 401453) (lf 401453)) (node (lf 12544308438262509879364) (lf 1152999578522910734) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 13872528070710259515448)) (node (node (lf 83418980732527781374738436) (lf 963877534721294388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 9150621013826612281444) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103053766813) (lf 720660610156855322) (lf 139103053766813) (lf 139103053766813)) (lf 141304359002353)) (node (node (lf 6241361947) (lf 131956831969382) (lf 6241361947) (lf 6241361947)) (node (lf 3557138461) (lf 1112510064977739808) (lf 3557138461) (lf 3557138461)) (node (lf 7315693637) (lf 8191147092427720228900) (lf 7315693637) (lf 7315693637)) (lf 3506485)) (node (node (lf 123708011454617) (lf 9298059818845317169180) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 12013387856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855504637150434525356) (lf 999920069864292432) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375461))) (node (node (node (lf 13356032135) (lf 1116999920575774750) (lf 13356032135) (lf 13356032135)) (node (lf 11879702695) (lf 1080969475765305396) (lf 11879702695) (lf 11879702695)) (node (lf 14430134471) (lf 9445732842930482954254) (lf 14430134471) (lf 14430134471)) (lf 9372081034554964132026)) (node (node (lf 5838725143) (lf 1116999922454822970) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 738668407637180430) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 1062934181703188506) (lf 69825498701855) (lf 69825498701855)) (lf 141303419248833)) (node (node (lf 120956816408724) (lf 9371810764144247308312) (lf 120956816408724) (lf 120956816408724)) (node (lf 8523341871) (lf 1112518861339328548) (lf 8523341871) (lf 8523341871)) (node (lf 6913024071) (lf 1062939679395774500) (lf 6913024071) (lf 6913024071)) (lf 3506497)) (node (node (lf 55528894308389) (lf 1117024659453181980) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925325) (lf 7305577264003856629774) (lf 1925325) (lf 1925325)) (lf 958515) (lf 3252619))) (node (node (node (lf 113811198697607) (lf 1135014319756378152) (lf 113811198697607) (lf 113811198697607)) (node (lf 11215908654132681343016) (lf 8486403099391829803072) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101239449) (lf 6493992585651732906004) (lf 15101239449) (lf 15101239449)) (lf 1153060609606975708)) (node (node (lf 1261038684137005076) (lf 1026930679290298440) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8120639513) (lf 1112518859862933518) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 8117360113933724549152) (lf 53332690051153) (lf 53332690051153)) (lf 3178765)) (node (node (lf 122606352326799) (lf 7822176177757792567324) (lf 122606352326799) (lf 122606352326799)) (node (lf 70922862469153) (lf 999895880608145456) (lf 70922862469153) (lf 70922862469153)) (node (lf 6778593321) (lf 999895880608383024) (lf 6778593321) (lf 6778593321)) (lf 3260747)) (node (node (lf 1026915284316102818) (lf 9297969753449839362088) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 761933) (lf 6493974567954688507918) (lf 761933) (lf 761933)) (lf 9224480056518695862450) (lf 3539327))) (node (node (node (lf 1204243) (lf 878300895061114926) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1080990367828721736) (lf 1466419) (lf 1466419)) (node (lf 8255168603) (lf 990873288056635412) (lf 8255168603) (lf 8255168603)) (lf 1148555360443547838)) (node (node (lf 10404369013426501156891) (lf 1035945575126450262) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362559541) (lf 806241100657721370) (lf 4362559541) (lf 4362559541)) (node (lf 17248821471) (lf 990879885126402080) (lf 17248821471) (lf 17248821471)) (lf 3522841)) (node (node (lf 53330676293663) (lf 8412499009715336232988) (lf 53330676293663) (lf 53330676293663)) (node (lf 581699) (lf 135805524607044) (lf 581699) (lf 581699)) (node (lf 68726792429613) (lf 122052099571780) (lf 68726792429613) (lf 68726792429613)) (lf 3539287)) (node (node (lf 10920724719606218145828) (lf 7084360466799689891884) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 122059683840142) (lf 738668411596603406) (lf 122059683840142) (lf 122059683840142)) (lf 16980549861) (lf 131954482806808))))))
set_option maxRecDepth 524288 in
private def p28991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c0408e5f00a93c761168dfe9e3700d407483af00953c6614e80ae9e2f07743038e2e9da3121c7684f1583620062789c20904060554788c15105953c3e1d28e469e1b00d41d78e469e170b2c784c0f104120122781c0e91dbe08241018e7f1e060682783c3b9078612aa782c24505951ece3c887b28b5b19a42d64f039cfe0d8c13382cb006e018a780c0f303553bde0748ef69dff0da477d4efd8286068a77dc0311df53a361028e8c9df700cc1654ef79dee02c274bc1391d2d3be62a085629def00340244ef5871a37d66fa85849de7192424c4dd5855e170c6ea87249de30b8417580ae9ddf058c1654ed1890a177a6cdcd9b07da3b42776c127023a326a395c2af0e861caa758c6c71d621b22381c7cf0e053ace2bc8eb28dc31f3c3704eeb87060f32774cee9024204bc5da4ee9978604645eb4dc1851637023d8c8cb11ae1a2446947878f0e1ec43a54ee785d206aa662c11d02623312772c1531d313b8e12582ca9dc302cc09f4edf805e012217ec28b069a0bf264ec1270262047464e4edd85160bf276dc29101653a8e2bd85de9d433a841f783f107ce3a8c6184ed981e606a2762c1b104293a8e7628ea31d413b5e0d381a31dab0bac1b94da182623682751c3ef07da0f9c1f28ea31b513b4e31286c48f731ee42e14ed187de36a2767c1fb04bd3b362078ecb81de02ca764c00f03bd3b167628ea09cfb180c73e4ec780ee2f92762c3ef07ce01dc6824ec3892e3b063c187668de31efc3784ebf8f8a1e5a380c7010f9a1d123bdc7c70ef53af60d881e09d770e142bc83cc9d7300bc0264ea19b363a8403d8eb707ca3a8e0af8e949d4301ec7514d9b9d421ede1f583e91b351dc63db87709d6f01b46104eb58916042a759c1b7042d3ac62fb86629d5f0e142ef4ead83620772398c7cf0e61278e4f182ff13bd3aae01780669d530bac1b84ea789c21262752ce8903513a8e03b8cf69d4336441f98d949d3f03a402547338f621cca374c7370dd11e0e3e787829d3b07ec0244e9b8c02197274cc0890cc93a5e21580b09d2b00bc0324e938c36185c2684d3f8a3e149c69f45dd857a17742a34e919bee0e32383c7b10e0d3a3e0d882169d1b06c40ef4e8b89b21e22744c36706da0b2a743c28f051a0062742cdcb0b0d3a0e0fd804e8e331e4438c4e8187c615dc1e64e7f82b2057416547ab87c2006c02a8dcb0b0913663c887aa89ab13641e184d49c2f185c1a78e168cf7185c33d4e7d8c6a197273dc289014e0b941524e79823e337a73bc507095d39d615b82b302e51d8e3b183b69ce71d1c3b34e7186920dca737c46b009539b620784a89cd70ba40244e6986921aac1bc47d58fae1f52733c079180d189e30a82f10c4d3996240814b01f9398e0ce83769cc3020407e46ed8dda1d1e3e787469cbf03f472ecdcd0dbd396e37487370e9d39660378d649caf1e343e687649cab03bc025471d8f8e1c72729cbbb00de31aa728cbe11c9f01bc6754549823e31220f8c1f10a910a8e2ff82e90512076415144cb98a6045462442c18c2e132c33d82c1088d393630a86269c2718547094e4b81e60692724c4250bbd391e079804a9c8b18541788e129c5717fc71547b585d20d2413983728eef02ac25547218f6a1dda36dc6db0e41390e30b86310ced39063e987709c7f38cc06d4e3d85120b8430182a48f6b1f5c3e047138f6a1c4a71dc2e106e538e62cb86609c6f1cf43e2c7c70f8938d606e8e338db21f22154c289055138c6318865c9c5f0a2417082a49c5b16540f04e2b8b221972714c71b0f8505be21580b482d705ac160816e9c4f180c32f4e258c62197a3a0c6db0e81388e07980488df31f1c37c4e218126036270cc6150bf2386415a86269c3f18542fe82e70c4d1ede3e986f68dbb1b743db85c29c3b382437a4e1b8e361bda70cc5110a911c6e3e9871a9c2f18ec33d47238dba1c8c1574dd3855e374c37a4e158df21f1c39e4e138bee189a708c5db05951bf6079804e8db31b6437e4e0f8516185c31d85de9c1b0a2415142a785120a9a705c0ef009d38263eb87769c0f18c433c4e058aee37fa701c5071c0303ac09c81aa9bff06c41084dfd813e2ab63a586f38f621bca332c48902110a8614482a08cc319942e386608e731804331453986660d841578dd30e7114ce30c81f30a2e151a1bdc5330b9214e21bbc37b05660dda536ca6d155a1a1c5574dfb811204226fcc6050a610dae1b5836505951106220839c9bef1d343d2c5650dab1b543d24df58f521d263df87488e4f0afc1b9443b8c2610ea38ac2af0e2a1f1c393439f87020e7a6f9c1f10a95370e0328067009a012c066835105de370a6f8c3d90a3e16126f7c00f009137b617083749bd712646f4c6e51bcf1ec43c34de586fa0f6429480250719378e07480ae9bc300941be838d0396377e3a687118f221c422c4c6490b11377601281fd0a4e071a6edc2ef0415376617583789baf10dc2e187791bab1f4c3dc47518f9a1d426e9c7d70e453746102804c9b8b0d543188dc48dd71f343754dcf81ca0b2a6e6c7cd0e01372e3d587910dcd1c3e37187bf0e1d372629085848f331e6c3cc4dc7880a10da6e2c617099a1a8433d4dc38c3207c41654dc1869e18ec17e417f866a05fc1b04dbf8c2e36f60fb854c9b7715445424db983e2151a548c6110c262a426dbc1cf0031) (ReplayFast.packedGroup 6 0x40f614d8e1b01b5169670f81dc8b3b16741df85a48a8f07dc2a3503b83de082a3cec0dd09ea1bfc3ce466f817605e406e433f867e19ba81cc3431db940de0ce83749f0700ec7c150358c5619ba819c69f06a637ca818c5e701b240be719861ea05b180c31a8edd05660d2c7028e0ca057026406c470d82060bf20a7c06f01ba053c38686f49caf0fa42018e57098519ee318867a9d4f11ec753502989be100a36bc6d70eb1409e31a8214a04b0d5433f502389d6100a810c5052029161e39287a70b0d3fde7fb8dfaa03f04d424484aaa03b0f2c255501b884a10a47d450198266055c6fd4fa782a6068a319c5a50b3e18cc7d3415f87fa057c032501786de09f280ac65709511d563aa8768a02711f43ad4e0786fa381a802c60720091ca678a8728a02318d476e500f874a3952806c0ef1dbd377e6ef81c69e0b3d4c1c641699e0a05a403249e58a822792805c00f0095402601a83af1ca9401e222839ca00b076c70650039d2a0d447555001875e1ee61fd80350f713ffe01a8381075e11027fec3d708323dc43c38f569c0f147c7034ffb81023f627fcc63b069e19e27fbc34d02193dc60118f709fdf00bc78287c71fdd3fd627c84a89fe70f8c2cf4ff18dd201520b1c16302ca1f1c1658fef81da3b7a7f6c56d0b093fae0178f1e9fd303dc07382ca9fcf16c42d04f0580ca3c140334fe5881a177a7f1c51f1f573eac02a4fe181ee0a927efc1b10462077a7eec02f1b853b8e1248ee29e0b0d447824fdb805e37427abc4e31ead074e0e980189fb305147ebc48101f93f5628284a89dcb0fbc7724eef82ca3bba3bcc405086e108472087788f9b03bc3e64fd3826e1f3201fc03f05953f46040809e9f9f02242158fcd81de02c2792c1b11e4910b61f18659085a12c27e5c1b70a313f26108821503de3f1e1a5824c9f8b1bcc3724fc382961eda7e0c2e904153efe11f82109f7b03c40748233040a01340078f9c9f77022405781d100313ee6057860901613ede31a82fc9f6b057c1fe8e949f6710ac05b4fb18a0e068a7d7c509095d3eb61f78541072d3eae72d838c9f5315d47d3c5730bbd3e561f18f949f4b02bc05886091c193e8e30382a89f43020408b8e649f3f06dc29a4f9d83ba077c29782a49f3716c432b85a0893b12742d14f998c06168a7cbc55b12d13e562cf85a30cae16e27a7c3ef1e9d3e4e207850709553e4624782fb02193e3e24384891db93e362bb822f04213e161f1852f0a5a3e127c5c6510bbd3e2624685de9dd719643288ed11dd6177a7c3c1531e613e1676884af095619447244e61822e39827b8c3d71ee11ee61cf87b907393e0e1fd80669f0300d47234f7f8832027a7bec3a91ee53dee017818d02ba3de60ac8f778f8e01227bac3e30cae166a7b9c52707193dc620c838a9edf1b2c36486310cfd3db61a7863b0cfd3dae3d186f69ed314442a34f6787720f142cf4f6580ca00dc1654f638e0e0eda7b0cedd0a3618d42d14f5f805e3d761028e229eb7090c70247a58f4a1c227acc47d02013d5e23d84969b9f03c46e74f5584820b2a7a7c52707523d3a7a6cf4d07193d4e3a887449ea311140684f4f871a15047a6c7450ea20e6a7a5c34b1db93d260db85de9e8f159c0de85629e8b180432f4f4384ce08421fcc48307f23a0279ecf3d1e83020408d80fc8197031c06580189e7f18142174f3d8e02101a79dc00d00953ce607980509e6f3bec0244f3586de0682799c36f03513cc60998dfa9e5f11f407f4f2d88b606aa795c12d00360152794c1330f99101e20c83908107104c2198083080d3c9e07287c69e4b08b40ef4f158f6616aa77fc47d1deb02040804ee58a820e6a748c7b30ead397e102827c9b8f03a46e1c205009136ee0248d9b86c63bfa3f1c0e900911f5e07881aa8fa712043db47d1878a08423e7c3fb007601a23e6c08901611f1e101820905951efe1fd803b00c91ef601a83811e291eee1be8e908f7300bc6e147b78036397a220c3f908810e2e1be838a871f0df41c7439186fa0e421c4c37d07110e361be838c85ef0a0c17b44378c2610da3d7c6131b8d187e306861e8873184c21c46718c1e19c2339c60f0ce519b6307866c8cdf183c337439786fe0e5a1cdc37f07351e6e2a78dba85370a0414d439986fe0e623b9c1331dc91d0e6cd83e70f6d1bfe3a186fe8e6f1f1c3b946d78e6e1b5a385c7370e151bbe39b86ee8eb71f3c3ad46cf8f9e1b3a3bec79b0ef91dd63cd87748f471f4c3dc47918fa61f42396c7d30e591c363eb870c8f1b1e443f147358f221cd2368c7bf0da11dbe3df87a28eab1efc3aa47258f9a1c92366c7cd0d991d863e687ae8ebf1f343c645c38f7a170a3aec7bb0b85101e3b78406876f1d7c1db475b8eba0eda394c761076d1c963ad83b6855f1ca415746d38e4a0aba005c6d300151b3e367800a8daf1b5c00546d18da2002a366c6cd0015381e1ec8ef483e318640f84df38c2e381a3dac6ab0f6936f630c8df287470e041d146778c2e19da33fc6170cfd19e630b8678881b0e0c206467d8c2e19f2048c28f01210a9614482a49b7318646de454d8c3215322a2c6190a89177630c8db88a8f18642a3454b8c32152a1d0c38107410e761c0839c8a330e1428c44478c36111a2eac5d50bb93c8e3568e449c0b08c47024a918c1a2a42790c03b07f63c7e12180669cbf)) (q (ReplayFast.packedGroup 6 0x44027c9c13509123e4a890c3450499447e2bb85a0a23308dc702400b80161d2c379910d223244760378af0a2373a7c58b400ba232002c01a801f07b601bc578840700da01ac5aa8b1701e6370c2938b36801701bc00f8af1170a04b4014800aa233441c00f837d050e0a14035806f162e3c6c5c286d780520ea436b510d88324432884c01f025a3dc45569108a223047c8885117803e0a141408527044a072a88ac13302aa43bc1a181a4a227181c29844418702110284fce9f01d204cc7938d9b213d3ca60748f28a2230a1c1418f58a21f1d141c645dd82aa0d8c0d345118a221772886c2870502006c09680a0a21713f42554dfb811204346fd834d01d205447bb4e0b875e382a005c287050a0df488486f30015442614382810832028274cc1371d3136ee09c80e91b7606aa883c06f173944162418ff4a2070f3c1f58f7d1ce6100a7fec1251ff93c9e881804b1e4e0132881c0330062373c880c7c700a12b960378ae49c8f00bc72350ff8a821eea87ed0fb0486428a87dc02f1c4543e61e180649ff70fcc3944ff38aee3fca757c3831d5d044e0898ffa9fa3044c7e846d78dae3b9287bc37f08f60fb439250198916406287ac5770421377e6ef838ca1e70eac77250f18326310a877c089020d110e22184d2a1db12f406f40ab8c1202ac7f050eb85be3972874c42b0549430e19d90c2a1cf1f1430f50e58bc6187a871c0cd02e5438623280aea19f17a486750df85c243763018e0ca1b7029c09d50d98d2a28ee2f48a3aa1af08140ef50d586a619f2869c68721a318ac33850cf9c6e28ea866c6d90cdd385670a80d6a0b3416402450cb8e1e072a864c4fd0349431e3178670a18b0b8c30381d9054d430e31784bf0ce143061a38374a17f0b9c15250bd85ce17f470647338e661b9285dc609015a38ba85cc3e100a939c617686a71ce1416e1a8905aa16f0d6c323869896fb2df42da432b86b60caa262c3fb00761efc1ce81430862131285ac2e5054142ce03e8cf0a12700ec3b690930f660ed42d4420f85f2083a259c3d1096542c60148ee4a1533b0424c4b7d9b022df485450af879200625becd8116fa42b603c8cf0a157089402a4b7d81e62df476f50a58a2215125becd81214a33c41348b7d16fe428c854c06f1835429e06984dd0351429603c8d80a14700bc1048203214339fc031432b8c8e0caa84fc1550341427622d805081fb001407e4151811a0544084509b85c60a8284cc201035e077284bc08701c202ca84ac52f0a5a177a849c3fb0eda1d943d9875f098e130c0a1843100d20e8c11b853b0b5d362e1f583e91b1540ae169829aa0430fac1e78f711ce6408a0ffc2db03fd3b161188ec4a02b00bc7559003a006416a75ec3db003e0e2a714c247048a373c73f81a89bab06c41074d9d80ca06a401b80391d1136362418d4187c6408268ac3e32029323e2418e8085570b4481540df817e1eba06bc0df0556035a336c62b0cd928ee169861e807f00f401f4993802602ca49ecebd04691086202842092730d246214933932624cc04b8095147524ce4998939013624f2287c50f1ba9310e175837487e338a414d4399a1260fc430186590c0219541cc8c8f016e04e46ce8d1487330fc432c86550c0618042ff85f71b1a008c02883a51b3a345484b83db212a015436f86e30ea21d241c685071b5e0e64293807b188635047ee8d76a12b086411281e51a813676024802f188601cc6d743f18cb219546c686550c021964301909307e2323c05b813921290fc632a86010cb2180c849909703f6426c84c4399874a0ebc2388d9d08620fc41cc509b87b6007c112829900aa1b9c3888527039942666a082051aee01ec6d75097822204ac05b8c8e932724cc4c280991325424e32c8655212603cc68a50959a2a424e03c8dae9cbb179c30f4a398942180432d4971899a0d5433e431f863e2fcc28f8bfc863f149c2908c1a861b0c6418f830d14711de63bc89ff12da0bfc4b849ff8ef20c0c18489fe82df0a24147816e94130f6c1ea8b7493fb020400d896f8202397402a477992de27f418a8a088b1712f43bc45838b060ec42c550919df60062847c06d00f62b6a841c531046214d2563d083158d42360fe82990399422e14c8bbca1130f6428f83ad0719421e31086caa05f40bc06e50858e0203f2563cb5700de2b1a841c06d00f62b5a840c7110dce015283fc61b20fb1854238507b8192006283cc70d207206a2606d0791ac201bc606507980f641de0368c2ea0eb087c1128d20a0e706d41055071818e0062837c4291da11b6e36d85c2a0db12ec3d7506b8faa1e4a834c02907e20172833c06d182927de011904293d327dc4f44a858aae26ea4fbca8513ee157c5504a858ac2156c4f749e993d229ec2ae8a84a0cb15b41f587248993050c21884c8a0c7047c23e80fc8eb71d1c7b844b388f60fa43ad44ad895a0ef4259506185f20bec33c505f8c6a1c3282ec04b009a07bc6ed505b809601340f78fe89d0b0f847428054a0b305840ad87c6a0af04d4332439980520e6282ac26f20a709a41084eff9dfe0284185849a9e8311f47a050518aee0852827c78709351c2e385878aa09b1b7c02a504b8486018a824c38b0f0e125a823c0e906c60da47d28efb010e3dda822c1531d29410e1e7838aa083012c02680c30f8d40fe1b7850b1e01) (ReplayFast.packedGroup 6 0x441e1f484e70805133e26786c49fdf081c7f7508d8702392c8004b5f87f62d7a840c3a9170d161e2b68586a0e30024050506f811a043a7f7c29d03b93d5e0928f569f8b19a45384f5788323d5a7cfc48902153e4e2828f0a9f131e9c3b085ab046e3e0a7bcc34706e104161a6810502d93c2e257906f09593b7e093812b18ad392e0178e869b670f0c1dc84b108b612ba688c127026233fa5c2c141170a04f2686cde900a933f623e811f09312d560938b54971f0ef41e585a096bf186430d803b07452d6e0a9810a96ab04c40958c58969b04c46864b2b875e2aca58bc0551cb60e2a559c0f31565091e123815d00c52ace559805096173dc43808f40960703a476f4afd9ee2396c73d4af18aee08bc2cf4ae987d60f9c67e40e3810e038c0684ac589be13ac688424595663e0c12382450f7e0fec1c0802f211a3b7c74380ed1fde2adc30c83a2956708247c18247048a1efc1fd8381005e3a1c55b83a30c3214cc838497d87c6166c1e584a88bbb0ee42ee497787d6100a4b7c4810e491cce23e847b19791b36240814501fd0c9e2bb8243042509fe147828b0219027627384f11b65002e005827f15aa01ec13f809d001608bc562427f8e660f8c193807b04fe3e22193c09d046225bc1938733013a08bc366812b023a2ba43b98afc92df08bc59547338e6601ec03b8b8f162d1cce3998b5b045e0272399c09d064f08bc585428587fa059c032409d8016027456a82850016027403d8ac4813b392c1f18f79013a01ec13f428780aa1ccc193427f850e0a0c1ed801f043e3ed45ca827f16060474240896e84ff0a1c14083db003e1dcc5788f93025602847e28054813b0a147bc8e4b07c60a1c14183db003e2d547da8b5f04fe2bf408e848102021c1c5a686e50ca215dc02a809d129f06c47a5427f9f6a2d7c07c81350912054c3328f0b02a2042c3df8e95011e04ac1e284471eda09fc4a78977098225f213fcab304fe027417d90951f29392e7bc8f9f00f62e3a5d1c20700912e3e141828107b6007c5c78131043e015437386df0dc61cd46e686f106560c9c888910d17460d5c5818af10a16054c0998e4a9f3f3de41428b5b96b62d540988ab304fe0f6c00f8f9f15fa444438287070de21b94886805515d202740748e05036209241258edf040e00da5a6c3e906fa1c1438387030e920edc3c7856b0b46146c1c683a5074e10042628b4c9f3f054c3df8b4d01f20e9c8848e9507863c2a7bccf7900f63e2603b8b169bbb0f6c00f821d210237727bcc28516172c2c03c8b54891f123c7c44f65805e3a7a7a5c2151e960842785cafd1f0e2ba2746c01703b92e761fe8068970b02240874b2987720f142d1403785962ae401b808707820062590c6071c192afe2e385d70a692ae673f8f64956f186c06682ca8d9b0f6c00f82252102445a28ac577042a37847cf42858016145456a800b0a2a01e455c8287050a0f6c00f837d075a2adc1c6874d0e8a1c443668027222e2afc1028dc3036203c40748f9c956f146c2938e8d157d145628a85b1156e2e8c5ce85771fd6090c7ad8f2107fa084c1088b37170a2e547b68533044a2c1e2a08a2b8cd228aa55bc0790a2a16c4017827f003e15dc7f582431eb63c841fe821300c608441a681b5156e2c1c0ac815305fa173c7854b13822e03ea2d6c3f30b592c1e5948b2116262c1c2728b27875a440a55bc02f04fe2adc5938dcf1ef144061d4838ca1e315043348aaaa0e300bc83887c68a2b15dc7f582431eb60ee4108859f0b421454869c5ff0a6942360708ede964f2e7403c8b269bbf00946ef503d8042423279ec2d1207927fe0118f3c861b0c344ff4fc389023f0a4fec11713f941961e99064a0630b7c81850c787d6408a7a7c0251e9d020e1bf8082a06f0b8481b502b85e240ea7bec0251ef9101e01184069f970d1c8784fbd866e434a795c33b218d3b162f4902a9cf70f7c7954df587b237d41c64de18aee3b122bcc5791f9536ee3018e7a8daf17e431345dd878a168204ec21f044a2caa005c00b00de01b45aa400b845e01bc005801f04fe027410291070dae2e142ee8b02956b366c0d5409d80de01ac1ed82850502441c55a8b37044a2e1401a85271bc20e9488d809c956b007c36bc37d050e0a1436b470987523b92368ce73071917763de81b10bba022415c8f9c8bbb15dc3de81b11d8a023c0ef82fb2129016609b8fce80170474005801f06fa0a1c142806f00b21c143688029171e17745c283f987020fe22eec01f06fa0a1c14280590e0a1b44014806f0e122e1202cc3db003e0df402c86df00aa01bc2ee800b050e0a0c73280fb02862e540378b8f09fa0864037806d04fe2ad45aa82251b762cdc6cd81a900863ef202cc28705060a146e686cd00b203ea384c06f0bba007c1ed82870e122e5401a8e650e0e1b9402a8219044a36ee037806d04fe2ad45aa8b37040a06c40ee8dc303be36ec2978fe08e130a1c26e8509172a2e8c1fa8e6502961204381878f098e19a488345dd80d601bc58b409d80de02720e4c489026a12ba04ed11d001609fc5c78ab500da2d540358b17013a045c2ee8b02813b01ac58b806d16aa002c5c78035003e4404581809d1f423ffc5ca409d850e0a1414087090e0a1c44378809d01a6370c0288b3703f6149c0e45101956a09fc2eec489026a054428380f30bba))) (q (q (ReplayFast.packedGroup 6 0x3fc22c2d175038e44c411583a50afa007c1ed856d0a3e03cc2d9837b00a2161413682090f5a29ac3748055062a0c7452690dd154545de1d69130a2eb08ac0e3857d0b660dec28f8a269ec712047b18fa0a2df00d41d05147846e41a2051c0d3014544c60e3801f07b608ac8b7851f071a01bc898801f07b6451a8b9c51b22e306c411690d6a2df08ac0e3801f07b6147c1c6874d09b237c42378c44a2db366c6e15165827235a28adc12b1909451e28f838d0e9a136423751318e9a13646f88db0a09b03ac09c842b228e35a2742c22d04292b862b68ae09ccb04e477b4de58a5244c46f24ae18c8a04ac742446f8c8a160a0e3c22b15c241341d2836f003e0f6c79a851f075a0ea428580f300a206ac79981fb0406082408880550dce1b7c37187111b9a1d241c8840f08de3e046979081038e2adc004816102aa36447328cb8a09b2b841b7857d1e6a0c7c1d683a9186230842b6850b01e63c6c0d58bc102221eaa79ac3a51e03081479c4df58c2a185c3644ae195c208ac1b7801f07b601bc28f838d1bea1d343a7856d09b21ba42c180550c9204ac6d1915b19092b86115801f07b615f4570831f071a1d243b4874f0dd20dbc6fa8055076615b40888c31080613747804ae195c208ac00f83db00de147c1c68df50e8a1d3c1d9856b0ada1bac3748055045a37fc1208111046e41346e18f35004e050c02e4ae18456007c5708ddf18612b861b7801f07b6422428f8e070e9e1d2488483b30ad61ba43b48ae115c60154201822d1bfe090408884dd047e373c0d5515b8a123802826cb9f174241328a7cda315fa3212826c23f1b9d40062548e49885239227cfc01f095212bc2078111162d3a8e10b8eb31d45144608b916b209900de28880371f3e2d5c8004df18ada37c2880c12b00a93e7e8808511006e35446b0851f005e03cc02481fb1f3e358a880c511006e35446b08cdd0456440289dc51f1f3d44061ed801f024e41ae02a905b8dc61d241ed801f0a3e44027cfc3db003e0ea487f4f898a161b1a74bc1351f3d35a6283842b095906960758507027212b40d290df016d2d6e09a848916b509460758e9681930fb44b740379ad2456c0648d691f6a144400f87431f12391c1d2905b006e2e7c1288b86a0b72e241288ba09f1303242da89ef84460dec28f8b68811b0ea463e4037844603cc017801f1c8e45441d28049040239fc74a8063078206c4771824b003200dc04689ef1bbf15b470349ef87b6007c6428cc10a3e045c7d540c98a22364c6b48fb51b4e2e6c5cc80f3005e16d46d689ef0a8245440248dbd0402247c73f806313aa06c4771824b0032032454784c1097a2aac54b850b0cf935a628880771a06088c6b48fff1a020ebc1fd802f073e14ec1ed851f1a0a15b41f98f891fd935a62888d6900ee33dc111801f0a3e0ea46fa856d1a0906ce1c281b3003135d614480b29adf0ea46ca4d698a2201dc681447f8ae211fc39241f783ee152a6abc489021d0e6e002839a9a4304547ec4511875a1442658c5ff0a6d2d9e338906b09e52d4e077842b08ed15ee2bd82108b030b841654511805e16040798b6716a60fec1d7839f00a214442da851f14f52d4e5b38b5319612d862e285d30c2a10bc2394aeb96c22bfc3e98aea99630dec28f85b504562da611a8a2696a72d9c03d858101e600bc1ed801f009207ec10085b50a962da46588b6b16a6150428f87ba96d32da4725915f169d32c6079802f22a201241008fb5224e39fc1ed801f21121d3c3a486e90ed2100c26e81a3022208ac02a4b678b02456c2c08fb500f60f6c00f8b671aea34846ab8d6f07d216d41bd85272246440c2a08a9d0e8a152c2a28751057e175c1cb867f09762a92638c5271bbd2d9e03d8d570b023ed46b78b6516ce03cc01783db22a201242da82011b7a35d42a08e7f123e018c4ea81b104963b8c00c914f011a03246388cb1151e12f454b91650a0e35a2574c74922451606017858116be0ebc03d80790f7e3e0c586905a8b030f6c00f807b22da01e466d8ae919ca15b42da851f211215043a6874909b21ecc36a87690b0216a42b189770c82199c344861d09ba44ea8b6c07919c527fe23e89fe9ff712047fd516b87e625ba842d085071545a601780628e17458c3858f409d173a2c2c15167874a391a8b2cf710f0e458e23e84190236125a752c50b1d4945866a985411ad5135630d861709a9410e2079042a2bf150448f515d8a8215928adc3af1c8d40a61f49028a2b31a8c6f9515782a6415a8aac1350345454e05582a50c0612b28a8c0f11745453e0d88036a29b0d141b9514b956e452630a8474a28f437405b514586b6341a8a1c56d07de1c926ebc4170822375a8a0c6bf06ed44fe28284ae8b0f08843248586a27b0d2433e513b8d82339a89cc1450902131a89bc1b30a313fd620784830c823fd289ac6630d8544ce7f480489e3303b478c4f1583f61592128c5410a3e15b41ec838d1bea1eec3a682511e2927be6d68d371b260dec2da81fd0a4e150454e8dbd13dd44c63a684d90b0544be2948ddea25b14a4884512b811a0062894c46908c612a2893c3e707d23552892c1d52135448e0128f72810f038404380b0a23b081c10082caa237030c16551178ea23b92888c019010e3b8a886c1b1020b019c1e083c507fa006410b8063018e0412884c56d1be9) (ReplayFast.packedGroup 6 0x8946318b3d199e34d40918eef194a1b3438287491ec20e32612d0110b452c4e0408b12960f30946d083db003e149c03c8ae99a2643fc67d42778432084c1a690a11e3a09dc13a804905d6030c1658fcb0b62089459f41659fd60f141218f1d005e018c1fe83b91e42284455983b307b605940fd82090406011c6de8105035a06dc5748b0918e2320c685822f064e2bc47b685b100f233546668cd1160e335a685c3db00f23842641c24321423c7469b8b3d045e0c9c2d18eef1f6d2c2629a86070c0a264a574c243078a428478e83fd07b631c45748b0900f2313a584c14307fa0f6c03c8b0919a23bbc3e98c9295d3050c59e8c631a6a3bbc3e98ca482cb00bc0b28048942b2ba43714165942240341218feb078a428478e802f00c62acc1d9846308d204140da8a1502ca0d1c13a822f190604ec57e8e0b1e0e342a50ac3db003e3fa450a8d3d00aa1b8c3a4912300f22c2269ec1111e0e2d523e8cfeb04861f42508ce4714212bce61b8edc9423090c5084a1587b6007c50a8af302460154371874922462cf459c8fe895e72bd45798fe8942b2c6c58c8fe8942338a4508802f00ce0f147ed90a11a7a284c03c82251679284e1128b0894233e0c75c8dbd1c522acc0178067078a3f6c11790a11a7a284c2e285d10c2a14d450a854f14213a6e32b8f9e9c5300bc72a8067078a018c7c18fdb15660ecc75c81fb1c5208648508213069a41045cd8079164938a61ed8c831c16334c6898cfb1c22001c7a74e0b87b6007c7054e1198e2334a705c12300aa1b8c3a480791bf7448c69b4da180f2334a641cc8300f2316a559c24307520eb455983a51fb600bc7c18aa51ade33dc6978b891caa149c63e81231922364c69ec02f00c608bc193834d20813246114856d0f550276276809c98cb13bc6cf4c378b9e38425fec3c307723c1c74d84ae96c3122409d4ab3805e091c1d28ab3154a03cc79c820904062d842838bfd00c6452c8514bfd84ce06a48a58e2896c33ce4101820901e600bc74f8247209639fc55b8b6097b304c40938be6884f109c04580b0956b2ad45fe83b307b6007c0378bd9190604ac61b4bd980de0ecc82383db003e2f646d08c3780aa1b8c3a4838d2246146c6484bd997362e647e74bc7806a382a56fcc6515fa34f255ac3b317fa0f6c00f8ab50dc61d241c6851b22e20c7a55acc2f15be2b7402a8079022204ac098811d17d62f1c61b8bd9156a427c24480451bf52ff684e8bfd00de01ac7f090a69e0b3c148584f17840a06c478b91709fc3081410c83b307b6007c68181b122e207746d6851b0c0e0e34152874522a21d4401a90b11b253106081813e984b089469b4bfda13a08641d983db003e08945fe81b122e20814620851b03ba0e3430387451fc21d446e18027006a3b946124b4d969a0e32885c0291e9d028e1028ec903ca370c14880a2a2131094206420f8482083a84ec513213a01bc853c225076634da84ec513076608945fe4b0b9ee21d2c6f386f308322c2c04091630286429c04f509183623e72840c06f00d6315a823c06f00d6340a645c1311915409e0a191469fc7409c7a54fcf827235d47014f5d8bee197a79ac4830272442a77bc3db003e34360988d0d1cb53aae37f80d89cb7191c7534e07828a2f526dac3cb096135d6074916d208d331e0da8216992345c469b4bb381122ec609980ae956b03a40248ab501d2427477b45b381c23cda289c22d040a16cc8b881b103ba3fbc30385310ba20e142eb85131e960844044824121212d3688b87448767071c1ed801f04562ecc03c8bb1005e08ac0e383db003e147c6ef90891c0e1d343a787490766136437487690486160c02a840300ce19040888b4d09ba0ee41e184ae976308ac1ed801f1762049c7f14bb18456071c1ed801f17622ece28f838d0e9e1ba402a81111dbe3bb47e78d10976308ac0e383db003e147c1c6874f00de1ba402a8111026204740958be717963f3c5db4b4380de2fb25a0d0bd01652cd61478d748b670a2414681dc8b0301bc5ee4475851216020e3c1c70b660e9479a8f83005e3a7c123806302b22a940798f390f8e186c2e285d30c2a11cc23a8507085d2a961d690808b67071c0178f5d038e00bc79a806302b23aac1e282470afa2a941b785b304f60dbc85087c70c2a37d428491088b6716cc0e3802f1e6a018c0ac8eab078a3e0c12383db214243ec0fd826f166a08440d6912e954b16cc0e3802f1e6a018c0a981431f6a2a9400f83db0a3e2d0c6ef838d176236d46638745214612046e68b031cc232422d9c1c7005e3cd403181591d560f147c182470afa086411490a1166a396c13a836f0b652cd60fd87c7168244ec59a4b43968644b45d951098b8a173c30b9134a1430a2c14682169ebf04c408e8cba9e6b090c0e34aa58d02071c2be8f3504563d7c1d2802f1f6a3f6c12385b306f6147c33e8a27154a2acc6b790811e7219a4101820904c22e5c8504f5f84563cd40e38f5f003e147c8848d390c8a379279ac3ad0d02071c2be801f07b608ac0178fb501e62cac12385b31fba1d0c33e837b0a3e0e34552874d0e9213643b485830d0a100a72dc219048609da551c4e5080529ae1ed8e7b1cb6101a526ce1f03c116161d28f38838f44c479a822b22620e940e3801f07b645dc2c28db11a7219142948d6f006a160c74f87ad22b6)) (q (ReplayFast.packedGroup 6 0x33f228bc02f173907ce0f985170a9926160d8911085370b4404c829a9307087c1128d168ef304740958bb4861b1de4186898f13060c044c2498f86260c1c4c745198ae6146257fc06706a20192575cb0116e92b760718b01038e2b32071c06f01c6309456e40e397fa007c03d83cf160203245b2802f1f6a038c57f8c5d17522cb408a86e30e922d3c74a814315d63a7c59a83a520852d3e5fe83cf019201ec5b28c5d165a2c0401780e315fe0454371874907f63df45a74c5d8516378262ac3c100cd313e01d83fb073d313609c80eb1f6530965848ac697630a2414780e917612ff65fe807b168d2ff60648acd80de2b325d7c289051e378a59ac0e916692eae0648036975308645bd4b818aee4282071c28b051e038a5bdc28d05164142580c07b16012d861458289114e0bfc45e4b338b3214da580cb0100de2cca580c0c916012cce03c8aba961b0e9c55a4b09851a0a2c1179050960301e45864ae987be0f6c6be4a258c3a11c24bcc6070bbd1e3e6d284e31b5510fe21f878e86d70dac7b740019bbe37c400091170f4d1f466de90a50a66077a32fc6350cbd1eb61e184b089670f44259876720511e3e04791088e030b948a9439187221b8a0b4c3fd02d10c9e282865707c625f480d859a848f0f448634145828a044c240878e848b2d842564165820604f2091cff10f5903260648fdd01e603240178243221903260b280c91706048c064816516be2dc45bc8fb516f62ccc079802f0486018c0a98b01090209143808b7e848b0f541bf82290a42450c3d38fec824703240b28b110192059403c8b78819305940648b810245089e1fe8c8e824705940648d8300f243f467940c9819200bc74383c11fd5038e0a980650786043a064c12301c609140b280c912f235ea0b1c22f064d045608e810481c700bc12380e91d3e2c0c78187c721463dec13380e3089e06a2082c01d215503260918165005e090c0318105036a058c06483e107aa1f446c040c9824600bc1218063020a06d40b18245036e15347f583fd02ca3954077900d074a2c2408a87d1019234ac1138d8881930dfc856856d044e332c0648ca2844f08a42a08079044e148467847d181de00bc1218063045e1f44193422795d2289208ac02f0486018c7f583fd078a05946758d271afe32d400e8115044e1b7c02a82190452084c6c087d1869a1f42113cdcd0ea2089c7ec4123a1fa048a5cdc1430fa52ba66de826f1539048e09181651752048c0b28d26824708940914a2b8fa632e2113c0051dc9048e790812302ca2e6c113824312f200bc03383fd07aa0fac0b283ab00f2314c6788cef22021b843b39029154633b467a822f15d125e603c8ce882473c840b28ceb18ee089c6c08d7b04860594017806707fa35fc0318541024625e41ef8d7d02ca0ff46bf822f064e2b7c5748f6d0a6628ac6c24979828605942a087d3196a08bc1938adf020614cc4bc4ae9878a0ee47cd44b787564572113c165096e2eac1138165175112de790816517562ba41e984b71fda14845d444b787a60fac3d384d90ea21db45d7807919d20dfc1d5906512ee150425b8396975f01e46774bad90ca06fc43945d98bb219725d5cceb1a4e31dc290812319212ea603c8cca9737007400d8c60971b04ac14c90cb00a92cfe2a0891496570eb41d48d2e960f0eb41d48d9295e7149c3dd4ae987fa3faa3e8cfeb045e0c9c56f81b716121f422e8c5d10a692b7e1218f8c95670e141dd83c90b42434c2cf478f8e061e3c2634a138a4e43fa508c7670e8e448a3e8d011165103260648765220d0e463a48390890b42d4028416582ca12140178dc716060824122904d040628441238fb515660ecc00f8feb04860f040318e8702b2428c5098b3f15d22e6a242ca11005e05941238fb515660ecc00f8b2b01e63f742428adf0432090c3e88063051a05647bb8b3f17362ebc574cb8d17562ea426f910295bf12140b280f31fba284455983b307b6007c56f91230e9e1ba45748054890b0594079802f048e121410c87d11fd6090c00981b5078a018c8ab8049042605641048af2890b059428380f31656284401782471f6a2acc1ed8feb04860ee41e183c500c63e7c8508159090a06ac25390fb005e018c07982470412080c8518ab720f912161e290a10772141c1b4836f031e12145fe8429084a173c31a8c37036a3a8a574c12b1915284e5d68baf059528460b280f30e0300bc12382430aee08bc03190a1042605640a98edd0b9e3dda242c50706d2063c70984ab08e2121422346cd81e6142c79946c78a0e2a6a27dc11d026231321f2c48307c60f6c27d8e9a84ef141432b86c682cb284455983b3005e3fac1218f2107720f141fe80631e3a059410c87d10426004c0da81b705e60d3413b81fb0412011c1f28b0914262ba4612807907b6049c65f8dfb1b4e1c043664ae98426040c7d24a1384860864109834d1e3a0ecc1ed801f14263094669852715d10f960178ab30766090c7f583c507fa018c0b282190fa206d413b820903f63c741dc83e51e422c1c63880790486086410982f302863c741ed801f142631546498c4f19aa33346688b130a821c1c3dd876b0a362a8c57885b119ad31561ed801f0a4e448c3a28dcd19062c4c62e90ff18a9320e64c90ff193d284e8508a131ddd31c610c8213069a0bcc85083db003e) (ReplayFast.packedGroup 6 0x26c60778e3c933317f44cc49ad83aa082a4cec0eb06ed266607782a492c7066486d496185ba39724aec68f0d0a271a4aac95d13390ef64aa805b1301084e109855f1f2d084e4db856112c5042e0b683471c9e36840558213077e0f2c08581991b760ddc7ea8aa0842705b41a389c91b42084c1de87019d36043a109ce4f0e02084a3cdc4e309be3372380c19906ee1c042828aa08e0336ec0558aa1091212a235ec19f2281114e4f88998873b26c44d6855d12c1084e4e48da102da0d1c8778e8f2169041e0b683471c9e368417281110e02067c1bb86bf0d7a084c877810702160a94229800d078617243038469073a15343cd8a7a84270b940558da11c9e2724380819f06ee1afc35b8111193a36d475182131d1e08d2751cf75200a0f8c2d047ad87721eb2380c0ef02da0d1c4e48da102221c04083810b07963a6e009821694ff29fc74d8ee91d4601d463f4ea39dd2046403a8cba9d3731b408c8cac94ff29fc7748075025e04846234a7f825e0484625416d85ca393c0b649c99c9e0b941a2816d86e229fc23a40a583260d1c0b6409185ca029404849b58d1227224d9c9b113661a0c4da4e85847e06d485782169cb3270434189c29c9f03bc17282a50c0e45c485a470182221c0427d4c97824e047464b41af835e077a6eac3bb078e12aa6dac3bf1b69037e26080de9b0f08b46ea4a858c2a185c36049678c8e19146c34965937e2a144b3495d92ba15542b0896492bb25742ab899a881b1034705c63f0bbd37ee2c885309aaf185c1a48474954f0a942e483af0a9926f61c0854c933b26744b48559137929fe2e280eb05491e6e3cd8aa714fd2a860538140953f37ec4934a9d80d6393a4fac1411aae04ea27dc12b09f527c64ae855d1339024615285cb012127b64f685510abe156c4fa49ed93da15542ac89f093db27b42b08a9e94f729ec54e855515412a9e2ad8aa69bfb0f2400b82169bf7157442d4da19b4203bc85a4da1868603cc1728371036208b40778da0963f04c40938b1e9be318d481c4de39bc637ae03d90669bc735140378c02807300e4031439f88ae0e7c2234da185ca0a9430390d69af3074c5904d5b88f6137c6ad4d738c863a9a6b6c541152d35960fd8e229ab704b46a7c3d500360e9c20c90489a4b10ac79a4ced87b60e32246c577046237840d8859f0b4214bc2968fe30c6a3abc2ef848d07992c2e1eb8b0a99cf18d4816865c9967075464c46378c6e19da63ac01f02623eaa608c1ef04991c5630481e2847b1c5411e4b6f803e0f840918df09617046c5854ab78cae12b20b0c0f31e7208241018b6f02c2056c55b91490f8d2dbe07984d50352366c0254b6d877e40720e6c4a50cc107162bb82128007073400181c4876f18f47a542518b8e175c29b407380e6382c6b94073876e31d40398ce704a23c6c6ad407396da01cc6084b6d84a242346ad425184a23592545ce1f08ed09461288da08547313421581390a0e021c21384471c3e11c214fc34706e509461db8c7516da2dbc54584dd09ce137c6738d6d1606313412891651c022e746a7829f03aa022c15180371f523e52545cde31af20edc63a80ef072605d47238b030b7236f42a08a97128e113c233845b151e2a9c545843520610ede1db8d4e8e0f020401181171bfa3af21dbc3b71bd501ce0398d64876f37ec6b683b7196604d472c8c110e0b054c0798fb0876f35946d08d65075a3ed46b984811aca0fa46fd8d6d006e0f8c040811701f20f3c011837d1a4a050c7eb87d30e0a1c1c10c8749076e0e342b5851b19da168a692c02f0a0e03cc03181a9068a0dcc8a88d25142b28540824dfb9aca382c6b98dfb19ce0eb47fe4dfb9c1635cc26f8dfb1d0a0e9c7c08d5a9d0b382c6b9847b1c5310641eb8023025e4122705ce0b1bd537ee20c8023025e11ec1d283d71bf538467b8874b1bce1bcc3a28dcd08320f5c011847d01023bfa705cfb51cb230426fdd04909be35926f5cd651bc701e46734ddf88524412676c219044a33b469286511b4f15dc4a74da180de3042130c2612055326617190dc992307bc6484a2385ce43a250dc28905c60b2a50cc1d52179273e3528cd0939b1cf437c80d701260a924e5c9cb143227342608a229397286c4e584bb139d286e25e84bf143529b664c8a6d192629c2385c3d70e151f5e28587d69933199c64c439187b60e425fec3e317f900061d480009b130f5c8b141a5885606926bbc3d120512b160c78f7889db13b456249ff87ae27fa041c47b010535a60448ff6853717d414d443f891a10fa574c3d515d134f60d88e84880f0f5c2034b1996022c625ccc0e31731053e05d814e9a270fcc8494d0b87522ad267ec02f02a643e47c347d786da1f5a67dc37f228533d61b78f8899e70f142cd4cf183623f8a585c023161533b6115821f1aed335e0968deb1cf53356098810499a73c5c72f46ed8dda41a2668c3530cf133361159074997f0ea457e4ca3868a0d440d44c9994da324c64c4c9f86a20932649c68b192532663418a6e99271a445584c9186a22ada647c26705d245321c8c01f07220152645c2290446345a641c269207531c61eb8f56984b122409b84aa97fb195c7d74bb58cae44fa5d4cb210b352e767018139189a437c6b447ab845604ac3d54b659da235025a7cb851d692cd655f859a965b055c82b498f87be)))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c53045478bee2a242fe8317148902fe05d80bf1282116453a43799c3e291430a834505da29ec2e685c90bf617e4539854713d6099c0f783790596082c6e78175017206e44f889408a8f29f42a9854715053b0e3a08eb89d7f02f44f84eb984ae0ccc1b04eb585d209b41b94ea783323aa2751c2e904da0dc2745c34504c60dc2733c613055e1df421d44cb8256132a4cec6111339010e021861e933b07b44ce4e4f957e40920f9c1f30a9a0e1400c40a581860292716c61b22910d460f783509c3b01b45ea4dff8cfe1b1208bc12d022e36d665d807b195a03240378bd69b4307f45094d79856e0acc0b8459f8b3e393a59fc3711d5239aa55ec3c9002e2aee1a18345042d167e5f0838117c636844398be5167e146c2cf8abb077a09c403d8bde9577167c28d887317c2005c55e8abb1c36165c1bb827303be38722cfc51b10e62f841e483bb157a2aec2cf859b1c360ddc1198e1c967f35e41c08be3070a2fb42a28b3e9af32f841ed801f071a1d243b4874d0daa0e045f18be507ce37fc6da8403073a35e42d88bef17da1a3c77c4dff87022f8c1f38be107b60e141c18abd1576386c2ff8bef0bbe19448118be69b6b2f841ed801f071a1d3c3748be510e60f241e383bb0022168410c807b00aa2f7c1368049009a44a45ec487397ca01ec5ef8e671b6a2f844398bdd004a0f3c1c687490ed237fc1c08be3070a005c716822f1f1a36e45f6854115663a2c48a4e6797c221cc70ec52717b92ede008804c90e721cc70e82331c5921ce439851b17c237fc1ed801f1b6a0e343a48769176e399c5ef8be51c5a09f4745c38117c60f9c2d8859108062fbc3498d78976f146c5f083db003e0e343a786e9002a07641028bdf043e21ac4328055008e04443f480af012a2eda733c21f04ba2112439cdff002e21cc10c821f21ae2f7a439ce4f10e60f241dd80171cce08cc7cc81e290e7393c55d8abd10e608cc733cbdf1cce0d6c5f7487387920eec1c2801707060e0443981df0c66168c0f88f2310ea153c43c4e67957a2aec70d82310779393e70e8e2d97c236d455a4e1d873a2f926ffc38117c60e146ff8bec9c3719343298eae9bff15142a088ce9bdb0d0c6f64db597c20e045f18da1874e2f926bcc38117c60e145f685450a82248a6b9c1b5049243d26abc60305490e7e040847d08323dc43a2874b1b9a1bcc6f38efe814f029c85a40c5818a0e7a64dcdff20e6084264ac34702e1313e132806697d70f743218e8b1ae5058628081609797042427d4b8784823e325c0cfe30b411a9e353867896f7399c5ef4b6780ea2faa5a3cb4719352d5e1e88ec308052d3628d8f74968f2d1c03d8c94968f326c064806f17952ce601a83af1ba12b7628d83db003e2d32566c0370739042e342810a954f38cc51d4aa18d3a19ea390c5e701be1c8430f4a7b85da39321a8c351223528262028099084527c614d8e1b05551e760c384010f3927b60c483370d1a036433887d50de927a6251850c93cf02f406e434189820d0406f90d113cb1df43ee49e38bfa42fa173c5fd05ce0a9a067c0cf20f52786136837681b702f406d49c9817a101404c84391c3a036a4dcc6371c8616823b1c56d07ee1d8a4dbc9a3161226e406489c91732071c4db49c995ba2b5a4e3c3db221526e64d180c9159a2dd24dbc06b16310516334814493472d5c071857d13462b1a2eac19700c90a36146821916f62e64115828d851a03242ea8ad7051a2c245cc828d00d62c640e38b748bab2b74146c28d057a0ac42da8c5d04150a364db85d5051a16d22eac5d5136f26dc5ab45d58baa26de071857d0b691c5e03b8b188bab16d45cf89b7057a0aec14585d517022dec6f08237049a165c2ca8b391372097c38b83a513da313c35d89e5170d1c5e38b87471412448c5ba49b985160a244f1828b05120c1418b89d8936f16dc2be80e3174a2d5c15d82b105160a245bd83730b2e0d6c4ed89e10616279a146c57d01c60a3414481fb03fa2ce471681dc9363155448c49a397562d1a4cec33d01761c8a4ccc2e51a112606670879b19bd25fe1c183bb095e10ba4b5c96b21022eda4b5d08100f22f024b4c63f1d5d258e1dd85a10a6d257e234804c92b330cc03c8bee92ab0d1413583788d7b1af4587807b163525461a3834522d125360c980648e1701ec6c046c1806e303235ec07700f22d62256c07917c106be10081ae88a7052c38543f587ea3d8a206cc7f00f631b2172c07705c90ef61dd83c90b450e7603c807b00de2f7a172c0791ab9084e0cf86bf06f1042e31584bf06822d9a020c2e51c9e010415f810781e60dc2048c4bf06824342021cebf09e501061728999020e042c04889631c9e010c172820b0082011c0ec81d1015605b42ad8823003105b640e80188157205400c40439362042c4b1810702da0d1c16189c91c9e02ac14486c10d7a12b42068213073a114c0218063077a25444ac896b129a257c347849300b605f461d8e8917cd25462ae89b912fe25444d1849300b625521dec9a9138a26041de89690926255612a8c08881b042c4d8809102da0b0c6ab8da112aa010c1728607164202ac1448d7903660f1c1e48457081925560858963020e3da44aa46c18216258c08382e50d8226dc59046c1820e042c4b189e912ca0b9455389b11aae393c23486c1133926de0ec8f6912c9) (ReplayFast.packedGroup 6 0x2a7e54f8916a0c30e141c082b505d215347bd4db99b724184489868312214186344868f126136e6496892f0d0a243a2eac0110782175212cc25910d12eb61c283811b7106f65d681bb037a228a828ce0f0429412e82589310d1a2442825c6930d0e244a823c6930d2a24b27d8cfb1125a1a54488504390aa1a3442d903310c14106497868712593d7630a83c907760e141e086351dd63d726f9c3551be540ee1cc88d511a61a0c34788d712e2232a815c05b180540a61ad835d19b1409642d82e911a13ece36b8fb2a03b1a3c4654fb18d221a4c4874e278c6a389a62ac01118a92af655e83729ec70d0c10b45cd9f621732393c2b50e4d384e1c28381124a07c44304b83870a0e0446781f1109921d61c283810a8919e61c28381122a07c442b46238022388a2e6c5cd10ea0e141c0891f03e2153415a82bf1c262a7c80e837311a117367d885cd0c4640a433c4b7183ae082a33ccfb116e21734311863310ea15f448b892711a20ba433c901b170519e61cc83c90776168449481d70d062afc105892b057e19e25c1c59915660eec5c146339ec6249a311ce1305da23422e6cfb1073240ac30a8e1f0b9a384c81286230c6640b448b885b0b32156449488e30d26119c486502d8aa6216a815cfb1203a40a62a78926a03b4074493502585e2384a80ec3570afa0e641c1861d0d163ccc48b892b0b32185c3188ab3212a406e0718b749fef185c3188eae9fe3234c2a788cc9fd724b418b88a89fc30c5c4514fdd9f363f6e18b889a9f37246c2a888e693633e6c4d888de9f3715447cd40db914623bc3fd88fd05a2036a630c09918c1036e04c80da9f9f2394473868311d13ec643a85b891031dc44404f97870235342a08d4290eb005c7cb887504d23e3243acfcf1f2e3ec42c8859507020e142a283991f663f6c7ab88750aae3f727abcf5710bd3f76496831b11a53f6e00b826b1f193f3e7cb8fb10b2216541c083850a8a005c7e78f8c9fa311a40244fb3870a005c7d94fcf87320e1400b826904d63d047d9c5a50bf214d27d8cf9707020e142a283990792005c7d889151f660ef47f18211042a4184134826b124a2164467868d0d16157c485892108ce23827d9c27104de165c46788591e82248c2af869311c2119c4854fb187920eec7d8822f0b453ec67cb83990792005c2cb821104d209ac8198faf10ae233448e85570ab21a3448c88df08ce24227d7c0110aa2153c2a9884f10ba3e7e23680489f37153c4724f97849e26dc1dd822f15662dc45c1c3c109192dc61c083850a8a2dc48af8b829f13005c70f8f818dae07727bdc927123e3d8e2ab885a8c670eec1c283831d1a14d43194e1387920eec7098e4d0bf2166a2e6c2b10b9a39327b0c06f18393d067a0892290eb21e443a855710893d5e426869110b93d064908691119d3cd646288e50d22239a799c929124e1a44468426380220f0413180669e3b3c744864f21845e168278ec9290d1e249a78dc8a10d1a22b2782c4ef119536264958687125105e66c48fd102f23d024acc01100950e661cc89591e093c3e30181e0989f00441e08c4e92b301bc4ac80c91e0f01ec0394f058732341c03b806b00e603244ac4f038c120aa277fc8991dd30c2c4574e779cee0c04182887a9cef21a418788d49b8f36bc4348307113136be18082ff10c936963f883010fd129f603a859e942700240e143999cee01cc1cc80c9183e01bc6c2439987323ba473b807300220e0400f8e23019207ec102806f079e31146148a1318010e661cc8c871cee01cc1ed83811b2e00440648dc7186634ec0148f4f1b610e6673b8073038e36bc6d289b7073219441ed8a7d19860e041e383bb0022141c254840f1dfe1c1c7cf80d3044a370c69d4eff8752365a1cccba7078e0eec1c28eaf0732141c8004a7d9b5e2e9c1e383bb026a29f47578399085212c253ec3c714f9369673b8073038e36bc1c08d97136e369477f8cbf174e0f241dd801707060f0410c82251a763c7469e848d05f609a484a81de9dff36941c08d9719860ea47084eef896a111a774c0111e1d3a9e87582df017a38d274dc06d186539de03d824f0b720e041c285451b2e457c6d84e118232384271fc5ff0a6138561ed8f9e991b204c457831111a92a8e05e82df1c7e187a2ecc12b0209172e2e585d8951313f47004a7d87c6194473b4a798a0e12a2147c4a9015a12ba047c28f011e425253ac0290e1129ce1f48aa28a9332342728c88822f045c2a48c78945b0ea47824a1f945a28c43448a1e94c30b5c70a836094b314d41198530948b3a6c086435185de0d4234ec6310bee1a7432e4a3589761f5470490d1055a41b250bc4a71e8927ae17482731cd1278631a86628ee3224c3488890806300c489540db880a036c3b8842293a7061c06e49a18bc61a3c30f494184e20dda05fc0bf14f61aec543477d98d604e46ae45c98d6229ea2c5c6bb0c4d151e1a18ea686f302f415540bf8bf229f42fe8a450bf629cc2fb8a890b8e188431183791282151c530832106160c8c50b8a5913420d0c38683751d6a274c0ba89eb017e06fc4f843798bfa29142fb8a8906f20c5c53043798bf629cc2fe8a450b92274c2fb8a890c4211ac53c849308b229d42f080bf0b16026c4d090ed0efa184c1408379033228d419e829506420abc50b81e913c227aa2e4c6210a8e)) (q (ReplayFast.packedGroup 6 0x7c425290f91e79182e2ed80a7002e078c0f080db04ca05c4575839907920eec30584a5094e43a44878631199633441379029203e41f2305c0a70bb6005c0f080db03c6099c2e683990b7716ec79945db81b609940b88aeb04ce17341cc84590bb63d5c305869110ea3d0438f855312311c7e1c291128c170e6406d85cd15d605c413284590bb6029c3b88c61045a40a22edc5cd0732036c1338aeb02e2099422c8f3316fa029c0ec81d51a521a4448c857f10f1036e05385cd002e036c266ca4d09470e1450440db84ca0e641e48385002e0e0c0fd84a321a6362406d8a190bfa414206dc4a304ca07ec86980a701b6432c38f44a3814e09940b88399078e0eec7918e1f0c4e036c2fd826f0952141c81440db802e3e040f140a781b642f406d826502e22bac13385cd07320f2400b80a70d221a2c22c887b099a24c222cc4590731029e06d826502e22bac2e68399014e116625286031c6243a2053c3990b9a099c13280db02e22bac05385f31e662df4496909b1a5a04e42bf902904de21e206dc2670b9a0e642ed84591e662df406d86451259036e2ed80db0a3611645758171073209947d884a30c160e141c186910d1622ac4988e0f05fe230222cc5db04ca05c45758399094a116487dc90d19971a544934459873209942ed8aeb02e2129425380db0b9a43ec34a88a9199606fc0e090df08b221e2665d0e907760d7417f8ccb117e407c6e050fb921e43ec2ae8854a1fb0d3c10b50fb870a0e040f890f98a9e242a874d0e912261a2c48750e98d2a1a3449750df90aa1a5442e50db90aa1a3443050d39c8a216a695c92b0d1a24322edcd2b0bee2bac0b884a504ca17341cc90d30bb61972869c5f70c2a3abc34e86351e360bfc45b90c78d1a230a695c0db0a3634ac8699067218e05c2869c171078e0eec2308467095134ae13285cd073234ac865c317114d431e1e383bb0c4e17ec25490ad88ce3e6e235895881b709940b88aeb0b9a0e6465880da9a5b0dec48d8691123132c61c284a51a5a32c479ec9090d2a2462696cf9b12121a3434e891c81b709940b88aeb073234b448d88a30d221a4c2f789191212128c228846b01b534b62e6837a84cb1734696837b04ce0e141c08f3d215a2354132884d03e23c8c85fcff1119d099613388cd04ce09942ae88d284cb34b413390ad11aa2bac0b884a5119642fc79e85cd0792005c2fb865d0c6a22bc6e3821704ca08d285fc2670b9a0e6430190bd0cba234c31890b58d12235a856c5cd1e7a2df43228398a08f0d4c608502b8aba2132696c39904ce34b446a85cd1a563cf613388d09a5b34b413388cd002e3cf44698e4514993cf613388750a9e233a696c5cd070a38fc13385cd07320e146968a091e6534b613385cd07322354695c64516f905c60b88267215a42bc46a45bb84de16ea0b8c3990b9a259c0b8444b9f3621dc48b90bd0afe34b44534171a15e112c0b88aea98c3411c488819b18c2200a694c399125a1a2c49883c9002e13323b8c5cd070a005c0ef911303b905c61cc892d0d1624c41e4801702e2133626682108b6f181c29b44cd8792005c668863b042905c61cc892d0d1624c4823891104ce3ccc00883c102e209bc266835303de25c4032824c899b0e641338f3302e209bc823891100220f043b884cd0322019c4208257205513361379029073105c61cc892d0d1624c4823891104ce3ccc2e68c611006066c63d85b70ee221cc4208355018613340b845b784ca16da63dc011078225c40324c6181a617ca43dcf33014e11642f9c01100911166137823488972bac857887b0e3e42f438f88ab0896189c2e68f9b123600542fd88f708b2200c6308b410132148463d4459870a0e0423681f111ce1544491444b915617347cd891b0be6217c0df8d2908960e641e383c108d6244422c84e109de34ac665818d09a5112e1c1880318c2112c2fd842f120a024c05e8f3c98c3200c00a88f7168231827cdc38521691c7e2e683850e3e28262fc85308e3f06e400b891b1c3e22ac0f085f31f36244422e88f708d6200c14d871f0eea114450489049f370e641c283810d1a24a4498862703e209bc2e385fb1246273c44990bf08da3e6a85fc8f71156005440180b30132095c633487b802e21ec7c48e1f03c521ee85e887aa16b17e429b487ba15e21ec18988aaa15f17343304d2d96fa34b40e08876a15702c44f14aeb95d642aa856c5cd12ce0e62439c17b00b621ca575c26710260e641e38015215a2bac41186950d16206c41388210c2e3714318828d02123abc6e08603215d2bae1338813215a17341cc8aeb10361a3434e882695d7099c40990ad0bee185400a84a108d602c42838aeb1d5e278c31a90af901e0bfc40850ad87320f1c1dd84af104a12c4348845d104542ae2e683990cc2259c41250a7924e24ac3418928a1471a244934f0f802e17fc78750a1826e0dd48608343170942761a28210a12702ec4f8507d9b82085a83dc4cd1c2d41d61e48017042941ce62a84cb822e141c2654c55802a02bc22f80b484cf0f2400b826718aa40b6138826b0421099e62a826704da40b2836cc1b00de3602816c385070240b42a2891e84cf31541e48385002e0e04108854504ce40b448f4c5586ee00446f18c55191e388a816d02d0c66245c2fc8a7aa0cf217c473855f1235419648b857f1251) (ReplayFast.packedGroup 6 0x242422e82d508d61a44451846708ba23bc3fd82d111be114447e831d0cf20aae1ca89c884cf18ac1cc86850c1e02542f582ab08da119c23087f908aa387c47688fb04ce2282155c3990d0a062400882ab1f3623b423285fb066b162c027431d80223a0a155c62b07321a143078095070e0aac46e42d58c2a0f241e3801508d617f4757863f068640dc85542ab812a0e1c2f5846b1c3e11443f9889b11b6099e20282810a4e147436d829a8313199c03480950732259c22e88d1118e05c63488467119a0e1c4624069812a0e641ab80690cce1a1c4b38aeb1b12119c22e869111ce23dc1c3891a80d30d5c0b880690312099c5db41eb83d607a47a08bad1101099e49683991e6a0e141c081f10aaa3d020c4c06902e224b416c860d07323ec41ab893110ea11a4227845b1e82200c48288f7017a10140c280dd0dea382421c87af096a150c70b88c105060cc4391417180d205c4348892882e301a404a8399123606241338170831301a448d809503122444133c46711ce0e1c22e88f6831301a449888751246184470f88ab05020b3c0b688e708c223dc133862708aa11b42e389051006273c05e818911260aac19981ed1ba5099e48d855310bd05b648d8095074a0e1c47b85fb0c4e419a034c3990d26099c034816d209605c466885c70c4e16ea0b6c06904ce025422e816d08ce2eb4419845106a633444b8867d0b8e18a431d84b508d6189c18e865b066a143c42888f10fea23ac16a88b28a1f0e1c42b89150ff623f445c82d585aa07ac05e83950506399a18ec84f11b2237c3f988db1162238416a81eb0bda02f4309840505060cc4287416d87320e141c185f90d220c746c4406984ce0e6404a806902da11744b88d8908ce1a44419c8e9123a0e1c47c406984ce01a40b645bb8b762424348c6911f6516ee42a88750aa6242a0b6c3990d26387c18b88a080d3099c04a838102da119c03482191f660ef470f8fe10afe2c1c7ed416d84ce0e641c283831b121174479816d122e17e418ece0f060a22f20b6c095070e119c4714069863a099c04a801700220054233806910162054348816d070e117440b406984ce119c2dd80688d2316542514069802217340268011078201a41ab80950dae117432d887311160e1c442465b90720e1c41a45cd80220f040348357110621cc41945bb84ce119c008819b0095132e1c2838111c207c4427426787321a4457583051ff222fa132c305117d05be48b838711e5045e1c18609085d029e479809b114d02561cc85cd04ce029c088811702de09942dd865b10f6259c04a8d8916fa132c498864318f2117406d44cb8732196c04a80a704ca1a1c2654095814e044408b865b0b7621ec13282670b9a0e6446a889911a22df43218c79012a026c3f88465118d259e82588d711aa1a14465465d9a56234232dc1170bee16ec05381110b9a0f1c00a865d0c6a04342edc12b023a31222ddc265022e029c088801521c202d20b7c26702de16ec46a8117014e04442e6839910f6259a0b7c117014e04442e683c7077617dc3188ff70cb60a2415d828d154205bc27c8aef0956119450445bb8bb616ea504c8a7012a1ffa43dc3c7077612bc22e84b08bb70c7405345bb814e0994265c3151155099670f811682e324a4349890c822f029c2dd84cb1472132c08b85db04ca05c4144860b8c063fda2edc4cb07321a4400a80a702220f1c2dd810d04ce17347d888751e82153c48d871f20e5132e05381110b76099c646826711a6045c1848ff70c06176a132c0a702220054526887a822f00540538111078e16ec08682670732282446988d70d06235426582650c16045a132c2671412132c44c88d30732235c34188d50f62029c0888015094202d413244cb8732099c50488d311ae1a0c46a8a4d099528261cc80a70b76282405385bb14730c0c45f45bb814e044413385cd0732005463087b10b762bac31a8e7d147202d40b88315115116ee1cc826718c21ec405381110b9a005446988d70d06235431a8e7d1472226405a85ba8f6343a43d84c6184ce0e641c283831c1e318464b8fb111a6407446a4c97814e04442e683c707761804255866098c3029c0888dc118ab0f1c00a810d20f60422575d0410d221a2c49844cb84ce0e6414486031fee235c34488cb002a029c08883c70b9a39f408684ca949b173473e80a704ce0e6433082890c063fdc00a8111078e043452688d70d12232c25080b101d2325a526c2890c063fdc504c68b0606230a2edc0a7022200542ed887b816a10ac30547718c2e18c41468eae8c17029c0888015016a180413385cd0732196c62a863121d242d446545db84ce17340b888990b771984132c39904ce029c184826511ae1a2446584a1118e026c283812718a50c2614688d084cb18c430b8111078e0eec00a8eaf0c0212ac6e2810906123704457417187320e141c186950d1605c4300842f094243a448686170c620a347244171a15e029c0888399078e0eec255817106ba0c541818c53115a225c27e8e1682e304441e3801501b637140848dc10606225c04d88b281b723e404d88ac814f176c06d82650b9a0e140b885310bfe3fac2e6839901b6099c0b883850a6217fc13280a70d2234a40eb88751eae155c7a041718bb6036c053826502e22bac13385cd0732005c0f081e30c1616ec34a83850702))) (q (q (ReplayFast.packedGroup 6 0x2463428090839b1adc0e6426183ae098219ac5f70b910c961a49158817f190405f431d84d2411a188c01b0a21053e03c814e855f08945c642ab87ae4122141c3df19ad09c61168f16847b08ac57041eb87e611fa0f4c3ad1add07065d8909e82b7086c81e40d1870a0e040f840bf82b60e6405f81c11b72034449c81e88383070423481e983d6056c0688377002207a20f5c16d1256056c068834906ea02fc830815a838302fc0e089270382056c068816d12560d2403488e306ea158481241c1817e056c068816d07320e141c08bb713d607c44978fcf0aaa249205fc0bf08ce07aa0dec1bd10ae21240e0884483d73e6c05fc15b05da03440b680bf047a24aa05fc15b01a205b41cc83c707760f0400a81eb04e20a441418913017e11b4230880508aa12a447c80b3013213442498c5909d23222141c01113d601340088f9e84e307ac0ad82ed01a22554348809500220f041418e6904e20ef40338ab4850705b470f88ac83d7056c0688011074a07ac14189eb00990a0e348828d0c2a056c068816d012a0f241e38833115a17ec6f6896883d70e940ad82ed01a21a440b6809503d6103c14141eb874a056c17680d10d2205b404a81eb08ca0a0e419823d86920dd20f5c15b01a205b40f58291074a1a441768095002e0e042fd88331cd227ac13881e110a206f459541eb874a056c008833482e311744638171012905be0a58b4682b701a40ad88991dd201a40b68ff911ad056e70f8069073205b446b815b0c0e21d47f88f4082b7185c1448eaf11a621d47a08ff1157e07642ab8f5681a305bc70f806902de034446881e702ea056a0f3c691119a025423288c7070e11b4462415b9132234434888cd012a1fc40ad88c7070e231422a88c90a4e3afa0adc691119a17ec2308627118a157c42640d182de05b41e383bb02b611740ce84b1033a00540cf80b1078e065c0848615002213ec41383491ce2114412780d1136e3dda0adc16f02da056c15d83490686084c46185fd061622b20adc15b02de0bb41b9415b83ce05b4133892b06c605bc1768011002a1a9c33e815b1d0a30da0adc3c70782056c22141e782da099c7fc892a82df05bc1cc81e71e3a429c0ce8c551b82208418888bc83cf079c133816e83d309cc024416f80d240ec034816f07321a3c46581e90fe208f44578f3303ce05d4418828303d621341378e7685070ce405d828305be183415786d9055508f60b68069063a235a0f4c39902de1a3c03488cb02da235c0cd8c551b8208f20f3c39902de1a3c0b6806903d2235c46581e7063b140470b41e780d207a481d806903d222bc141839902de1a3c465860d02ea20c419c823d03361fc416f80bb061639dc44c82ab0dea1c8c0f381eb109a0b8c4d642ab85be037211ec069191907a61cc816f0d1e00441e081e9047a0aac6dc881b0692063c0328dfd05ab1c9c12642ab833a16e4410423d82da0f1c00a823d032e06740848dc1104d08f61cc8ff91b7107a61cc816f0d1e05b416a823d03d20c8c45041e98c1a065c0cf81e9041a067c306819703d20aac192887c847b0d0c71d41e9822200541e381090792005c10883431c760dcc75a8dc1059a21844568843100a22540f48255050202ec02d833d04790b560b6831111860d2471d8323112d0aae1a485d5033e004412681ef009105be0b6806911a624bc1a4816f05c20dcc03488d302de0b84144816d125e0d2430b839905aa06740cc82ab1e390b5603488d302da24bc1cc882304ce3c7462a8dc1062222fa0b7c06911a60e64454816f063a067478e8271064221e20b7c39900d2234c0b6892f11520d5c78e801102de1ed402441f98c0a168a0b7c06911a605b449783491da905b603483990cce05b46dc90a702de1a0c46981f911520b541abc19d063b0c8c41142d586ee099e1e48017205907e60b68069073205bc34188d30cce429c6dc83c9002e0b840fc89551bda085a0fcc2e107321a0c1e48017033a208c18888bf068640b41b9416f873205b43338db900d20f1c1dd801511aa07e4133846902de065c0ce81090962209405884fa82df0e640b68667214e36e403488d502de0f2400b82d5206e398c1a1827104290b561cc816d0cce01a446a816f05c236e413381f9078e0eec1e084b10a1a113c86084da855709cc79b426783f223dc03488d502de0b841cc816d0cce429c1468db9012a3f3c1c3891b0c0e084c81b8267033e0dd2133c011002a02c4862804e83f3199c1cc816d03f236e2109c3c9078e0b0c1a1896882df05b41cc86671b7205bc47b81f988b60626008845f009505be0b788ab00d223541cc816d0cce429c6dc8213031207e2109c16f124605b4496855710bd07e603488d5073205b433390a71b720ba4139820b03720ddc0ba8197033e210484988028313062413985b883130afc15a8017002207e41358213009105be0b6892d0732199c6dc838500220e040f8885f0ac23f44473416d8cce0e640c4816d04ce05bc22e828905a905be1cc816d04ce117447980950702229c228846708d6240447187ff02de0b4470c82ab123d099e4948685121905b63338399078e0eec1e0801504ce05b4236846708c2200c22a89111c3e23dc254890509a222ac05984bb017a026416887af19121dfc2778eaa82db1a44133816d11cd099e348828d0312199c1cc868504ce) (ReplayFast.packedGroup 6 0x1714562897e83f302fc340890f0ff223ec2f182df0c3e1f2436c89e702ea0dc2048c381008e02fc35f86bb00ea18ac340838503e209b4048890b121e1fe42f182df0c3e1f043ea82cd03f22222048c381008e02fc35d80750c561a041c281f10706024449087fd030e0b7c4d087c10f921f5436c89d313ce02e415688ff1dde19c2048c047017e1aec03a862b0d0209b4132829b01220b3441f855111210a6e02380bf0d7620040c382e900ea18ac13687db0df2035c049829b063a17842f782a711510a6e3ed86f901ae024c13683c9077606e414d88a9218a075448c88790b4615fc606429b8fb61be43ec871b05360b4447a89e70892240a18ec047017e1aec40087db0df2035c04987d90f220ba434085b50afa192c24982a111ea22a422482d113ce240a132c31d030e099218ec0bf0d020e1418e87db0f8a28ec2a787ed0ff607643038534863b18ac05f868101221f9c16685510fd50b362d3833e84cb18ac05f868107060e0416f89a10f821f243ea86d913a6279c05c82ad0ce240d425a85a7088e221c0fcc1ef224101d605f868103f60e0c1c080750d761afc355892f1226384c0fc8265008e201416f89a10f921b643cc89d313ce02e44838449088e23e425a849309e509962aa88e883f307ec709818703f2201203ac0bf070a0e040f881fb00ea099435286a90bda011c1668b8311a6155446242cd8316242c487855511b909960fd88d71c26062c0c28913100a1ae449781f98aaa011c474407583f202fc136826511ae0b3403a833311ae02fc146831d063621f2199c1fb1c260e0466d854119c901d61c0828d03f6384c46b825b10fa0c742cf807519ee1504682431d87920f1c1c283830a161b1410686150c42382a166c1fb1c26004444a8257063a23a40258f97075a0b3218ec895017e1a04023880505ae14fc75c892f0e7a115437c89e7120d099605f86810d4a1aa418e8265008e0ccc46987f11196178c16f861f0f921b644f3866f11920abc4184333817e1a0429f890f1122200412b833305ae0d8439e86f913ce19bc48182af107d14fe05f868105b2178c30f87c90f961b643a08eb90fd6035c18d83170126218c892887e84cb0c7405f86a90d4a0e141c081f104da004402580bf0d02099429f8921119e223448582d91d7238dc4d0453f8a7e1554469453f8aaa243c448840104ae0b360798cdc84cb02fc34088c51106239412b833305b2178c1b090e70e7907e605f828d04da00441e0806700ca17540fc8265059a185c1a8804a859b0f04008806500ce07ec1c08e1311d24174025820706a232444838e47072a2c52132c1fb04ca235c70988e90316244c35c8555125d09961e0801100ca019c14686170d520d442f641f984da17541e0801100ce07bc03280bf008e14fc35286a9055e11c42da81f91bc2082c16682650bda17ac4648305116917b62f68185030e232a2f6c7f103161fe22f5c9e70fe20c143f74265817e1a0437f87cb21ca099446941f987920eec1c283831c1e08340fc453f808e02fc34088d7100a061416b853f0d72113c49789070b93178c2e4453f91ae0f040088067008e201416b818503f6384c30881ef15fe02fc14683c707760e141c183810d8a244c30a82f108c2188422a8ab9059612a447c85df120e02e42f68493080a18a44e98b1d19f21bd429f86dc8bab0f04008806700ca02fc340828d03f60ba435d86bf0d5632444898e13125e241c2f1855511d2011c40282df030e172605e902e8aa307bc64f44db9c6e0d82267cc03074e301a157c06907060e04066844709fe133a136c26d055e112e13783c9002e414a034c069017e2352173c0bf02da24c2136c2e707020e1415781f107920eec48f826d124e112c2cd89170a3e149c1028d310a8234fa225c3c907760e1426d85f903ae1722136c92907020e1415781f1123e0f241dd854f122e081413642e787020e1415781f107920eec1028929123e0b9c493854f122e09b61bd85350b42181c13688a7062e2342173c381070a0abc0f8891f1252081400a84db122e1544471804708c2112c1368b4111a20b9c865444b87920eec2cd844b125117262d085308b7709b47a1455fa0ca21da28ec0111f3e0132287c01112be17ca061c0c3192913be18b8305112d0abe15780bf078e0eec00884ef0a1e16c4064804d009211a4231912910aa2144249855e8a23212418b884c8a1f13bc42d40e181c20102277c3c90776005c277850f0a22077c0ee85a10e3d144628784ef019208cc15780bf070214442af86490a3a41b2288c3c707760e1400b85050a2212bc6fc81e1051e42ec4f186ca8a1f13bc15780bf070a16c4287871f1bf23a3462785110a8619242afc55f0b1735f40378c168abf004402683a51569150e1c08b7d0a3b2c1c55a4511878e0eec7ea450f9e4a13be15780bf070a00441c084ef0a1e16c42a2837b122a155c2ac89191f3e237a287c4ef10ea245c26d8f7a89df15742a9855f070a00441c0854511c23e7c49042af870a0e0442f82af1236154c2a28922855f0abc49683c907760e142fc84ef14b214c47f38f8889df0abc49684db8bf20e1429a42af90be21d42ab892280430084157447f975e35d222fc025164d084e1a4821288bb137432e44518d5231ea221c68514690ef63048a2286af0a345b0423d803608f219cc01f19d9)) (q (ReplayFast.packedGroup 6 0x34413682e3066608346668869062e2192199c4ef1dfd081e0eb80d103de09b47e041d781a207bc038826d07920eec1a681d70b42081c174833f1819081e1dd807107920d340eb85a100ea02fc06881ef04da0d4c606820706650d360388075017e0d341a983c90776166c06881ef04da0fc4178833318190fc605f838507021b0c6df82de86a7185430b86c2869b0f2403883bb0b3603440f7826d05d2448419fc03716fe0cce5cc80110782019401b8e7f1a9642cc6c041ed83da247a166c385137905b601b8d8081a301c40b680d11256223c1e0801100ce09b448f85a705990b7e48f892703db153c48b416d82da005c1e490fc82db07b40388075017e05b433a82df111d0c767088caa85df01ac66e42df81a201c417483c10022019c136891f059a0b7c037807104da0ba448f82df07820044033838100f6150460242df87820044033838105be150461042df8792005c02d883d042e3b740ab8370859b084c157cd63055b01b4618421380de01ec607416d80ea02fc0b681ed8792005c7b6821682db01c408380710c2e26dc1c283830cea177c27f9086820f223c12b88d080eb24a4038c07500e20b3403a8107120a05b4109892d070a0e040f8892305be0abc03488d50d0206140f684b5055907b605e81ed11260d4c1e48385002e19fc7b685c7042a420c2a7891a83db061416f861103da095c75c85390e7a16fc3e28116855f1ed40b642138d4a084a0b6c075020e2414038828d070a0e0c498816d0d020abc46a833705de24b430a846708c211b4310891111ee200c2ef84bb017a18a43d789e50ce10bbe46a893102da1a0430e82d90d8a116c23488f7100643ac05e81851c690abe03a893102da041c48280710d7e1aec488892d055e0b360238802855f12ec0b68681030e0b7c156c9e7054f02f437a86ff1c121f2c21b85bd022d041e038807504da115c22a844f0892200c496891111ee061c16f810711560b8c1538db9073243ac36287c90db219bc06b8841012e2b1441242a780ea01c422b880308aa24b416f844911ee113c48882130d021aac87582af0f92433442042138f6a01a2083c92d05be244404c80d70dfe1f2c72e90d91b721ed446a407180ea239c1c2838103e2248c146826d04262444200810707022e24038421380ea239c1c2838103e2248c008804b08d6155449641d5919622244398836832b0b4c1f88a3a819b0e0c1c080cd088d059649784bb121d045e16f861e812317bc2f188a880eb02fc1c2838103e20a3413683c9078e0e0c1e080750cce024408b8047032a05940ba850b0d8a06a40d582f108c2188422a85df09a218fc1a68103055a02e4162820b037202fc34082130fee232447582d7066e27c444f89cd03aa0d8412d886e84270a9c1098fbd0fb61be43bd87af0fea0b5c4f342ad80220f0461b817303de019a109c0bf0d02232c463849308861e4c27941658702045c023809100ea02fc1c281f104261ae4227845b0a0a0ab40b282cd119105960c2818102f61f9c3f2830502ca1fba166c0bf0d0207ec5c188d30fe2231c2f18aa30126026444c90c51fe10ab605f8681055a0b3446987f11d4e231a166c31d059a2004182853f05de1fba18ec0bf0d0223d43fa82d90b910bbe166831b041a1fa2166c405066e02fc34082d7017a279c37a86ff0faa38243e59035087243ac2a08920855b240c464853f06360c14437820d1169084e0ca8381022e011c04880750cce02fc1c281f1051a09b41e483c707760e0c1e086c50bda118431084550952177c268863f04260a9c47d88eb1302124c03d8cfe854f17b431580bf0d0212ec465890b0ff20cdc16b89e70dea1b643ea873f059a0d84444825b041a21c2109cd0103f301ec6704195812201d433380bf04da1854362850b0d79045e04880750cce02fc1c2838103e209b41e38011002a07e430a86c500961af40ca8e9f0a12066c5e5811683f30a341c2838103e201d404881fb04da00441e081f90996084c2d385b5110607bc4ac83511bb6019414dc24d04cb0d2c6f042138022012c048826d051a0e141c081f103f2231400883c105de084c1328067181e01bc6b1426585de320c18b889b03aa0c6c435421383f6132c12d825710d6220c64181d703aa3f720fcc011009601c41d483ab020e351407988cf19d605ec12b883b06a22232038c0110702012c1e081f9075a03cc6a88cf700e2405461041f9870235ec6a1807d01e633a2083c3a9075615046c1409181220044136804b017e1aec1c2838103e20a340fd85b5020e376c07986bd03f23fa42978212820f024417482bf020d07e64d8867911c2156c49041179046207c2aa8814820f09b40088107009502461c08047017e1afc35d82e9070a07c4146826d00220f04048806700ca2bfc0f78c9108e207e408b892104ca1ff208bc26d05d202fc35d86bf008e00441e0809115fe0a340338065192211c40fc80750d020a9c4008903097602f408b87d51c120a6c3364117830e1bd43c989d301ae13cc16880930922045c45442a784da0ba405f86bb0d7e011c00883c101222bfc146806700ca3244641847103f201d40f7868104ca1fdc25d82a70f8228ec2a787ed03b21fea153c62b017e1a043ea8e090ce219b4156829b8a8210ea132c0bf0d7e0a341e3818705be26843e486d913a6035c05c80930596) (ReplayFast.packedGroup 6 0x1c40cc837680e301c405d807500d2066635a819880e301a4053824f136e06f40df81bb00e20dd20dfc3c9078e0eec1c283c105860d0c1a38eeb170906f605d806900ea06fc0de83650692198425388f8837f06ec03841bd817606ec053806900ea0dd435a86a30d6223e449784a70e7200440248dc304060b3412881ec817706f405d9074837b01a405381bd094e04f40df86b50c020e0c0dd80bb070a00441458635068627842ef82b906e2370c55941bf8c0203841e3839906ee428434482ed04ce249a0dec0a700ea06f41cc83770d1223cc47a82730a3906f603a810300d106ee05d80a700d201d405481030792005c84e8c428177029c0348075037a06ec47980a9815202ea0ddc0a7037617ca0dec6b5128106ee1e4801705d23a8c7458f62833324ac35181ba82071ad447940bb8c020382053c19d014e2434053819900d202ec08183990d120cd44934103802201a41c283810d620dbc02481f1020502ee03a806901760a2485d86031fee23e205dc069031e06640ba8075037a1a0435186b1115a02ec553892e837b01a403a81bb91e624ac3188a16817723e442188050c02038405d82d11c41029e03486b50732067403a80a70c0217fc2fb88ed11de23d434488f90f6a157442840a780d21ad41cc828d033a01d47fb80a701c223b447c868911ea05a6791851c81c30e0c253842e814f01a435a83c9002e04cc09c81ba80eb01d40fd8011014e01a40708dbb0091038603480a71c7a103c00a80e10161029e0de840f00d200540df8dd5016a029c0b4826b16aa1ad41e48017101e02643f282eb12aa38e4108426b82d2029c2078015037e02d403486b504d625aa0ddce391fc505a603a81fb0c45029e2078015037e02d40de8dd500ea01a40088821014e24340c18495037631fc2068c5915ee2be4037854906d205a45e141bf837e01a435a86b100ea07ec08441bf85ce00540df82eb03323f2c1ba834313e906fe03a81fb0be506ee1c286810d6a1ac445389270bea06540dc81bb037e0b7448b42e7802a3b320dec07503f6143a0ddc1fb002e07741c281bd0bfe14dc2c888a7037621da16ec5ff16650aee0fd851c80eb01d415d86810792005c2dd82e915790aee03482bb064a218215dc06900ea0aec287885484d700441e0806704d60dda15dc689066a2172136c437097e20a203ac06907321ad435883850702151403a836f06ca0424751820505be2acc71f410987020e142a28f7a80eb01a41cc86b50d6201d41c083850a8a0e64081c2df00d20e142ff85310a6a16643268c5d0123386c04880e7a11e2b240378b5881230f2400b83c1208a3d2a03ac381070a01a435a85450d620e0c7bd82df05d217fc29885350c9a1af484a82bb06e101c617485f280d30f1c1dd801104da01c403a804d009201a4340810908d2118c7ea846d01e6039c22b83f10122214c42a885d10a2124c2658855109a21d40c5885919be0d4c12d8595108902460388011009a0124236846310ea024447a855711e10246038801100920134034809110ea03cc23183c707763f54084826d020610ec24980a50aae233a081c09100e2004402480f3009a11b42318069078e0eec7ea8469021209b448788d30926029612e8438812301c40088049009a115c07380f701e611b4234810900d21a0403a826d0d560104048832f05ce0f1c1e084d105ba187c3e08103014a227c22188ac820723ec48983411ef220da052c3230616029445a85471031029670490ed0886210c461882702060292197c07100220124026846908ae01a403a86ab01ce010407b80f308da118c084868104da23b447588f511f2227425d8a3b0f821f54868832f06e10fc603883f108aa215a265c6ab0082218442484430f8228ea22ac07110ea11267d7885887e321d41f8443b80e20044024804d08d221d42ab890a8873062c66f43f180e20044026804908da0d161a2855d1f5e24821a2c9190aae2452173c071002201240268469078e0f0422b84d101e611b4231806907763f54084826d121e240c24981651331064e4908faf123104260388011009201342348071002201240798911021223540c5807110be097403480110092013413683c7077633642318fd501de23dc66f841918a104260388011009209b4175810906e2244403480750d5624c41f8807110be09b41e3801107820d1457f83471126135c420825500b6302a084c91100d201d4355893107e201c40088049078e0eec1e080150326066426b8109104a12bc662406980e20044024807504da01a417382eb01e639a21a9c85d0a9e215c38f8352886f12d425d80cd10a50fc625a84bf097621040668904867f01f453e42bf9aa215046b141db83b60cfa0ebc6c11a95067e0cf8dd8817f007c7d5407580ea02fc494407580ea01c40eb8f7b00ea0e141c0854d057e01c41368011009a388c75484690d950d4e288885e840f22444698873107d075e03885f281a3216c12e88d080eb1474038c07101a201d40eb8207114e0c2c1a6c20d11790cce0f881ec840f075c03a807110ee0c8445341d780e2075c1038332867f0e142db433387920e142af81d90c0e258a103c2e301a207bc13689ac83af01d403883c907760cfc2cd820701a202fc2d0835303ae2afc1068333070a0e0c1448978867f075c06881ef04da082c10381d700ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65603883991bea0f1c03a8b850136040c0ca813d01f201a41c283831fee177c31488d1117a24ac19882f70e5a1f6433884b509760334480419580d2243c356890c8207026c03a807100d20f2400b861d03320e640ca8b191fee1b2409e81410376040c07c809310e2232c4898597066e27843318235116e18a40dc821705ee2eb4397890b0e3a3b142a788a103b62422081c075013606641cc8195163201c430e80691fee1b240df8385070606ec08181ed10ce084631a86bd0bbd07b643e83370282024c16c8069078e0bcc3178b851b5e36ec05687e910da40c472e80bd0f8221bc3ea80cd096a19c2081c0750282024c09e80f9013606641cc8195163201c430e80691fee1b240df83c70b2e27843318235170a18a40dc81030e361cb476281ed06620bda0f6c069112e32cc0ed884b0aba22e2081c2d90fb21f0c72e810311860cdc33884b50976033445a41038e761f64034833106c20bfc0f682111e5612ec081889e842322b405688f883db1e5406684b502ce0cfc27a41bf80d23fdc1cc8071078e235c09e80f9037621a42cb89e10cc62e14457862906760bdc39687d91e5606f625a80cd02bd06ee10f8b0f1c3608ac67141998c3a01c403487b103763fdc34a8308832b01a403a80710bda02a46dd86810332062c463889902fa179c418905f115e050404981950372371c11a859711a1066603480710bda36ec46588a102f6043641b905f01b70bfc45b40c3a066084204dc07500d2180c00a8601012f3b2c0a0407580e201a400a80750bda06ac04b86810136178430085ff0bee180c7dc865316aa1f9440b881d1046203c04c8c5318b614a40ca409b818601c403a85ed03562c640348ff7012e1a041e383850706005404d88130fca209c16b833701b6386c2ef89e10c5204344088b47037a066425a8f2b0fba1f7c3cc874109ea01ec1b04199968e01c440982d707060e040668447100e02e425f8198837b0b5c41383c70782134440c80bd097606664f68cef0f3a384468440db878e0f0430d8e93164612ec40c409b812e01c403a85ed03562c640348b1f070a0e0c04d40c3812e01c403a85ed03562c6403483850706206c58f809b8186177a04bc07100ea17b40d58b1900d20f1c1c28383002a0e640c180971196206c04d81bb1fee177c69586351e46043442a8b4704ba39e204dc81b00e206ac00a8fb916a9025e1cc807100ea06ac2f68069002a025c0df80b101b617dc301809b0f61036e3468b1900d206647fb89e3104e23e406d81bc837f025c1cc807500d20e0c00a8601085e066470f80ae812f0e640388075035617b40348383002a06fc04b842f015e0a247fb81cd9c3e1ec204bc7f11026005405888c7092a025c62c41bf80e2204c03480150c02180c7dc8933118e06f624a8c588137005405a8ccb0d2a40cc47a88231152224424a809b04ae31b20ddc07100d21ec47fb828d1219067e03880690732067c3d883091fed067e1cc807100d2079c22e8ff701e62c620ccc07100d2332c3b887b08307185430b87b080eb03cc03a417780e201a4409881b1046203c40c8695147605dc1cc407580ea005403483c71f2209fc1c2838303061af42ef86010c0602d40c3cb551041060e00a83c700ea043413f806900e20f2400b81830732198471c8f5d042240cc3d84183802a0f1c03a810d00e201a434086ad01de03dc5aa8d571026206c411880f03160b6451d87cb0e823ae4189880d041a202a0bbc69f0f92209c3cc84bb09e9057e46484bb11ad040e12e825b014e32cc43784bb10f9029e1368860814b01a46f0866280eb03cc03a8047074a01c464e88131036202412e818b014a33645a38e1101de314203ac071002e00441e0801501e63274409881b01561af40c584011632337412b806d101a400c2cf40718792005c55d80a700d2004403886b7033e39ac1b94071814e004459f80a700ea01a40bb88ed00e223e40af810306e5057e1b682ed07321a2447a407180e205dc6ea8075102e029c03480110d4619ec1b98ed702be055c0c38a7e82ef00441e08177030625340bb818300d201c40c38015015e068c7d281531be23784215815905120f04008806700d21ce42e78ee2830f0054778418380d2029c03883c9002e004400a80e9015e01246598c11042105de0348601014e01c41e38385070600441c0842f01e6012402582e908c207c41b986b517fa37e416f40c3878e005431a864f021a3272053c069014e1ad41b2836f0d6200440bb8ea304c601341d280c30b3e2a7455a8599153d030e03480a70d6a1adc4868183018505de03480a70d6a01c40bb8820818701d40388817014e0dbc03486b70d460f1c00883c1030e05f43f28807089a134478f80c282ef014c43b40a78792005c81680a7073206ec0bb90a3121905de0bb8011033106ee12789b700d205dc3008ff7125506662328461009505de03a826711e502ee2fb8ff6814f099c03a80690706004447984a10c0210bc22d8e5480e301a400880a70176093c0bb89b700e207340df8c43033101c605d824f02ee26dc03880a700d201d400888ed094e02a433081bf033339ac1ba417780e201a435a86b7121902ee03880a700d201d400883770d021adc35888ed121e42ec30080e10152228404987f914761f2436c80d702ee20dc7358ac480e3029c03480750176) (ReplayFast.packedGroup 6 0x31448388db066e011c05340c5831612ec25e88e91086011c82f886103ce09741b040c3878e0f0474986170c2a0b0c30d8015125e240c0cf84bb20be404482b8b22817702ec05ac0b520fd02ee03480750c9e19541c2838306ae177a05ac0710bda029403a80690cae193c1c28015094e02bc0d58b191c9238b430d86151bea2b9c5928b11074a04ac1d9817700f62c3a052c06900ea193c32a838507060a242ef82b91aae0294215907e814b0f1c1dd8dbb0eed0246317833b0cce430c33881bd106101d60348385070202940fd80750bfe17dc05a4075814a0244146807500d23fdc05d807107320aec3d840bb80d207ec1c283810b621ab429880b58a8a0d12052c091051a01d40388069070a0e040528ff70896213486d83990b6214c42a2844910ad02960388069070a0e042ff85f7014a06fc42640a580d2180c2fb85e1014a024403a818b016a22a4424869505b2187c13487cb1d8621fa05ac0b501760f2400b809120aa01d205dc315101102d616780a500d217dc0488075049e02d482f844b10ba437c4148a3b1c6e05fa05ac09100ea0bfc425826f015b0c4c43340a580e2232c048807500d2029445080970bfe17dc48480b5015a215205ac26f062621c2056c55d121d025e03888cb051a01a41c28383012e177c31a80da814b0244146807500e201a43018ff7014a16c40e68398814b024403486030cc20e141c086ad0a6215140ed4097870a186430a81831216243c1cc85b10a62153c484409180e2234403a8097049e26dc04d839900e202440348eb10c6a22f403a8097049e26dc04d839900e202440348eb10c6a02940c581e70d920c0c17f80ad10410296034824f136e026c1cc80710d92232c45b81e7014a0bfc45089e301260c0c40d8dbb14c21fe2052c071119601a42f68181103636ec17f88a0812f02940348075049e26dc7fb860301360e6404886310e72005405a8097049e26dc04d86cd073102d60348075049e26dc7fb860301360e6403880910c621ce400a80b5034e061a052c0690c620d5433f806900ea093c4db8ff70c06026c1cc80910c621ce400a80a5012e00540c681571dc1029600a80b510422d540ab84fa813701c4034865d0176040a048c07100d237d470d407580e202444688069014a01c40618399012237d406283571c3608d445e807101860e640488df500d2386c04d80750c6a417c4f08eb103523c3c1a782011b9d0336038834d020d031603880c3073202446fa806905fe033406283571c3503360348603114d031617f8069014a0244061839900e2198c31886c9018a034450c88a6818b030c1cc8071012201a403a86630c621b2417f8331013605d4056c8a71b76278c3ff809314c1029603880c3073202446fa80690792005c0dd89b71c3602943018194814b024443b8313114d02460618399013601d403483c9070a005c1c0828d0d5a1a7c04880cd01c207c405280ad042902a60548a3b0c3e179c44e40ad80e201a41e3838300220f0482f81a909ae02a40628199062622a4456889d105e064c44f40a582ea01c403486031b760b8c64c80ad0352355c0ec905f0126079c0f681e10b9e02920f6c1ed117e22e42a788ba83db0c046d2887910da0b5c26d90ea83cf0cdc19888c283c305d412d825710f221b43f48863206207bc65180b90595066643c887d10da20ac437819385b21c82070c623013503360348385019a01a403a8597046a024406183990d3e1ab404d81750792005c0cc8f0f03c2278433182170c522eb4056819303ce084416c891d10ae23bc0f68960815b02b407042118aba153c42c41ed866e1f043e587d50e8219c4053c36104ba029a0f3c8550aba24220ccc06901860e643568385070207c40cc81db921e43e4484419980d232cc1c2838103e201d42cb809101860e6434f86ad013605d403883c70782066431a870d13c2083439c81a909ae17840ed8891124224bc41f82570b4e12fc6b841db80220f041c183c709ae031416c861f0f821f2c3ea874103ce076c75c889483b70b6419b84bb03b619cc47885a71109079e75c888683b712ec39086731076169c4164199833e066445182ff1171067e45482ff117d06662a788a505fe22ea048c0c3073201a43568071070a0e040488199033e06fe0f890be833f01c4466839900d21ab481588d2833301a41c280cd8bfe420a048c28d01860e6404d8069019a193404840cd81860e6406680690792005c0cac9e104290336038886900d2005c2ff86030ca6078c66640c380e201a41e480170d0203343d881031c72030a0b4c3c9002e01a403887b10186040e87d88d0819b1a0403880690bee03347918e250cb90336034868100e2033406881951c72040a066c0690bee26dc7fb80cc820701c412c884c819b01a42fb807103061a0404d817500220334465819f009103362fb8385070626dc2ef86350d0234ac0cc8e39217a3c6c1898daf10cd026e038806901360334081828d1fee05a43d841999e46005c71c85a4832b095c12e9043108d059600881e70091040e038806902063fdc32e4103936e2c0458c8b9106be3c12066c09b00d20e141c180cd05160842066c075027a03e41cc810300e201a41e38b85032a1ab434f88d3117e24bc198862f05ee1cb43ec8671096a05940668902832b06640ca41bb84b621da0ccc717136d)) (q (ReplayFast.packedGroup 6 0x446db40198022006207bc4ed1a1d0386739833881bf037c08d80e081bf037c0838165040a0324119806f17da057c6e180ef01ee42420afc3a7004e3b24879851b0ea61d1c19c410780ea007c1d383cf1602041c35e839d00f600bc67285410aee08c47028d731f2a092c28d87bb03f644ca083c3a7020e0e7403d802f18a2337c6ad8e1119c20a145a3410796021af41ce8103802200bc0d882311c0a3fbc4c240df81be046c06f8103079e0e9c08380c902be25aa06fc0e10206037c1d383cf00f631440afc22502560422086d09b0909040e081811b021a040c0af810682cb0324586415f874e0f3c891874f0dd2045402c8b46821b040c086811b81923942086c3a707aa040c083806f01922f6450a410781921602081c103020e037c11280e1079e01645a3811d0213149c05f4107874e0382081c0df07aa089407083a700f6337c2938c7481c301ec66c40df80f6332206dc3d31b91036688e8f3681a3120c27c8fe31cd9033620c8496818b0edc10a40c388f6137c24c40bd804a368205dc577170102d60088226815b2fa42728bee815704c477940a9826643ba053c577042d0296378907081370f2c5a6409782360e7a04acd49006e302a048c2e303b22c8203ac075012201ec0368ceb006e2f92048c07519ba2b3466c407580d601e403b8c0717563512038d14d1d1d01a600d9100808f0f847f6404380de301200bc4df1a8d00560648d428023025c03a80470732010c0388069002a0044233845b11ea1a2c47c8dc52066114441a888510e614047214011808600447378015012e01d40238399008601c4034801711ea1a2c47c8dc5206611440538835110a02a423940178312010a00ac40f012e011c04a83990086026c052846b01220054419868b11ca0e1c48c4015813601a402180a5012e01d41468017002200546e290331fee180c05685cd1136066c18a80aa815b010c03a845100d240cc6e2840f008e02540528091012e01c41c3865b111602a60798872812301a42ff8090814f011c021806907060e0431882c0814b256404dc0970086119c227846901360b5c16c88008137025c03a80470732010c034809b014a17fc05389190ff623f414081850d160de448e86f51b8a40cc41c888b10ea267448a40a5812e01d4023839900d20e14052868b1bf62462053c5ff0c06228a052c075051a01a47fb80911239026e04b8075051a011c1cc8069070a00441c085f1009207c4052809b0d16153c492860b1149026e03488a901360b8c0498d56814b011c04a8527012e029c2a78903014a2002053c09711fe1ff4052c1851d7d026e04b8075051a011c02180691152240c4008603030a02f47fb80d9125e1bd437b8e091c821ebc06f8421096a20fc248850d0322208c71c831910f1025e03a8071008e010c0b88069070a025c2ff8dfa812f234c7f888cd0aba2e0a048c07500d20e146fd407580e223440348075124e0244023839900e2004400a83810d1624ac7fb82b1057a26dc0f9824f01a206ec5b882de81230e141c085ff0666042203ad0ad0085011e03480430d661abc03a80470c0614ec1c2863305be076429a4047808601a435086b3125601a402186b3008e02440dd80970199024604d80a5008e0cdc04882d9008601a43598681117a029c8678360814f06040bd882120be20f2052c04300d21acc453409b808e010c03486b3012f0bfc4534091808601a435786b3124d01d602180690d6621d448f4047808601a43598096808701c40348043008e0e6404d86ad11a601c402180470732029444c85e905a601a403a864f0caa232c24883c7070a0e0c1e08381051a1a7c2ef88d70c36186474988c902be233c5c580b50c3e0e543e087c9118a1f543cc8463012213cc6ea88af02fa417c418404780e2010c03486810136011c3d888d30c6238ac466902b008601c434080690136011c3d883850c6238ac1c081be808f026c34080468137010c04bc07111a1011e038804300d23c8c0b2404380ea01c403483c9078e0eec1c283830782010c0c1835b136e026c7758047095618047fb85df0f6218d41de8f2309460c3404b893c808f0e141e4807500e2010c0c183c1077601a41ad89b71dd6026c34080170022005402380a70f6240cc033821720be385c6e08b2d040e1a540ea40a780d2005c79184cc808f011c1c283c900ea01c4021818307820eec034835b136e3bac3408383046a029c0b48dc70bee1a742ef8f1b0c6a02b2023c385079201d4038804303060f041dd806906b626dc775809b0d02011c65880a7012e1ec41e0801100d240cc03380950a3e150a04bc385079201d4038804303060f041dd806906b626dc775809b070617dc34e85df1e3618d417f90c7012d029e85e8458808f0e141e4807500e2010c0c183c1077601a41ad89b71dd61a0400b80471e1e3fdc26687b0808f010c1ad89b70896026a021c07500d20e141c183990caa193c05283571fee177c02384a7014e0f1c1e08e930c2a186c24880a900860c5405d842b02562bea021c823101e209c40c82d90bd212ec02140bb915a12ec44f40a991420c5440d40a78302062c40d404780ea37541cc80a500d2186c30a8617008e2284476891311f6243c16787210219011e1cc86170c3602ec0528075092201a40c580c305b202a43e487cb0f321d0427984f70802) (ReplayFast.packedGroup 6 0x3db486a81c485bf009418040418d02093c4db803300de010460c81d3187a30d400f8362808301bc5748681049e26dc0198041003e0b7c5fc8301875a0c0406f42df87d2139423d82de86c70eb406f8e73048d0b7e09883ad05bd010657480410b160c2600e82251a19065e0cb8da283c7089477b4177957e19da020c06f02f900ce02081e31bc208c4702834b182209347568fdf056a00cc30381770782022415241e58bee079214ec93512a6269c849898a84fb04e42838c4d01d60a7414f41e383c60bfc1198cd283c709f40f18040853708cc72f427d808214bc32f8de084a726fc34489c2832f3bdc6d4404180820f8c07ac57704621682020c0f50082065a0face59137d065e39391211c09010607a8f0d0e8608cc1b483630b3a146c020819703ea36c46198d850a8200a4574801f07523d320fac2051c462b9477d41979e1a03d4119859d214a14bc53d913d171e0d8c1b480f3040a37841388f370b9e40e47988133032e25940298a1e80830d8c1b48309040a010207ac2310b3a03d47b6852f0a2903d672f80f514da01cc0fa81d904a507d672f80f514da01cc711825303ea0a6a0ecc265182103d62ce852f1c9a03d413e859d0a5e393415982b50dae387c12681dd001e013c23383cd072a07621eec3b919e50e561ca8380879b094c039404180823cda1cfc39f1b1e13846c84349869219ea136c21f04d903361eb80cc87930f44811428b8aee0a2a0f0c3f303c106461188190830f14140c340ab87ba02aa081c1710205025e011809686f30f2c1bc425b87b6096a01ec03d1ea106961ef81a4844f121c11341f387ae07ca06fc3cf01bd03161e580c4878f0f8c5da418187c606021e0c60319cd07b629681ec82f3008c0bc43bd87c63baa1ddc6131bad0ede1ef8c748197032c0b941e39bc2389c0f1439f89d613946cc439981b633da0d9c1b31fc90e561ad830b14de385c3428a70871304c46a9430b86b60c2a067c40b019d09f653d827c819f033c2234385a2a21f8c7ce42c38586173c76e8de082df00d41d786fc813b02741c2838918ca3402072c16f1c0e2f92020c0e5008242646e7409d813a1e3c683438989d2138467f438589e213b42728d0884fb1b5c13e43839afa13846bf41e59c3e189c0f24381870213842758d5e8703359c2728d5c807f00fc80382ca86e30dc47548ba286f318f44a743758c4a39fa1b2cf0d05790d86008813e8617295c51f830b14dd0a7e0d1829f03550946037813104a1096e00f8b1684af26cc4ae89b51389066e0cd807284a7095c12d82531465095e4fd825714190af61ce82bc83c706c411881e283a3074400c4359826204ac63f431b933e25cc18d899083b307641ac8a490626299a1acc321063628f20ecca0314420c5c50540f7846614bc0ec8e2f04f9027604e80f6823331ac08c8caa8663149c1984125824a0cc2061c3d101850d5e6f4810486a7087c68f434f8862130a1a6c07901b50d160fd8b02857b0af47638b7a86832a7460a433187ae0cc219fc0df0e9e1ba408a433b8b660b2a19bcd792181072e00e83910396103c76d415b850a087c02a86e70e22056c19ac06d17ed056e293815b066701b45e042b19a36301c6af8c6b056232aa198c4070f0e0332197c21f1ded0cae0398d5d1dee357a192c0250a4e0f3c1d686d114e50bbe09682ee864708dc17981c48633089410f8bf0862b04ac18142d7853204ac16b430986122e22186cefb04cd010e0218eb71aa1010e03d8042861301bc5694303844a0b8a177c4e108f60bba180ce7314e5036609c80e9091202240a88d691e32036217fc20504850bde27582de82cb022488a8f191df6059479b42ef8832008c15542e988f604bc5ab42e7823a0b8a13dc13105c506862e285d0814b03a40998bb304fe0b8410481a1204e09ea010c2990bb2008405286e285c7149c05fc3db017d0b7e1e886472152408a16ec3e30272166c2138f8a85b3106414c82d794260282167c077168d0b3663f8cbb0fa6367a160c6eb00b90af603682ee857701b46af8fc319550ac611283db1f850a2e0d882311fc61672144c3e30552182432c84b082df051c0b742858256047462542818a0e459462680eb0856195c54540a982a602a213fc08902663e92136c131065509ae20a841d0f45099e044801884c706148a28cdc84bb10641d483d7209e3dc212cc3ff02bd094608e8bd6848710ac73242278c9e3f52108c2fb011d081e30786131cad07ce2918417071106be1188e051bc206bc7e341f18eb61d4a0f6c573226d079e1008e7e83c308ec33585ae831b0f8c2158c250319076e2828ab683ab020408c80a082c708bc0b141d381922fea0e6c0c917f106fe09c847f1511058e0b18adf0486003c03380630bba054c7db41bd849606ee0ae9168834f04d476b41a58262396a0cfc1c305e606b4053419b89ca35220ccc0330499065611b9168832703245dc4191836202ea0c6cd250317069473a904c8313004477141878cae2a14193418586b20d74039418389060ff408d41818cb2377a0bfc2e1054105f65f980c91a2d05ee60d80c91a95037e1d68f7281b7037c06d80c900de2f8a06dc0df00f6336a018c22901b5004600880308197004406540cf8022033a0bbc01103a505c60088e4a82d30044743416580223eea0afc0111d01046e00883cc820f))) (q (q (ReplayFast.packedGroup 6 0x65c4e18a710272254463b8e3b0729069604280a501aa19a4020868115d206941ad82df043e3bdc0dd82390cfa3db489e86771c860acc05485c7054a0c2a11cc1531726093c5388727005e45a44a88c8f1b9e01220ddc21f1dee0d6c3348681037619f47b6913d0cee390c1598de103cf171c706830a83773d7c0dd8d8f003e087c02a86e30e9228c41188f7d1a6506ee0dd89c314e2063c3df41a5810a029406a86691afa0e0c85b81a50f061f82052c0d50292079c042866900821a0405281350ee62d6c635821b9ff204ac4e140a582920354020808503ce351405283db1aa20f8c65581911a36045437187491ef902965ac83e3092226dc334868107f612342bb815f1a36121c2448677195604744e181390efa127c14c80a50b35084625e87d283cf03540a48d451aba0e0404286690d020cac32381a503c61e2468d878d1bc21a6434b8ff90626324c7138a54837719f486a815d0f9d06361fd803b09ca0fcc334876d0eca344c3d9875f0a7616b41d183b5069d035603d80d5064a0214272866900821a040c680d5010a139433480410d02058c6a3819707a22a6c0cf83570349067e096811f18ce329c7b2845b1e51035604284e50cd2010434080d5031b065c3634177937228c206ac1770082021406a81631a3a06940c68de718be1dac7b283a5048d035602080850cd21a040a480d504323bdc0cb802f01e642340248dbd22c22aaa06ac00b0afa038c04280410d02065c1be83d509ca19a40ba8a9b01aa391c079908d074a119c22d844f12961f445398aaf151a2a4c06b8a9115561d942f384050dfe14f40f585c2832f19f486a81ba831b0eb481040d5805e45443408e4701e642341d280490fa240841008b5d01aa354a0bbc04100ae05f4042857d01c601040aac0c9169600bc8a88681211a388c6de8d43040203568788e7f21aa45a2042c041010a05dc6c180d51a72086c1ad819707c6055464287731eca33041d282e682ab0f6c012812b0bb20a6437386e3050e1cd437882f3065a2d6c3208cc10fa602040a180a11d2a103c1e18a7881ab02140bb8d8317422e7c12780410d02087c0cb815509ba00bc8a880d501e606a40f38e22819b04b473d8de9019905de03d808482ab093c340835b005e454406a850714c903564a88372810b010404281631ac5021602080d5064a021206ac04101aa05246918b6b07c600bc11881b11bc206447f9821100310526064804081ab02140648d6b079e06946f3876b1c8e0e94539408581923532020c041031a0214616806d1abd02160c680410d020a0433482af02ee0cbc16e83cd07b608742bb835b05aa08dc11d823904aa02145ea813509120a2452281551ff228c45388eb513f102161ed8025022a047437386df0dc61c4437880850526067c143408586fa0f6c0f58dcd07e604744b7856f01aa05240428fd681ab2b5456c81750e461b4c37a826b1782035409c80e9126909ae0128299010209ac05042d58cd20d6c340840117aa0a240aa867d146e0b545384289891204d40dc8e991d2e2f0414483c088030d6c10e81150dce1c640fe825e879b01b415743c19ff20e52197c177055e0634197806d03c630aa197c2af031a0b76340806d05b90b7e1978b9085bb2b5c0198bf6855f0a04334818d00821a044db8d4516b200cc1578577079a04d424482df02be05541ff867d006a0f0413380e9085a06dc29a82dc879b016c15843c19a36102c63542df891204d468d8e991d2e0a246358ff902560a644c642af8082063434089b70066346c6a281e31ab90a060c68041055d0636020818d05bd084e3468685065906361408681008213941098669031a0d6c2838321953644f4532418d831a01041ea801d00de0c04601428180820a0416fc06f00f6302a140cae9031a0b7c0bb418d80821a042be80e3006601bc03d8bf082ef01046f140a59f46295202dc507031901061e683db008205dc340824f136e00cc190822500b630b4140912305c61d14095811d0dd6320465e80a501d209fc6c880351e110a06293822507b60e941408f390802320202dc681049e26dc019804102ee0f341908407044a0f8c02d83c0881704d4244829902560a244c643c18cd20f02203c225080e0b8c0958b9d1909101e293822507b60e940f490091e723214200c1fb07e30a642ec870f00050c86340824f136e00cc02083e300b60f340bb8d391a6a2fdc3348321150e0ebc69c8d2f21e24294578432187b60e9414080f318c604344a5812b14aa270c04c8135151a32942538fc306422ac21e6c04102ee0f8c340824f136e00cc69382251afe360c334868100b60f061178a30872b0a6452a417780820f8c340824f136e00cc02d839502ee0f0411283ad05c601bc0958b9d17890f060378bfa82ef007c1ea830109ca05dc0378bfe872b0e540378c18872b1a041f1805b09ca3d840bbc6690d8d016e31b86771c862cd2020c0410d02093c4db803300b634d46cf8d7f0a4e04c411282e314d60ea464090091b21016e0208ae90d02093c4db8033072a0f04334805b1a6608943408527045e289c0bb8a3080b70fcc334801f08f613840f181a50c8e2fdc3c487810f0a1ecc3c6875f0e92131c02d86970b5e15542a7838c87830e540208681049e26dc0198da303c634e21cac04115d21a0412789b7006635f41848d2686c7) (ReplayFast.packedGroup 6 0xf4c4db816322a2388c6a68185040215b42a08ca71cfe06547fd41638456063468b40c38c320e82055c0751a8a08ac061802f07a60fa46a3847b0c92137c05582831bce319c3b58e9f074a100a061c06f181211ec32484df0506030c72983a507563a7c01a8042829300dc15e8163028e05dc01b83d9003e08ac0378149179e047402a86e30e9242220a4c3ad045600dc07389b70a3e052405f80d90256394a0bbc14700e6058c284849107b200dc603822b03760aec635877d02ed06ee1158f0d1aa20164635812b034b147c1d480be82c7051c04c8163006e0eb403780c39812192409880c282c70f6401b837d1aba301c23d8131003e08ac02a86e90ec6358a0a3c163028e1c2a0c2c1350912054c0a88ee322d1051e03d81630132051c6c28185182a01d428483e1034a42347508d830ada42346bd837f16f2360c017915116ea388c2a082011b7a39fc54b916913aa08dc25c8728834b349c111818d8a4205220c2c0571bc6058e03d816282ef459421580eb1c061ac423881a306ce438a0b5c9af135612ec4e141638d82058c01b82bc82c73c340a3803713de01b456b8adb1842088c28f83a9017e04740958bd501b22f020a3c14702c61c2a03ec07d16cd058e01b8c0d028f01ec0b18037028e010c03682231856147c1d483b682c7051c1f080991afa35ec23d83ed1af60dfc2c38d8282930dec5b44147828e00dc1b24147a11a378a09bc7671aed030e6bb8ec10185048635e9014804304ac01040e580da30aa06ac013019d026604c80d500de025206ac07b013102a679f8715085d02666af8d7f006e01b4616408587be0c2201dc0850076010404c8d0100ee357a04cc0790082021401d81f8810b00ec042809900d60324616409980f20216020803b1a0201bc0648be8807702a404283e301aa13a401d80410d02058c33480e506ee0614090813700d6026209bc68114e219f47b68637043502660938681030a0ddc2448c07028e02647b6863721aa25c438040998d020ddc4cb8137094a27a46358a6d14c611ac4f18099127d051e534867d21aa0d548b4412187c61a044dc8a7081eb146c1c840e58076010406a8085015203940b180f51dda08641f9866909d20f6c00f80550dbe1d7c89c82cf195503d60b1866907c61a044dc8377030a29c204cc0991481039605480d5007601dc6a240a9819200ec06a808500820524334835d09d21a0419080e5045e0f8c4dc81770152050c0a38e991dbe08944e18bf7094a03d2072c1490cd21a0477680e502d608bc1f189b912ae129488f408581aa13a402086810a1a0484042416380ee358a090c12101aa00ec1ae80410d02143427481631b46078c69c806b1eb630c2090c0d500760104340850d024213a43408d451b060d7c0b1c6690641052603580c918610486064834081ab00ec02086811a0a19a406a83e3024233741bb826314e219f47b686371c860acc1858de117510486020803b0d02341433480d5045e0f8c58d8b1902ee08946678ff3091a03d42978f5b032214b41ff8651087e177a06ac6810a1a027406a8d04807701ec01d40a993ae0cdc53840a584321682042c377030a299201dc04107aa029409080c9010a01e406d803b075a29ca01dc3fb007619a41f484e5015104860528041019201e466c40a98eca0634689875f046e14ec3e784c9074502960548041014a01e41ce80db0cd20f8c340806f045e05dc1128b3917b902a627280410d02143405480d58cd22a6c1908f6d1c8629741828a988153010405480c9010902a602080a580f22d0a042c07919c9010634081750082021405280a9172e35fc0a48d5f01aa04d424481530ee62d6c0a88c8105e63fe41ed801f06b6087c0958995050e1c9c1a1837308ea0bb414c82eb04a607d414e84a1135d035665e8d5f07c60f6c00f835b043e047402a86e70dbe1b8c38c8dcd0e92064469a80d51efa364206ac3fb0f7e3e0c0af8143046e11e4730825f068a3202054c0a5008202a409a870481530294042804100f60f541f180d5003e03246578191067e347a052c0850082048457480a51afe367c00f813102c6357c10f80550dce1cd413682f3015232048b38afc814b01040428121034a029406481ba814b01ec0a980a50f7e058c6aa9045074e0f0c8108f8718dd06ee03d8d66834b01ec06a4121810a01040d28d7f1b3e32f43998d9f0242191c1eb801f02c615dc6af835b043e015437386e50e321cd46f3826d065a126c1798291081e106464080eb1326085c11b8ecf16050696042804100f603540d281d30376058c6b341d382c632ba0ddc64709d6263c6f3876b075a091a0d2c1631ae105fe0e98d1e81ab03246a440a5819235c2042c681010a19a405280d5034a08e40dd835b07c60f6c65a811d0322079c69389c314e204e40bf8c76847306941f18085014a19a4020868102a62d6c10f8177041a45a20bfc29902fe29520ddc1bb034a0f8c04280a501aa19a40208681003e087c0bb81910472079e33e8f6d227a19dc72182b303cd08e61ad83f30cd21a045388239050a254475a8b028473087c02a86e70f6625441278eb506e627e41768255155e155c2d7421b9c860acc18590050b3506ee0d2808501aa19a40208681037604d43b98b5b043631da0ddc0d5196a06941f18085014a093c33480410d020d6c08e81911a4e)) (q (ReplayFast.packedGroup 6 0x3d1c0ff856681eb000403780171f6a303c1d383cf2032094407a86e10e8e041419c816517e103d60498541074e1d4c3d08ee51f5a009c71181fb1b7a12dc2b389470a462a8a060c0171f6a303400b8fb5000203947ff804301e601bc03985031bc6133c06081570346044404540c1800201bc00b8fb5099e0302072c07b00010306037808b023a2f3a045c22b017d000600b8001018201cc28180e509220f8c2418d8d0cae2ff420781c90efa006c1f18d4507b615dc0c8808a81cb35146ae8fff1aa2007c1ef8fb50067358c603803314590306000801701820444072848317fa054a072c0c102ba005a060c001002e3ed40608e9b1f6a3634207821f158e378c07a81868183005c0608fff1f6a02bc6f140c1843e005c04980011f6a043c6f18ae91ffe3ed425a837d003e002c02a86df0ea20ab40b980e508fa0304392417387ee0fbc61040c18ade15c403680c1184105767af901906b1054e08e812b19864064643410f9c3a406419940bf8a3e02fa000c0171ffe043c6b08d631aa235141158000821f005c7da9077002e3ed47ff821f055a01b461080011829025e6a68c731ae2025c6ac410789be0ba204bc4df08f6353a045cf751a36146c01040179e1a005a031c131023a32da019c51b0a4e06bc68d4017802e3c1c019401780660264285857d01c61d0c045807b1a8635240a48d4d169615041ea8de3005e018c0a1815302ba05646538481002e319c3db8219130635cc8a88e7e802f350c6a68541169640346de911d152e2e7400b408b811601ec0a4857d01c6061c852851b0a160f8c32b81c922ca0f3c1be80f302ea0ce43a687450e9e1d2436a87510dd21da404b810f1aaa31a40838ca8821f15044bb84b71f5a3be4554894705b6279c71989a0820f45ac034856b0149025e63985d90322348a045c07b0292142c3a180f30116025c6aa8c691aa6137c20c82e8812f05241e7857d01c61d0c037809716ba359c20691611ad6302401780630286054c0ac813f195a06ac3e981771d11018e031823703ee2a5c4ea84bf097a16bc7488fac812f0f3c2be80e3020e043c5b18c6f18162bf404b802f044a0d4c6578e0522a206c40c4410f9ab6137c22f854118be05cc54b410798e6356c6b8408b8016007c03d814906fa142c07981750126022c6aa8b511aa635641c484df08f612cc4a281070555022e00f8149079e142c037810f01162d8c6b88c0b0a8240340fd87bb0206149c68f410f80de007c1e78b5d22c2302480681fb0f76149c0818d1c8117007c07984df026211ec155840f20fe043c04581858a82117c54b8bf102e707dc702410f981e040c1818d22820f035c2b78571082e026e2088f6a811740346de8d6c8067026404580731b0a0f6c00f8ba5174e36ac6c28d971b620ea42a080bd1a7600cc017819722a2388c0fd8dbd04021eec5558e7f0a3627540328f670982041c0e780cf151d022e285808b07c6195c0e49165150a15f404d8d452036360c6bd85db064e15046f190a5137600bc0c881bd157e349c33f81fd04ee06144f9409b8a160f8c32b81c922ca043c6a881190752026c10c911e821f142c1f186570392459454280f3050a087c04d83a5154a0c9c087851b005e0e442c2840f095211dc1e18b8f04c2019a087c3a90085026e32b83e31c2a026c05f408b8a1603cc045810f02e505de10c8d7282e72ba409f81731a8a35fc65a8c77043e3bf43e94173827e13ec0d1814302e635446ae8cab18d60ea404b4173843e0b340b98d91145631f20b9c01f00aa1b8c3a483a91efa2bf405f816518c5043e045810f1abe35fc6c88d9f1902087c65f410f8116142c079857d021e351480d8d831af6087c2a08de302a600bc82281a900c60f0c1b681f7145208348378b791dc5043e1ac850b01e602bc0a9802f208a06a40319167021e35446ae8c6b08f6097457e864104321772087c3590786087c12d80bf081e146c1ee8f670d62083423880d5021d02be05780431ac635746038e530752051e7b88f53216102be10f804300da30ac65f8bc081172ba4285874301e6051c057808b1abe35fc6d48d9f197a1ccc08f801f06fa36445ca821f00aa1b7c3a887250ade15c4060c3a90e123eb412d80c1077502be5828b7917262d6483f8e2d023e103c1d2821f04b5022e0a3850b01e63d7c0578173201a391c0178dbd02d206140d4815d02b23dbc88e90bd0c421894230820b016605dc0f7808b157e3ea417e8cc6830b0db40c7806500c60ee40f78191041505de0178169201a142c07981a902ba05647b7911d217a1884312820b0166264c0f7808b0a32019c2ef864d07b905ce7af8ae91bc605cc02180c7180e052c65541739ebe010c0638d63180e0ea401490b11e9e1d6468d86ef228e3812063c06d043e0ea405f82e30a360a2c5fb40af8a1603cc5d781a303561f5c1b38efb1e6e3a7c6de83a5015e3a2488e817303de019c1dc83c5018e360c6bd85411375031e06382191935031e12d80bf081e146c05b90dd0b3502be16280c70416074405741658a360a2a0a3c50b0266051c30d8617172604c40b58b96828f2ec404481330a1603cc0b287d71f4903c609a8153030a03c40d14099828e02640eb41638a3e160a0a4c3ab075a350a055c27f1f4a004c0654099828e02640a480751bc642346f180ab1a8a350c1bf802f1696) (ReplayFast.packedGroup 6 0x31dc05f82f10532276c4ef830513b102560468d27043a0104041802d000216e40fe83e30a12195c0e48cb51f6a06f408e83e30a12195c0e48d7b1b0615043408d270afa12440ba80f322ca31dc14c8095014a02fc0558dbd1276291c5288989140a13dc2ca87970f2a292c3e287370f22149408b864b149e18a42e0862b0c5a1a942309079083e296a05fc2a9217a0a8417085c71bfd02ae4ee895b0a8a07dc2eb90791d65001e240837f003a04543e989fd06221b9c36f86e3029a0bd42b787110daa1d4437880071f5a101416b40a5821a01446de8a42812b1a042be83a5021a01446de8a4714a2281427b85950f2a292c3c8855b0a4a293c32586a50c56294a046c07b0082020c0de8fb5005a0004146808d16be3e0c1fd82490b72057c55c85090cae121c1b6867f1da502360168041000216e4041821f07c6142432b81c9003e0f6c0de802f1f6a0a340799165050a01543718749011a0e941c58e15081e0f0c243907f03b6019c74a867f0492063c1ba86c4811b0f6c00f81c922ca0a1402a86e30e92025436f875101e63ed402881fb1b7a02346978b2b194a318c2a08fad14ee084469a408d803e0f6c0e4828500aa1b8c37886e70e220b8c00f808d05320b5c1c38002810701ec0418dea8123142407481391c02068c1b3836d0155020e01680010b6a16e432b91650a120f8c0e483db003e056a016c07b000200b434085b8805b2ba4000828d01e601040488d8516f235f42858deb005e423405f8d851b0635ec2a0837f1f6a35fc2858b7716e603cc693821d003a07f40528c771cf61b9c36f86e90e221ecc36a875121ee07ac04181e10ade001c1d280511b7a39ec37186f10dce1c4400e810d05320b5c5238a050926165c52840078a82159c2b28fad1dca179421a8007005a170c0e182970e5502966c18d7b0a823ed46bf8d850a1603cc0498f65160633f41d28dbd196a045437386df0daa37343a885670aca3eb477285e5154600144a184bd20c50246048908d014902fe8a88e23040202be73f8ea50346040c0d88360814b0244017804115d2029471181fb0402087c05740bd8b8a174c217907e815f391c1d2802f22a200042dc850b003e03cc14680af229e02fc57e8d8f172602f205fce47074a00bc8a880010b72142c079828d18fa2bd405ec5411cfe1eec6ce81a90a361ad41188b28815f391c1d2850b01e633f47af825b081e41fc08140a5800216e40488ae9043e02bc05280bd017e2cac57e8c62817f149c0218a6b18f902f6057850b003e03cc7b28b0319fa0e940fd8f5f00aa096c37386df081e1b543a881091a5e15047d6856708622892057cda31a7207a413d40a59b1e010c69940959a723df46ca409180823c34574821f012201b46158c210752381411881b103b2077c28d83b681230cd40368c311842010e1d480bc808316d40004017823e0b8a000c043002e00047ff80408087005c00086810082029402183e3012a0642021c001015e005c04880411f6a02fc0218de300de30242758501030902be00b800100823ed40488d4507b6007c0198d50814b005c00080411f6a024405280af1bc6010c00b8fb5074e0f8c6928e5300de04ac5f8831905c502fe0378c0e815f005c0008041014a3ed40488de3008601bc5f88c0f181213ac22f40a5802e00040208fb50122351468d8d51180e271c6b1409180f6005c04883e3000201047da868106b6378c04a806d17aa04741ed821f003e015437386e30e6a1bc40c88bf71a4a0ccc14c8081065a3fd4050409589fa055c74b82f9034d024603d8017000201047da8de3008601b40578fb51856005c80c8bd5023e031a038c3ab1825005e03881d700e20294048801700de268c0008c031f6a02540aa8d4c814b005c000801f045642243a684d90a3e11ba048c0710122005c000868100de300c7da80950336322c68b837b0a422a542838d47033e2faa048c0711756005c000806f17e208a41d680bf1bca190c0958c09173a2eea038c07b002f000400b80711ac219146b08d4507b231ac11580c080e3000400b8d450d023c346a8807104fa2e72038cd610456007c6ae813120b642e200bc06d002e05b461740178002191411083e100da1a0400b8fff00e2024405280dd006e1efc63b8cb5173635fa06ec645182a2f04060c06901821b9a048c507075e2f1c8b28c4d16a6024464c8cb303c901c61d780f300021a043308a2f046a3cec3de401780021914110835b07c201b434080dd002e01c414280e518ee08f46c140e59756007c8358c2080e3141c0798489026a05447d3802b185a2f0409589c1132a172c1a4844702d5005e28380010d02005c09c805922ca31342158fb51cfa2db45ea811d12f6265411a82e100e1037600086810cc203941ac80dd1ebd03963228a6f1382067454c80e51f6a30540d28c2081cb0e7c0d2838281bb406467e8c2d182a3bdc61540c189b2058a052c507075e03cc0008681026a0a7c773805080571404079815722a9005e07982a28003000478380171f6a378c0008fff00860e9c07380c10afa038c01583e31b1a195c0c083e5084a3ea4052402b802e3ed4000806f01ca30240608c0f1bc6007c7ff8043074e03cc25a81750a8203d472984191ee22bf4096874d0e8a1d2c36a87510de63b947d68005005600b404f80a105a2037437d82a70e26)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc0bd40318062024403a8031075a0eca048c1c7000100c603d8030806f050c7308b46806301bc4db8031006e0ebc3dc809081870fec09040919672300a01bc03100de005403c80c1000203241028e23004e3074000806f019200dc2898bbc806f0f4c87987530dc20242018c0310192000403a4031806201bc78684ac806301bc0be801500f2030400080c9063e307400083ab01920f9c11483d30ada011c2a080310f4e1ea426c81110ec21dbc3b6903f0b523be401b8689183d005600a8c12818333640648be0817f04d47898664813316d404c40a1a1162fca010c5d90dc61bc436f87510dce1c440958299044a007401082d70142154c1cd40b980020af2058c3a502c102b62998fbf1ed1025e056809709e230fa057c5070272380c21580eb0162068c7e98013068e032a055c4df09d630fa052cde11c0a057c1a58f8e813f15ec6c3903904e9014602882f9165a004c27e815709aa04d424181511f1a08fc6e782cb06d24322045c22f06de16c42858df504f208fc1208dcf01163c440d4409b87c6025204bc4e7015902562d886570065022e15a82b70a1618940454091845601a2046cf2522263ab2045c5b106d5018e03c8bec80a3055c74b404180f22f7201cc61b018500de1d58976806300741148123006100ce2bb8f20805b059c016820d0a2d00460d88de105f60044047911d1fbd00b62458b4e800f006c0104001806e00b401c8d4306fe03cc6a280331f6a01046c58d4d1a922d2c0178001051a16e40a4850b0a820144633812b00c6351c0788ca7090202042bb80071bc208c402482f31f2a07ec080851b0f49001e01680371a8a0f54000828d0066010401c81490b72142c0288c67169600bc7da8d491a9a362c6a1837f0a82018c6a380f1194e2d245a28d1713063594003406398ce04ac00d83d516922d142be8d77020e12cc3b3876d0836104c2b785710dc21b5436e85d900aa1e7c68b82190a5645440d88f151f3901461ea8fb51a922d2c67e8103173a018c68b8d4700a2041201bc037007342340194037800216e40168037029200cc7da9127079e0104146801f0116195c8b280390122000401980410b72195c28583e3039204ac079802f009208040fd801f0d020f3c0de857703623784118809500323e3c7ca80b900fe350428d840f06721d343a587490daa1bcc3b485690142027c0468402812303cc0178049040207ec8a88aed18d231cc2a08e7f0f763a54118851b165100e602080010b72195c8b2850b07c6072401680331f6a024409580390606347a01cc02d000216e428580410cae0f8c0e49165012204ac248801f01e600cc7da8315166234646918ca10a82120404081bd0071024662f8c47023a0c0a045c0010b72142c079802d006e05240208033005e0a340459151009208046de809116ba02ba048c0f3005e012410091510016007c2858fb502ea04c4048809701362d8c6378e7f1c223a940d88011195d026e1e7837d08f6137c2598207055638a42b78571082e104463486dd0a821bd406b8942812300bc024820119fa040c16480948117010400580010b72142c079802d006e05240198fb500ae022c0488c5f1a3a05fc6ad8d188123020c18a840c8117007c1e7837d1f6a015c0ba8093160607ec6de808b165e34740bf8d191a461504098847b09be12cc4a187bb055615bc2b880d70a46026a045c01f079e020c8b08af2810704c418140518dc204da01bc033211a00b46a880f3003e0f6c020803316b200bc000828d0b720afc28583a9006e357432b80f122ca04641818d1b0aee08c40248f9503f6146c3dd4037805a01040198b59005e000414681310606346c70281b122a2040c7718c6b00220c72015c48900560962019cde3006e00b4019806f075a01440eb81b10aee08c47028fc904ca06641c2405181ce0004146851f0456022c1db812b023a302472980d9179d00ce0168037003e0f6c028803303ad01460288b5900020a3428f822b01160edc095811d1aba31ac06c8caa806706c42bb823100663f241c280351aa101461d48f0d1aa100de01b802d00a200042dc806f075a2fc418c82e3025604747298bcf20320242028c037005a0eb40378bf118120c6413d4037800216e401b8509005a01442da83e30cae0fe40e4818b056101460168d1b044a00dc6a883a905c604ac5ce8c6a806f00b468d8d5d0a4e089453583b718d60ea48048d50805b01ec01b80511f6a35fc5bc8083211a00bc0d8801901aa06f48a8802d00020a342dc8e230b6a1424100911d0462378473f80111b82087c4e54095805e45440d881bd0aee08c461b8f4a811b28ec1698e3313a500de016808300a200dc1f18001037a15dc1188de11f2a16e42c885091f1e087c8b38e1480a3020c01681b100020a342dc85090b6a0f8c2bb82311c0a195c7ca8fc904ca0934297852d1d5a0b1c15a8ed1051e3e7201cc08d007201440524039800200bc2da83e30b72195c284828d1c4607ec6de87bb0a3600e2028c0f302ea01446de899b150229dc54183170216297c0c789d0807315e47c980950d8a0db47e0818f190600e204ac4610c422d92046c5090d5619fc0d482270286103c842408380f602340208083037a3ed40168001051a349c5bc80951f060fec3df82490b72057c0ac8e7f0a12195c0fe84871f1e3a2433f8e010d8a) (ReplayFast.packedGroup 6 0x3652063c00b1b21030e0058c7c8183002c69740bd8016363a055c00b1aa102860058b88812f002c6934095801634d2046c00b1a35022e0058d3a8107002c667407d801634ca03dc00b18c501e60058d3880eb002c59e407180162f02037c00b1861018e0058be480b7002c616405380162fda028c00b185501160058ad68083002c610403f801630ba019c00b186500c675d808c804337cc26840158a4e07f46fb838e801b002c0008cdc8017002c00680c900f2000403d8ce4801b002c0378063001601bc0068c39000200540108b3917fd00860378c1d1ffe402461e8bc908f6137c0968330802b0004005806f0062003461c8c1d075a309c1f38015040a08cc71180dd1d92311428d80e107910056005806f0062309c1f38001001a30e460e83ad003e2b8c5ff80df0e921da41e48c450b6200cc045400d80de002c031800b0002003459c806f183a007c1ea8bff002a31141808fff18790036000803107c601bc0058c1d075a007c571857d01c6008410282330486388c3e88bc9001a003c7648d9b03da07742978e5f05223b442c8858d02360ffc27e8b2d095201f45ed402180de002c60e83ad17fe2e7418a8bc8802b000404d80308017002c0648001006215f407180c300160324000834c801701ec010800b002a00fc1ce8021002a002c01f8b39069900fe1d683d500de00c400080f3040a08cc59c804901ba009c764851b06721d143a487510ed243cc4bb8c2309d630a200ac06f014200c4005806f180608cc1028021182e0fac780816f1c4603741d28015004e039460f400b8042002c7ff8041007e01e406a4041801601bc60180d90141002e01083d50082007c03c80db008a01440298021008201e406d804500a2024c0798001075a00c4005837d00de07345608bf517f6150426f8d7708f612cc3b387650ae215bc3c187030e8e1d4475e81f321e608bc20784110f46009c0028f290dee1f8c5e680d71b7a047c4c78937061e0402028c3ad003e0f54037901900a2037c3a786e9010604545eb405180020eb41f5806f039a2b0c5e6813108fa00cc17b8c00808b01e406d8001003e0f54022805100a70eb406f87490ed225dc000806f006208bc02980ab0b62022a029c0df0e9a1b54293800100de00c46118c35096e0c040fd80dd1875014603781cd17ea064c6ad8bfa808b01e406d80f30a0202f400083ad003e0fac0378033008a037c3a4876900a2308c1e48c2880a30f5400f80df0e9a1b542938f4f096e009c6b2404580de07340c990211801010601083eb00de00c45678acb182e300c0be801506fe15041d58079018203cc0208bbd008a306426f8d7708f612cc3b687650ae215bc36a875121e60e5c117802708661f8c0fd8dbd096e14943d1875d0dee1dd406b8423126e014c5ab404580de2b441ea83eb02620414370876700660f2460f4041875601bc1ea8045183201046bb404587560fac0378ad107aa00cc60f83c900831d9c37085d880670114018402180de008401983af00822ce403c8bde80833c040004033806600841a683ad00de00c42be80e3000203cc283820504660124121800f004e3b247ce81dd0a360ae41b480f706723e140d4858d0e8a04d40a182151b9a1d4417990f3177e2c4c5e94033804201bc6018b39006200840378c0304660814568857d01c6005403c80c101e6141c1218e23177a003c0138ec91b3643cc7c28e5f03521d4c09a858d02861c0c5e8821505e62c4a010c3eb004200cc01f839d1ffe0eb401883e307aa01bc04a809708061d9c3a39123008100fe1d7800101e600fa019c07901b600cc010807901b60004018805b075a01bc2be80e300a21de4181807901b60004018805b00de15f407180510ef212d41d6801f07aa0fac5618bf5179a064c2a0808100e21d343a2874b0e9e1ecc6e687510de61ba41cb8055086201d420781d50e0e0c1c14a80fb1dea053c1da833d0b5501c600080310afa038c028822f0aee06041f183391d7a146c20780c70b4500860378c0302fa00847ff83af00e2028603c80c080e301bc60c8ad10062141c02d80cb1e7202840868c1f044a00ec272826f14050086037817d00620f8c1ea83eb002a01c42a080790182141c02d8bbd044a00842ec840f0dbe1b8480f87510ece2f441cb89770862084403a8c1881ab01bc5f38bdd01aa2fa2072d0f30eaa0f22061c3af018502ee1178f8d04d202ea06ec5b1202d022e000850b06de37d4065903f0d9a00c42be80e3045e022c80b82791cea080c1208efb05963dbc85e813f1d3e118484b40d5879e0eb406a40d981e60ebc01fcf392016080c1048035075e00e4018857d01c615dc1178f8d04d2090401f87c71ece1114056916e81970004018857d01c6032a06aca111aed032e2d8832706de1b34727827680670ffc283800101e600c41f18577045e057c24480c5001e388c01981a1093a41fa019c03102be1224000822f018a06dc24385770a0e03cc1f1857d01c60ef4785803320f209a40e24045845e00c42be80e30002058407985b10d9a405c022905880fb103c03e40c780ea19447f1843d1e9101f64fb8aad03a901d601883e3000202542be80e300a208bc2bb850101e644142388fe31c8a003c7114031806201d45d580c7049e000403e40c780f201d45d580c7075a2ad2063c0310002338a03ac07b0062)) (q (ReplayFast.packedGroup 6 0xc102802502de00ac001818b012200c401280ad040a3c0412789b7026202c40c4809e816303ac0998f290b9e185430b903f08b63d1412b8176815b045c6da818501d50096018818b049e26dc001822d036201ac087816d004a2d1a018c18b040a000c01880ad02de00aa056c003210100c60c5824f136e04bc0c5822d01f206c410280c50b9e06a47a583c5077e00c2048c18b00f6024480480ad00d6066404140ad80f6062c048824f136e01ac0b6812e81230bfc5ce407b8006015c03d8f0d12d501ee001802b8242030c0c58003075229d44e38753005601ea045c4e9028901b600d812d1efd00f61ef856d04561622005c1811f51000e036800b007a26dc005806b01e2002c09a80031ffe0e6401481990e120ea4041875300571d1c8b983388007002c09a83db06fa05440018b4707ea3f0c2b6822502c600ac04140038126002c0c7813507b6022c0158083020a1b9c3888003033100ae005813500ae2ce41cc83ff005200ac05280e48117024c0c7816304562dba001c22f0aee0544049818f026a05b41d781970106089414c808b07c6026c07383630cd2281c0018f990551022e0418299012603940a0841912da3c0c4ba408180d6020a01ec06b02fd00e603580e48007146c0568fa3000628142ac8a008017002c08480f300020204005811d011605341d78fff1e72402c79d8209045e15dc7c6819d042a09a401e8f6d007600e47db8cf5026d022e0058093010204ac0458097044a0a6400083930a82024485883a51e7204346de822f1409024600585410726089414c812b07ee02043a987570dc21cc43d985d907622ba4283809b045e15dc09b81a50a9616a41098a1c8117047400080f307ee093c4db8233167244641028f011b86053406e83a5001e3b246cd8541216204dc0ee851b1cbe1d4c3ab82910b1a1cc43d986d51a7a16bc2b182f30d161a0c19440818102022c000856d0f56146c8b881b68117002c0a7408180160422015c709075207c2005c001049e26dc048805701e600ac005808b1e720e941d78ab5016202041198dc31d92146c19c87450ea242c405e80a101b2366c58540b1874a0c52045c091001600ac0e381fb0196081412789b701b6059c03e80bb06de09cc045803b0162384205dc07d01b603cc12789b701262c2c1d28161012a114c26e813f035500e612789b7075e00d479c80391e25002e0e3805700162ad458383a516723ce40b3805d83f6032a005c0f3049e26dc00583af006a3ce48058f3b00720824789803d0339002e0158093001603cc05d830300ba020411982051b86003c7648f9d0b260da472f40bb874a3ce478081fb01962caa02ec02b0126002c079824f136e0fdc1ed801b00ae0c0c0408233040a370c3e8800f004e3b240f68f9d0a3614bc15c8369071a123c72f82750e8a163411b86eb023601741ff81430a023b62040c07d028e0302015c057017e0e941d78ab50056015c05f83a5156a0f8c0958303075e03cc0408def017e0ebc02b83a5156a04ac18183e30102141c07983f707b6006c04980bb0466370c86b81dd004e146c2978e2f071a3b6413a8745028608dc16040bb87c604ac18183db0182036c01487090ea61b84381874700d23e8475e8219012a15dc068408186fa006c10280c101b600a438480810ea61b3c0d680ba817f141c07981c71e723c048058f3b1c5a07ec05f80cb02ce0f8c05d40bf849e26dc05f40cb87b6032a048c3db003601b44db800101ee141c0958091074a3ce478081fb00f2032e293822507e102460b980f301220f6c181807904662ce41028dc30196366c7648ed904ea146c0a182370dda0e3207bc09103661374285850101f603dc083812d05de11ec1d28331037506ce0d980fb15fa29ac1d2852703773c0403c41b3812615dc079822500f209c469e8ed9188206aa0d7c2290a4206bc02a40af837e02ba075c13301d611fc0e08f2d1e51062e00081b2812302440c541b78a3e148404b41b58912046a0d9c057057906be6e5804681ff01d405089c7023903f66e680fd01fd04be102822d0362027c012c20f1fde0c32011c12f004500560128014833b2c240ce41a98462369a0d3c4b5007506960da8fbe834705a40d9402380460b620bcc41902f1068672186770c7212a20cfc3df19a903fe3758dcd00ba0c8c07f419d8aee08bc87a8fbf1ea9066e0058104833304d44e38398806308b4018409f836208b47f7809f048208fc19d409f836208b404f41978f7a378417c801080430084269400b80160d620cac00b04c5064e00582be8323002c776418f80163b7a0c6c00b1a21062e0058dac8313002c582418580162e4a0bfc00b1a0905f60058b3682f7002c59d417780162e9a0b9c00b174105b60058b1a82d7002c56d4167801634da0b2c00b1b25058e0058d0282bb002c6a2415b8016358a0acc00b1ab905560058b5882a7002c6cf4151801634020a7c00b1b0105360058d7a8293002c6be4139801635fa09bc00b1b0904d60058cea8247002c60a4121801631da08ec00b16f104660058c84822f002c63f410f8016315a085c00b18d504260058d82820f002c6d440fb8016368a07bc00b1b6103d60058d5e81e3002c66e40e78016341a072c00b19fd038e0058cb481c3002c5ea40df8016330206dc00b194903660058cb881ab002c65540cb8016) (ReplayFast.packedGroup 6 0x4e0048111004e00140648001005e004c014816d026a087c08781030106403c1714013800a03240008bab0039002601281b9004e087c00d801f002600140648001031e0f6c02a86e30e921bc43738711005a005c0048299004610647b88987217a15844d44009804e004c00280c900020022016c00500362eac2bb8025004e087c00f8013019200040c783db00aa1b7c6e686e70e6a0f8c10f8005019200040c7802f00ee043c14c802d0c82195c0ca832c805b1eb425881b500ca11e401b4025800a006c5d58027043e004c0648001031e00bc35e80771632043c041857703623784702823100320d2c4ba801108320de47f180170f5a057a00dc0050192000400e80268027009c00280c90002007400d8017004e087c574801f004a015407780b7010e1f347e6801300fe1b7c6e6807701de00145d5802f019200040b68b4702063d6404182f3014e092c1248a1b009e0e94181401b800a2eac7e6807f00261f340178169010e032400080b5005205b40a88b4702060f6c24080830322045436f86e31b9a1d2408082f3014e092c1248ee301da02dc50d801b009d00a603b8027800a03240068029021605741ed81551756040c04680270dbe373401680f500621b9c388822501de00140178019035a0324046815d003e02cc1488e9d038500c603f80891a420352016c005019205741ed800d02aa2eac014810b0206023401386e30e923ffc7be80aa80530014064800d024e05745d58001012600a405a801702823ffc20c802d011a08c43e88193134900b600280c902ba10640498001175602d40a0800d024e0f6c112802712ea1b7c37186e5005a37343788de702f20352014c0050192056c0ae800d01ea0fcc014801718e23ff423d84e30f020e943af84c5075202aa014c005019203d40ae8bab005203542448d4100e600ae2dc803a80530014064815b07e6024c0ae8bab001a000407c808b0276076c0394025800a0324000818c803b01dc09a400980ee043a003c0770119001605c8003000e00240288129024600140298527044a0c0c1c883a9003a402402040098006048c00280530a4e0f6c012803f00de001c0148225020a0c0c1c886e70dbe0e941d4840f0e221e346e68041006a110402d800901c2016424480711a82032c019856106ba19a4274869a804f049c0824005a2e2000c102804502d6009401f800507c6048c00f83db00de001c0ba851b0a5e14b4768802b071a1d1459c875100823b947d680270862374402480ef225211a423186511f0a04ec04781a28057000c0158122800b000c091805122e2146c0158003040a007c1ed806f071a1d143a58b390ea21bcc0208ee5004e001402480d301de01b4038402b87522ce4020402580060f8401480250dce08ac02a801f02450096115800309b20094029917100de146c0234029824e001a012c007024e000c114812316de01ba004c003000e044c7ec807100fe002407781ca800f000c0038053040a018c0798f391672370c1d281230082009c55a823300de2b7476440078006018c00380030066000c112802502460f6c014874f0dd2045403480e100b201c2014c00307b6448c7be83a50082402479c805d00e10096001804500a20f7c042819f00b61b8c0b087490246006e1d29122800f000c03180250006018c00d800700e1006e285800301d20dbc0d581110036009601f81c70245006e00180e902d600c41d283030245001e00180630136000c36681230006050c02880070a4e016c4ff815701c1001e0018051083204b41ef801b08f6009403181c7007e00a4270803306de16c414d80530a4e001a014c00308320aac19883a51e02014a012c00300a211ec20c812d07be006c04984e318e2033409287850f16086428d86f10dd2028c0cd8052803b000c03884190245005e00b8159000603240284017849e000417280e4801f0f2c2b985750b1e4002001c00f0212003c0b980030232062c12789b7002e04bc03c4017801e007400181190316015c035817f044a005a00ec00f0006402408c401782e602bc07581e901f6005c06f400f80f64024007807b004a02440c58057003a01d403e80c1012e01ac04180eb1a16036c53a822f023e052c3a987590e061bbc797832320d100760488039013e00e400e809115d201ec012818b00ae01ac014802b01fe342c075814f01c6047c0d7402b81222ba401581350a52058a014c06b0052066403d80ef004a062c07f8030805300e401483a5015a3b9201cc01d01222ba4007807b01de0fdc0c580bd029a028423d806b073203ac0e380d902ca149c08f814b045e00c407e83a5221d00ae0488039001e11ec035816319f61e9c01e400f804a00ac040802b004a02547ff80c106fe024403e83df02fa05ec03a807b01de0fdc0c5824f136e000c02b817501d614040b0809701b60e942a090b1003e342c3a9822f0aee1d1c80981a5071607cc2b8856f0a96103c20886dd0dea035c4a1849312923f8c00789931e124372015c0910056054c7ff80bd013f271c0a4402b805601ec07780250316093c4db8057201203fc04f83a502c200c40638d0b0271027e03d9009013e053485880ad8ea61b840cf409f831601ec804802501fe03ac1ef89c7224603643a2811f0ea20c0c858814c8063093c4db8f2720162e1a015c07b201201ac0cc40258316))) (q (q (ReplayFast.packedGroup 4 0x9480740119a2a195c122400583060012006c011001900ce00881948063040c002402f816a0012016cbab000900ae0338004805300442dc4027802203c2012c02f0009008e0328004803f0fec002401d80220dda00cc669141d005e003800101cd004e00d80010032004c27180168033006c00c801d0192026200cc011000a0fec00d8001003e00643cd80f4803f031c27183988033006c0008019000e054200cc01b000200141fd84dd09c6087c00f8231036238146f0806100be3db44e580cf0031007e0bf83df0106010c001401d80361a04248809d00030044000401b87fa0012008c0c90009001e00e801b000e01dc004842b000a032400f812702aa05c40178175000606c40528de10aee3814118801907f60d2c055837100220ea409d8cf11b660c6a00fc00502ea007a00dc01d0036001a00fcbab0005006e0ba801b000a00bc0d8826700062eac1618102803700740ba80070362001401780090006006c1188baa800f00140648006803b05d4004840f044a049c00185270721006e00c84090151000e001801d01920572001c0030245005e00180628027000c02d4009804e00140178009019200040098141027a099c0d68111036200a409a8ddd0105004e0148005019200040048013012604ec2448135175602d46a0802b01cd) (ReplayFast.packedGroup 3 0x2600484b50076141428380e68013069c004800b002a146c00b802100020042010c00d043e103c0188391000200e200ac1a707c6166c4be85750ae6109421480150bbe061c0bb400b8cae005c01b81a7000b195c1f1800700022c640b68151000a120c010843d001500de328865709f219dc2838007003a00cc0a8817f1f8a039a016c02d006100d601a8351006d003e1df800e8043006c010403d843e003201cc009031d00de012804a806b009402640318002000a013c009021d00560008b18801b001c006400980120004804800707310026000800700060024207802d02fe009c0b680350a8200540188082806b)) (q (ReplayFast.packedGroup 2 0x40038027007a12245a3802508f20f0c01883db0f6e050c011400580120a34007802f07c6002c00883c7095e390c002401187c600c4000811b003e001c1cc803d081e04441d4825a801700bc1f18d4109520684002c00d043e00242cb8001000e005c0028033003a00640bf4009800e0024000802f02a1) (q (ReplayFast.packedGroup 1 0x54423d80cd0005002e58c816d004a008c01a802a801300140728003043e0e9457e8026800b00b4002850500520022002c0050002001c0b64005800a) (ReplayFast.packedGroup 0 0x38001001a0014004821f01ca009c005801b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28991 : (runProg 6 (evenMask 217) (s28991,get4 s28991 0) p28991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h30 h52 h56 h66 h68 h85 h94 h98 h104 h108 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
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
  have u70 := (R u6 Z247 6)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4112,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u68 Z1018 68),Z5433,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u8 Z2029 8),Z7094,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z411 1),Z4380,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5781,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R Z7267 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3264⟩,⟨⟨(R Z643 u5 5),(R Z4636 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u30 Z1502 30),(R Z6256 u98 98),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u108 Z2468 108),(R Z7463 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3441⟩,⟨⟨(R u8 Z791 8),Z5112,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6562 u98 98) u119 119),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2774 u56 56),(R (R Z7745 u98 98) u104 104),(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4176 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1110 30),Z5492,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2140 u44 44),(R Z7137 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u108 Z3090 108)⟩,⟨⟨Z484,Z4444,Z484,Z484⟩,⟨(R Z1354 u94 94),(R Z5857 u56 56),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2367,Z7308,Z2367,Z2367⟩,Z3293⟩,⟨⟨(R u30 Z681 30),Z4700,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1518 30),Z6329,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u52 Z2554 52),Z7509,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3570⟩,⟨⟨(R Z824 u72 72),Z5156,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1815,(R (R Z6624 u104 104) u119 119),Z1815,Z1815⟩,⟨Z2803,(R Z7805 u104 104),Z2803,Z2803⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4248,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u85 Z1176 85),Z5607,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2201 108),(R Z7170 u119 119),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3158⟩,⟨⟨(R u27 Z532 27),Z4508,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1388 91),Z6115,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R (R Z7375 u104 104) u119 119),Z2401,Z2401⟩,Z3311⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5020,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u27 Z1572 27),(R Z6396 u119 119),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2600 52),Z7565,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3619⟩,⟨⟨Z901,(R Z5188 u56 56),Z901,Z901⟩,⟨(R u101 Z1894 101),(R Z7045 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2924 57),Z3858⟩⟩,⟨⟨⟨Z346,Z4312,Z346,Z346⟩,⟨Z1228,Z5716,Z1228,Z1228⟩,⟨(R u108 Z2263 108),(R Z7205 u98 98),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u68 Z593 68),Z4572,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1421 91),(R Z6162 u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z7429,Z2438,Z2438⟩,Z3373⟩,⟨⟨Z760,Z5081,Z760,Z760⟩,⟨Z1631,Z6474,Z1631,Z1631⟩,⟨(R u52 Z2667 52),(R Z7664 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3668⟩,⟨⟨(R Z933 u66 66),Z5352,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 (R u6 Z1915 6) 37),(R Z7072 u98 98),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,Z2946,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4128,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1032 68),Z5443,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u121 Z2100 121),Z7112,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z437 65),Z4396,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5788,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),Z7278,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3270⟩,⟨⟨(R Z666 u69 69),Z4652,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1506 30),Z6296,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2477,Z7474,Z2477,Z2477⟩,Z3447⟩,⟨⟨Z796,Z5122,Z796,Z796⟩,⟨Z1733,(R Z6572 u104 104),Z1733,Z1733⟩,⟨Z2778,(R Z7760 u98 98),Z2778,Z2778⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4192,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u6 Z1114 6),(R Z5499 u56 56),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u108 Z2155 108),Z7144,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3105⟩,⟨⟨Z498,Z4460,Z498,Z498⟩,⟨(R Z1358 u94 94),(R Z5864 u56 56),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2376,Z7334,Z2376,Z2376⟩,Z3298⟩,⟨⟨(R u6 Z686 6),(R Z4716 u56 56),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u30 Z1523 30),Z6345,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2560,(R Z7525 u98 98),Z2560,Z2560⟩,Z3578⟩,⟨⟨(R Z828 u72 72),Z5162,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u52 Z1821 52),Z6664,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2827 u56 56),(R (R Z7810 u104 104) u119 119),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3813⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4264,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u85 Z1186 85),Z5636,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2251 108),(R Z7178 u98 98),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u30 Z3178 30)⟩,⟨⟨(R u91 Z554 91),Z4524,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z6124,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2407,Z7399,Z2407,Z2407⟩,Z3315⟩,⟨⟨Z737,Z5049,Z737,Z737⟩,⟨(R u91 Z1586 91),(R Z6455 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2644 u116 116),(R Z7647 u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3635⟩,⟨⟨Z907,Z5192,Z907,Z907⟩,⟨(R u101 Z1899 101),(R Z7051 u119 119),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2932 121),Z3863⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4328,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1234,Z5737,Z1234,Z1234⟩,⟨(R u108 Z2267 108),Z7229,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3219⟩,⟨⟨(R u68 Z602 68),Z4588,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1425 91),Z6185,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,(R Z7444 u98 98),Z2445,Z2445⟩,Z3380⟩,⟨⟨Z768,Z5085,Z768,Z768⟩,⟨Z1649,(R Z6486 u119 119),Z1649,Z1649⟩,⟨(R (R u52 Z2673 52) u56 56),Z7675,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3691⟩,⟨⟨(R u27 Z941 27),(R Z5378 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1960 37),Z7077,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2950 57),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4144,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5467,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2122,Z7117,Z2122,Z2122⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z455,Z4412,Z455,Z455⟩,⟨Z1307,Z5829,Z1307,Z1307⟩,⟨Z2329,(R Z7292 u119 119),Z2329,Z2329⟩,Z3277⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R u30 Z1510 30),(R Z6312 u98 98),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 Z2516 121),Z7482,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3495⟩,⟨⟨Z807,Z5138,Z807,Z807⟩,⟨Z1737,(R Z6606 u104 104),Z1737,Z1737⟩,⟨Z2790,(R Z7771 u104 104),Z2790,Z2790⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4212,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u85 Z1128 85),(R Z5505 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2170,(R (R Z7150 u104 104) u119 119),Z2170,Z2170⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z507 u66 66),Z4476,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1378 91),(R Z5871 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,Z7340,Z2380,Z2380⟩,Z3303⟩,⟨⟨(R u30 (R u6 Z691 6) 30),Z4732,(R u30 (R u6 Z691 6) 30),(R u30 (R u6 Z691 6) 30)⟩,⟨(R u27 Z1554 27),Z6356,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2588 u98 98) u116 116),Z7536,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3599⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5175,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 Z1876 37),(R Z6710 u119 119),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2900,(R (R Z7817 u104 104) u119 119),Z2900,Z2900⟩,Z3823⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4280,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1202,Z5645,Z1202,Z1202⟩,⟨(R u108 Z2255 108),Z7190,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3192⟩,⟨⟨Z560,(R Z4540 u56 56),Z560,Z560⟩,⟨(R u27 Z1397 27),(R Z6132 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,Z7406,Z2429,Z2429⟩,Z3321⟩,⟨⟨Z751,Z5067,Z751,Z751⟩,⟨(R u91 Z1596 91),Z6459,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2650 52),(R Z7652 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3642⟩,⟨⟨Z911,Z5272,Z911,Z911⟩,⟨(R u37 Z1907 37),(R Z7058 u98 98),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u121 Z2936 121),Z3874⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4344,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1242,(R Z5749 u56 56),Z1242,Z1242⟩,⟨(R u108 Z2272 108),Z7235,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3234⟩,⟨⟨(R u68 Z608 68),Z4604,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1429 91),(R Z6201 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2455,(R Z7450 u98 98),Z2455,Z2455⟩,Z3415⟩,⟨⟨Z775,Z5091,Z775,Z775⟩,⟨(R Z1653 u94 94),(R Z6536 u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u37 Z2714 37),(R Z7680 u119 119),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3708⟩,⟨⟨(R u91 Z971 91),Z5405,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1971 37),Z7083,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2954 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4160,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1095,Z5481,Z1095,Z1095⟩,⟨Z2135,(R Z7132 u98 98),Z2135,Z2135⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z475,Z4428,Z475,Z475⟩,⟨(R u30 Z1324 30),(R Z5848 u56 56),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2353,Z7298,Z2353,Z2353⟩,(R Z3288 u56 56)⟩,⟨⟨(R u30 Z677 30),Z4684,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1514 30),(R Z6318 u104 104),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2537,Z7503,Z2537,Z2537⟩,Z3550⟩,⟨⟨Z815,Z5151,Z815,Z815⟩,⟨Z1787,(R Z6618 u104 104),Z1787,Z1787⟩,⟨Z2797,Z7782,Z2797,Z2797⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4232,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,Z5587,Z1155,Z1155⟩,⟨(R Z2194 u44 44),(R Z7161 u119 119),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨(R u91 Z1382 91),Z6109,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2386,(R Z7362 u104 104),Z2386,Z2386⟩,Z3307⟩,⟨⟨Z710,Z4980,Z710,Z710⟩,⟨(R u27 Z1565 27),(R Z6370 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z7544 u104 104) u119 119),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3614⟩,⟨⟨Z883,Z5181,Z883,Z883⟩,⟨(R u101 Z1889 101),Z7039,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R (R Z2910 u104 104) u116 116) u119 119),Z3835⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4296,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u8 Z1213 8),Z5671,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2259 108),Z7196,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3201⟩,⟨⟨(R Z588 u44 44),Z4556,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1401 27),(R Z6139 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2433,(R Z7424 u98 98),Z2433,Z2433⟩,Z3337⟩,⟨⟨Z755,Z5074,Z755,Z755⟩,⟨(R u30 Z1620 30),(R Z6464 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u52 Z2657 52),(R Z7658 u119 119),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3651⟩,⟨⟨Z924,Z5340,Z924,Z924⟩,⟨(R u37 Z1911 37),Z7065,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u121 Z2940 121),Z3882⟩⟩,⟨⟨⟨(R u8 (R u6 Z368 6) 8),Z4360,(R u8 (R u6 Z368 6) 8),(R u8 (R u6 Z368 6) 8)⟩,⟨(R Z1251 u72 72),Z5773,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2276,(R Z7251 u98 98),Z2276,Z2276⟩,(R Z3259 u119 119)⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u85 Z1487 85),Z6212,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2462 108),Z7455,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3434⟩,⟨⟨Z784,Z5097,Z784,Z784⟩,⟨Z1657,(R (R Z6540 u98 98) u104 104),Z1657,Z1657⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7687 u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3718⟩,⟨⟨Z985,(R Z5414 u56 56),Z985,Z985⟩,⟨(R u101 Z1995 101),Z7089,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2974 121),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1021 68),Z5436,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z2032 u56 56),(R Z7108 u98 98),(R Z2032 u56 56),(R Z2032 u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z415 1),Z4384,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5782,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),(R Z7269 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3265⟩,⟨⟨Z647,Z4640,Z647,Z647⟩,⟨(R u30 Z1503 30),(R Z6261 u104 104),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2471,(R Z7465 u104 104),Z2471,Z2471⟩,Z3443⟩,⟨⟨(R u8 Z792 8),Z5115,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6564 u98 98) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2775 u56 56),(R (R (R Z7746 u98 98) u104 104) u119 119),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4180,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u6 Z1111 6),Z5493,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R Z2141 u44 44),Z7139,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u108 Z3094 108)⟩,⟨⟨Z485,Z4448,Z485,Z485⟩,⟨(R Z1355 u94 94),(R Z5858 u56 56),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2368,(R Z7310 u98 98),Z2368,Z2368⟩,Z3294⟩,⟨⟨(R u6 Z682 6),Z4704,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u30 Z1519 30),Z6332,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u52 Z2555 52),(R Z7510 u119 119),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3572⟩,⟨⟨(R Z825 u72 72),Z5159,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1817,(R Z6625 u104 104),Z1817,Z1817⟩,⟨Z2804,(R (R Z7806 u104 104) u119 119),Z2804,Z2804⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4252,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u85 Z1177 85),Z5612,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2203 108),Z7171,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3172⟩,⟨⟨(R u91 Z544 91),Z4512,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z6116,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,(R Z7376 u104 104),Z2403,Z2403⟩,Z3312⟩,⟨⟨Z724,Z5037,Z724,Z724⟩,⟨(R u91 Z1580 91),Z6400,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2604 52),(R Z7643 u98 98),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3620⟩,⟨⟨Z904,(R Z5189 u56 56),Z904,Z904⟩,⟨(R u101 Z1895 101),Z7047,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2929 57),Z3859⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4316,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1229,Z5724,Z1229,Z1229⟩,⟨(R u108 Z2264 108),(R Z7207 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u108 Z595 108),(R Z4576 u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1422 91),(R Z6164 u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2439,Z7431,Z2439,Z2439⟩,Z3375⟩,⟨⟨Z761,Z5082,Z761,Z761⟩,⟨Z1640,Z6476,Z1640,Z1640⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z7665 u104 104) u119 119),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3670⟩,⟨⟨(R Z934 u66 66),Z5361,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1939 101),Z7073,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2947 57),Z3891⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1037 u116 116),Z5457,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u121 Z2106 121),Z7113,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2998⟩,⟨⟨(R u65 Z441 65),Z4400,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5807 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z7280,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3271⟩,⟨⟨(R Z668 u69 69),Z4656,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1507 30),Z6301,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u108 Z2480 108),Z7476,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3449⟩,⟨⟨(R u8 Z797 8),(R Z5123 u56 56),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1734,Z6584,Z1734,Z1734⟩,⟨(R Z2779 u56 56),(R (R Z7761 u98 98) u119 119),(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4196,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u30 (R u6 Z1115 6) 30),Z5502,(R u30 (R u6 Z1115 6) 30),(R u30 (R u6 Z1115 6) 30)⟩,⟨(R u108 Z2156 108),(R Z7146 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z501,Z4464,Z501,Z501⟩,⟨(R u27 Z1365 27),(R Z5865 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2377,(R Z7335 u104 104),Z2377,Z2377⟩,Z3299⟩,⟨⟨(R u30 (R u6 Z688 6) 30),(R Z4720 u56 56),(R u30 (R u6 Z688 6) 30),(R u30 (R u6 Z688 6) 30)⟩,⟨(R u30 Z1524 30),Z6353,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2566,(R Z7526 u98 98),Z2566,Z2566⟩,Z3579⟩,⟨⟨(R Z829 u72 72),(R Z5168 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u52 Z1824 52),Z6680,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2829 u56 56),(R Z7811 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3816⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4268,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u85 Z1188 85),Z5638,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2252 108),(R Z7180 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3179⟩,⟨⟨(R u91 Z555 91),Z4528,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),(R Z6129 u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,(R Z7401 u98 98),Z2414,Z2414⟩,Z3316⟩,⟨⟨Z739,(R Z5053 u56 56),Z739,Z739⟩,⟨(R u91 Z1590 91),(R Z6456 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z7649 u98 98),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3637⟩,⟨⟨Z908,Z5214,Z908,Z908⟩,⟨(R u101 Z1901 101),Z7053,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2933 121),Z3864⟩⟩,⟨⟨⟨(R u8 (R u6 Z355 6) 8),Z4332,(R u8 (R u6 Z355 6) 8),(R u8 (R u6 Z355 6) 8)⟩,⟨Z1236,(R Z5739 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2268 108),(R Z7230 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3231⟩,⟨⟨(R u108 Z604 108),Z4592,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1426 91),Z6186,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,(R (R Z7445 u98 98) u104 104),Z2449,Z2449⟩,Z3382⟩,⟨⟨Z772,Z5086,Z772,Z772⟩,⟨Z1650,(R Z6488 u119 119),Z1650,Z1650⟩,⟨Z2700,(R Z7676 u119 119),Z2700,Z2700⟩,Z3692⟩,⟨⟨(R u27 Z945 27),Z5381,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1961 37),Z7079,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2951 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5468,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2124,(R Z7128 u98 98),Z2124,Z2124⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨(R u30 Z1318 30),(R Z5834 u56 56),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2341,Z7293,Z2341,Z2341⟩,Z3280⟩,⟨⟨Z672,Z4672,Z672,Z672⟩,⟨(R u30 Z1511 30),Z6313,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u121 Z2519 121),(R Z7486 u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3512⟩,⟨⟨Z809,Z5139,Z809,Z809⟩,⟨Z1765,(R Z6608 u104 104),Z1765,Z1765⟩,⟨Z2791,(R Z7773 u104 104),Z2791,Z2791⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4216,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,(R Z5538 u56 56),Z1134,Z1134⟩,⟨Z2181,(R Z7151 u104 104),Z2181,Z2181⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z509 u66 66),Z4480,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1379 91),Z5906,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,Z7342,Z2381,Z2381⟩,Z3304⟩,⟨⟨Z698,Z4910,Z698,Z698⟩,⟨(R u27 Z1558 27),(R Z6364 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z7540 u104 104),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3602⟩,⟨⟨(R u65 Z866 65),Z5176,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1880 37),(R Z6712 u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u119 119),Z7836,(R (R (R Z2906 u104 104) u116 116) u119 119),(R (R (R Z2906 u104 104) u116 116) u119 119)⟩,Z3824⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z4284,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨(R u8 Z1204 8),Z5646,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2256 108),(R Z7192 u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3195⟩,⟨⟨Z565,Z4544,Z565,Z565⟩,⟨(R u27 Z1398 27),Z6136,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,Z7408,Z2430,Z2430⟩,Z3323⟩,⟨⟨Z752,(R Z5069 u56 56),Z752,Z752⟩,⟨(R u91 Z1597 91),Z6460,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2651 52),Z7654,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3644⟩,⟨⟨Z918,Z5276,Z918,Z918⟩,⟨(R u37 Z1908 37),Z7059,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u121 Z2937 121),Z3875⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4348,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1245,Z5760,Z1245,Z1245⟩,⟨(R u108 Z2273 108),(R Z7236 u119 119),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3236⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R Z4608 u56 56),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1447,(R Z6202 u104 104),Z1447,Z1447⟩,⟨(R Z2458 u44 44),(R (R Z7451 u98 98) u119 119),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3417⟩,⟨⟨Z776,Z5092,Z776,Z776⟩,⟨(R Z1654 u94 94),(R (R Z6537 u98 98) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u101 Z2732 101),Z7681,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3710⟩,⟨⟨(R u91 Z977 91),(R Z5408 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),(R Z7085 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2955 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4164,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u30 Z1106 30),Z5487,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2136,(R Z7134 u98 98),Z2136,Z2136⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z478,Z4432,Z478,Z478⟩,⟨Z1331,(R Z5849 u56 56),Z1331,Z1331⟩,⟨Z2354,(R Z7299 u104 104),Z2354,Z2354⟩,(R Z3289 u56 56)⟩,⟨⟨Z678,Z4688,Z678,Z678⟩,⟨(R u30 Z1515 30),(R Z6320 u104 104),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2541,(R Z7504 u104 104),Z2541,Z2541⟩,Z3564⟩,⟨⟨Z816,Z5152,Z816,Z816⟩,⟨Z1788,(R Z6620 u104 104),Z1788,Z1788⟩,⟨Z2800,(R Z7789 u119 119),Z2800,Z2800⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4236,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1157,Z5599,Z1157,Z1157⟩,⟨(R Z2195 u44 44),Z7162,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z518 27),Z4496,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z6110,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,(R Z7371 u104 104),Z2388,Z2388⟩,Z3308⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4986,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u27 Z1566 27),(R Z6371 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R Z7545 u104 104),Z2594,Z2594⟩,Z3615⟩,⟨⟨Z894,(R Z5183 u56 56),Z894,Z894⟩,⟨(R u101 Z1890 101),Z7041,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z2911 u104 104) u116 116),Z3840⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z4300 u56 56),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1215 8),Z5679,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2260 108),Z7199,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3205⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4560,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1402 27),(R Z6140 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,Z7425,Z2434,Z2434⟩,Z3339⟩,⟨⟨Z757,Z5075,Z757,Z757⟩,⟨(R u30 Z1621 30),Z6469,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u52 Z2661 52),Z7659,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3661⟩,⟨⟨Z927,Z5341,Z927,Z927⟩,⟨(R u37 (R u6 Z1912 6) 37),(R Z7066 u119 119),(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,(R u121 Z2941 121),Z3883⟩⟩,⟨⟨⟨(R u8 (R u6 Z369 6) 8),Z4364,(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨(R Z1252 u72 72),(R Z5775 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2278 37),(R Z7254 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3260⟩,⟨⟨(R Z639 u5 5),Z4624,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u85 Z1493 85),Z6216,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2464,Z7458,Z2464,Z2464⟩,Z3436⟩,⟨⟨(R u8 Z785 8),(R Z5098 u56 56),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1658 u94 94),(R Z6552 u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7733 u98 98) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3719⟩,⟨⟨Z989,(R Z5427 u56 56),Z989,Z989⟩,⟨(R u101 Z1997 101),Z7090,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2975 121),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4120,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1027 68),Z5438,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u57 Z2067 57),Z7109,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u1 Z417 1),Z4388,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5783 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),(R (R Z7270 u104 104) u119 119),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3267⟩,⟨⟨Z656,Z4644,Z656,Z656⟩,⟨(R u30 Z1504 30),(R Z6264 u104 104),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u108 Z2473 108),(R (R Z7466 u104 104) u119 119),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3445⟩,⟨⟨(R u8 Z794 8),Z5116,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6569 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2776 u56 56),(R (R Z7747 u98 98) u104 104),(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4184,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 (R u6 Z1112 6) 30),Z5494,(R u30 (R u6 Z1112 6) 30),(R u30 (R u6 Z1112 6) 30)⟩,⟨(R u108 Z2144 108),Z7142,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z488,Z4452,Z488,Z488⟩,⟨(R Z1356 u94 94),(R Z5859 u56 56),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2371,(R Z7312 u104 104),Z2371,Z2371⟩,Z3295⟩,⟨⟨Z684,Z4708,Z684,Z684⟩,⟨(R u30 Z1520 30),Z6340,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u52 Z2556 52),Z7511,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3574⟩,⟨⟨Z826,Z5160,Z826,Z826⟩,⟨Z1818,(R Z6626 u104 104),Z1818,Z1818⟩,⟨Z2805,(R Z7807 u104 104),Z2805,Z2805⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4256,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1180,Z5616,Z1180,Z1180⟩,⟨(R u108 Z2205 108),(R Z7172 u119 119),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u30 Z3173 30)⟩,⟨⟨(R u91 Z548 91),Z4516,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z6121,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,Z7383,Z2404,Z2404⟩,Z3313⟩,⟨⟨Z728,(R Z5038 u56 56),Z728,Z728⟩,⟨(R u91 Z1584 91),(R Z6453 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2641 u116 116) u119 119),(R (R Z7644 u98 98) u104 104),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,Z3632⟩,⟨⟨Z905,Z5190,Z905,Z905⟩,⟨(R u101 Z1896 101),Z7048,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2930 121),Z3860⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4320,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1231,(R Z5734 u56 56),Z1231,Z1231⟩,⟨(R u108 Z2265 108),Z7212,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u68 Z596 68),Z4580,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1423 91),Z6168,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,(R Z7432 u119 119),Z2443,Z2443⟩,Z3376⟩,⟨⟨Z764,Z5083,Z764,Z764⟩,⟨Z1641,Z6482,Z1641,Z1641⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7666 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3689⟩,⟨⟨(R Z935 u66 66),Z5368,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1958,(R Z7074 u104 104),Z1958,Z1958⟩,(R u57 Z2948 57),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1070 85),(R Z5460 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2112,Z7115,Z2112,Z2112⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z443 65),Z4404,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5813 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z7282,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3274⟩,⟨⟨(R Z669 u69 69),(R Z4660 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1508 30),Z6302,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2485 u104 104),(R Z7477 u119 119),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3460⟩,⟨⟨Z804,Z5126,Z804,Z804⟩,⟨Z1735,Z6592,Z1735,Z1735⟩,⟨Z2780,(R Z7767 u98 98),Z2780,Z2780⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4200,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1122 85),(R Z5503 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2162,(R Z7147 u104 104),Z2162,Z2162⟩,(R u57 Z3112 57)⟩,⟨⟨Z504,Z4468,Z504,Z504⟩,⟨(R u27 Z1372 27),(R Z5869 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2378,Z7337,Z2378,Z2378⟩,Z3301⟩,⟨⟨(R u6 Z689 6),Z4724,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u30 Z1526 30),Z6354,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2574,(R Z7528 u98 98),Z2574,Z2574⟩,Z3591⟩,⟨⟨Z830,Z5172,Z830,Z830⟩,⟨(R u52 Z1830 52),(R Z6702 u119 119),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2830 u56 56),(R (R Z7815 u104 104) u119 119),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3817⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4272,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R Z1199 u119 119),(R Z5639 u56 56),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u108 Z2253 108),Z7182,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3186⟩,⟨⟨(R u91 Z557 91),Z4532,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,(R Z6130 u98 98),Z1394,Z1394⟩,⟨Z2418,Z7402,Z2418,Z2418⟩,Z3317⟩,⟨⟨Z740,Z5057,Z740,Z740⟩,⟨(R u91 Z1591 91),Z6457,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2646 u119 119),(R (R Z7650 u98 98) u119 119),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3639⟩,⟨⟨Z909,Z5215,Z909,Z909⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7054,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2934 121),Z3866⟩⟩,⟨⟨⟨(R u8 (R u6 Z356 6) 8),Z4336,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨Z1238,(R Z5747 u56 56),Z1238,Z1238⟩,⟨(R u108 Z2269 108),Z7232,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3232⟩,⟨⟨(R u68 Z605 68),Z4596,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1427 91),Z6188,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2450,(R Z7447 u98 98),Z2450,Z2450⟩,Z3384⟩,⟨⟨Z773,Z5089,Z773,Z773⟩,⟨Z1651,Z6490,Z1651,Z1651⟩,⟨(R u37 Z2703 37),Z7677,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3694⟩,⟨⟨(R u27 Z954 27),Z5403,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1969 37),(R Z7080 u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2952 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5470,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2126,(R (R Z7129 u98 98) u104 104),Z2126,Z2126⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z471,Z4420,Z471,Z471⟩,⟨(R u30 Z1319 30),(R Z5839 u56 56),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2342,Z7295,Z2342,Z2342⟩,Z3283⟩,⟨⟨(R u6 Z673 6),Z4676,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u30 Z1512 30),Z6316,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u121 Z2523 121),Z7487,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3539⟩,⟨⟨Z810,(R Z5144 u56 56),Z810,Z810⟩,⟨Z1773,(R Z6609 u104 104),Z1773,Z1773⟩,⟨Z2792,(R (R Z7774 u104 104) u119 119),Z2792,Z2792⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4220,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5550,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2188,Z7158,Z2188,Z2188⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z510 u66 66),Z4484,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1380 91),(R Z5922 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R Z7354 u98 98) u104 104),Z2382,Z2382⟩,Z3305⟩,⟨⟨Z701,(R Z4917 u56 56),Z701,Z701⟩,⟨(R u27 Z1559 27),Z6368,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z7541 u104 104),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3603⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5177,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1885 37),Z7037,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z2908 u104 104) u116 116) u119 119),(R Z7848 u119 119),(R (R (R Z2908 u104 104) u116 116) u119 119),(R (R (R Z2908 u104 104) u116 116) u119 119)⟩,Z3830⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z4288,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u8 Z1207 8),(R Z5649 u56 56),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2257 108),Z7193,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3196⟩,⟨⟨(R Z586 u4 4),Z4548,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1399 27),(R Z6137 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,(R Z7409 u119 119),Z2431,Z2431⟩,Z3326⟩,⟨⟨Z753,Z5070,Z753,Z753⟩,⟨(R u91 Z1598 91),(R Z6461 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2655 52),Z7655,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3645⟩,⟨⟨Z920,(R Z5303 u56 56),Z920,Z920⟩,⟨(R u37 (R u6 Z1909 6) 37),(R Z7060 u104 104),(R u37 (R u6 Z1909 6) 37),(R u37 (R u6 Z1909 6) 37)⟩,(R u121 Z2938 121),Z3880⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4352,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1248 u72 72),Z5767,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2274 108),Z7237,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3240⟩,⟨⟨(R u108 Z610 108),Z4612,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1457 30),(R Z6204 u104 104),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R Z2460 u44 44),(R Z7452 u98 98),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3432⟩,⟨⟨Z777,Z5093,Z777,Z777⟩,⟨(R Z1655 u94 94),(R (R Z6538 u98 98) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u101 Z2734 101),(R Z7685 u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3713⟩,⟨⟨(R u91 Z979 91),Z5409,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),Z7086,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2956 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4168,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1107 6),Z5489,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z2137,(R (R Z7135 u98 98) u119 119),Z2137,Z2137⟩,Z3052⟩,⟨⟨Z480,Z4436,Z480,Z480⟩,⟨Z1347,(R Z5853 u56 56),Z1347,Z1347⟩,⟨Z2361,Z7301,Z2361,Z2361⟩,Z3291⟩,⟨⟨(R u30 (R u6 Z679 6) 30),Z4692,(R u30 (R u6 Z679 6) 30),(R u30 (R u6 Z679 6) 30)⟩,⟨(R u30 Z1516 30),Z6325,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u52 Z2544 52),Z7506,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3566⟩,⟨⟨Z819,Z5154,Z819,Z819⟩,⟨Z1813,(R (R Z6621 u104 104) u119 119),Z1813,Z1813⟩,⟨Z2801,Z7795,Z2801,Z2801⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4240 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1169 u21 21),Z5601,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2197 108),(R Z7165 u119 119),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z522 27),(R Z4500 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z6112,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R Z7372 u104 104),Z2389,Z2389⟩,Z3309⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5003,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u27 Z1570 27),(R Z6372 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2595 52),Z7554,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3616⟩,⟨⟨Z896,Z5184,Z896,Z896⟩,⟨(R u101 Z1891 101),(R Z7043 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2917 57),Z3841⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4304,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u8 Z1218 8),(R Z5689 u56 56),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2261 108),(R Z7200 u119 119),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4564,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1403 27),Z6158,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,(R Z7426 u104 104),Z2435,Z2435⟩,Z3341⟩,⟨⟨Z758,Z5078,Z758,Z758⟩,⟨(R u30 Z1622 30),Z6472,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u52 Z2662 52),(R Z7661 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3663⟩,⟨⟨(R Z930 u66 66),Z5347,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1913 37),Z7068,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z2943 121),Z3885⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4368,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1253 u72 72),Z5778,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2285 37),(R Z7257 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z640 u5 5),Z4628,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1496 u94 94),Z6245,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2465,(R Z7459 u119 119),Z2465,Z2465⟩,Z3437⟩,⟨⟨(R u8 Z786 8),Z5101,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6558 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2753,(R (R Z7742 u98 98) u104 104),Z2753,Z2753⟩,Z3722⟩,⟨⟨(R u52 Z1002 52),Z5431,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1999 101),Z7092,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2976 121),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4124,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1029 68),Z5442,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2086,(R Z7110 u104 104),Z2086,Z2086⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z434 65),Z4392,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5785 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),(R Z7271 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3268⟩,⟨⟨(R Z665 u69 69),Z4648,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1505 30),Z6293,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u108 Z2474 108),(R Z7467 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3446⟩,⟨⟨(R u8 Z795 8),Z5118,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1726,(R Z6570 u104 104),Z1726,Z1726⟩,⟨(R Z2777 u56 56),(R Z7756 u98 98),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3746⟩⟩,⟨⟨⟨Z88,Z4188,Z88,Z88⟩,⟨(R u30 Z1113 30),(R Z5495 u56 56),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2150,(R Z7143 u119 119),Z2150,Z2150⟩,(R Z3100 u116 116)⟩,⟨⟨Z497,(R Z4456 u56 56),Z497,Z497⟩,⟨Z1357,(R Z5863 u56 56),Z1357,Z1357⟩,⟨Z2374,(R Z7333 u98 98),Z2374,Z2374⟩,Z3297⟩,⟨⟨(R u30 (R u6 Z685 6) 30),(R Z4712 u56 56),(R u30 (R u6 Z685 6) 30),(R u30 (R u6 Z685 6) 30)⟩,⟨(R u30 Z1521 30),(R Z6341 u119 119),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u52 Z2557 52),(R (R Z7523 u98 98) u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3575⟩,⟨⟨(R Z827 u72 72),(R Z5161 u56 56),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1819,(R Z6628 u104 104),Z1819,Z1819⟩,⟨Z2824,(R Z7809 u104 104),Z2824,Z2824⟩,Z3810⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4260,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1182,Z5633,Z1182,Z1182⟩,⟨Z2222,Z7176,Z2222,Z2222⟩,(R u30 Z3174 30)⟩,⟨⟨(R u91 Z550 91),Z4520,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z6122,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2406,(R Z7397 u119 119),Z2406,Z2406⟩,Z3314⟩,⟨⟨Z733,(R Z5047 u56 56),Z733,Z733⟩,⟨(R u91 Z1585 91),(R Z6454 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z7646 u98 98),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3633⟩,⟨⟨Z906,Z5191,Z906,Z906⟩,⟨(R u101 Z1898 101),Z7050,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2931 121),Z3861⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4324,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1232,Z5736,Z1232,Z1232⟩,⟨(R u108 Z2266 108),(R Z7228 u98 98),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3211⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4584,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1424 91),Z6176,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,Z7433,Z2444,Z2444⟩,Z3378⟩,⟨⟨Z765,(R Z5084 u56 56),Z765,Z765⟩,⟨Z1642,Z6484,Z1642,Z1642⟩,⟨(R (R u52 Z2672 52) u56 56),Z7673,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3690⟩,⟨⟨Z936,Z5371,Z936,Z936⟩,⟨(R u37 Z1959 37),Z7076,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2949 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5463,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2117,(R Z7116 u119 119),Z2117,Z2117⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z450 65),(R Z4408 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5828 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z7291,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3276⟩,⟨⟨(R Z670 u69 69),Z4664,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1509 30),Z6304,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u57 Z2490 57),Z7478,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3491⟩,⟨⟨Z806,Z5127,Z806,Z806⟩,⟨Z1736,(R Z6605 u104 104),Z1736,Z1736⟩,⟨Z2781,(R Z7770 u104 104),Z2781,Z2781⟩,Z3752⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4204,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u85 Z1125 85),(R Z5504 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2168 u98 98),(R Z7149 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z506 u66 66),Z4472,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1377 27),(R Z5870 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,Z7338,Z2379,Z2379⟩,Z3302⟩,⟨⟨(R u30 Z690 30),Z4728,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1553,Z6355,Z1553,Z1553⟩,⟨Z2585,(R Z7531 u104 104),Z2585,Z2585⟩,Z3593⟩,⟨⟨(R u65 Z859 65),(R Z5174 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z6704 u119 119),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R Z2831 u56 56),(R Z7816 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3818⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4276,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1201,Z5644,Z1201,Z1201⟩,⟨(R u108 Z2254 108),Z7188,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3187⟩,⟨⟨(R u91 Z558 91),Z4536,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R Z6131 u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,(R Z7403 u104 104),Z2427,Z2427⟩,Z3319⟩,⟨⟨Z749,Z5058,Z749,Z749⟩,⟨(R u91 Z1592 91),Z6458,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2649 52),(R Z7651 u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3641⟩,⟨⟨Z910,Z5221,Z910,Z910⟩,⟨(R u37 Z1906 37),Z7056,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u121 Z2935 121),Z3868⟩⟩,⟨⟨⟨(R u8 (R u6 Z357 6) 8),Z4340,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨Z1240,(R Z5748 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2271 108),Z7233,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3233⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4600,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1428 91),(R Z6194 u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2451,(R Z7448 u98 98),Z2451,Z2451⟩,Z3390⟩,⟨⟨Z774,Z5090,Z774,Z774⟩,⟨Z1652,Z6492,Z1652,Z1652⟩,⟨(R u37 Z2712 37),Z7679,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3706⟩,⟨⟨(R u91 Z967 91),(R Z5404 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1970 37),Z7081,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2953 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4156,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5472,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2134,(R Z7131 u98 98),Z2134,Z2134⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z472,Z4424,Z472,Z472⟩,⟨Z1321,(R Z5843 u56 56),Z1321,Z1321⟩,⟨Z2351,(R Z7297 u98 98),Z2351,Z2351⟩,(R Z3285 u56 56)⟩,⟨⟨(R u6 Z676 6),(R Z4680 u56 56),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u30 Z1513 30),(R Z6317 u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u121 Z2529 121),(R Z7502 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3546⟩,⟨⟨Z813,Z5147,Z813,Z813⟩,⟨Z1786,(R Z6612 u104 104),Z1786,Z1786⟩,⟨Z2794,(R Z7775 u104 104),Z2794,Z2794⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4228,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z5583 u56 56),Z1148,Z1148⟩,⟨(R Z2193 u44 44),Z7160,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z511 u66 66),Z4488,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1381 91),(R Z5946 u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2383,(R Z7356 u98 98),Z2383,Z2383⟩,Z3306⟩,⟨⟨Z704,Z4961,Z704,Z704⟩,⟨(R u27 Z1560 27),(R Z6369 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2592 u98 98),(R Z7543 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3613⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5180,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z7038,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R (R Z2909 u104 104) u119 119),Z3833⟩⟩,⟨⟨⟨Z300,Z4292,Z300,Z300⟩,⟨(R u8 Z1209 8),(R Z5659 u56 56),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2258 108),(R Z7194 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3198⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4552,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1400 27),(R Z6138 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2432,Z7410,Z2432,Z2432⟩,Z3327⟩,⟨⟨Z754,Z5072,Z754,Z754⟩,⟨Z1606,(R Z6462 u104 104),Z1606,Z1606⟩,⟨(R u52 Z2656 52),Z7657,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3649⟩,⟨⟨Z922,(R Z5309 u56 56),Z922,Z922⟩,⟨(R u37 Z1910 37),Z7062,(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u121 Z2939 121),Z3881⟩⟩,⟨⟨⟨(R u8 (R u6 Z367 6) 8),(R Z4356 u56 56),(R u8 (R u6 Z367 6) 8),(R u8 (R u6 Z367 6) 8)⟩,⟨(R Z1250 u72 72),Z5769,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2275 108),(R (R Z7249 u98 98) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4616,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R Z1473 u21 21),Z6210,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2461 u44 44),(R Z7453 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3433⟩,⟨⟨(R u8 Z782 8),Z5094,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1656 u94 94),(R (R Z6539 u98 98) u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7686,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3716⟩,⟨⟨(R u91 Z980 91),(R Z5412 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),(R Z7087 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2973 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4172,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u30 (R u6 Z1109 6) 30),(R Z5490 u56 56),(R u30 (R u6 Z1109 6) 30),(R u30 (R u6 Z1109 6) 30)⟩,⟨(R Z2138 u44 44),(R Z7136 u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R Z3075 u44 44)⟩,⟨⟨Z481,Z4440,Z481,Z481⟩,⟨Z1353,Z5854,Z1353,Z1353⟩,⟨Z2365,(R Z7305 u119 119),Z2365,Z2365⟩,Z3292⟩,⟨⟨(R u6 Z680 6),(R Z4696 u56 56),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u30 Z1517 30),Z6328,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u52 Z2553 52),Z7507,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3569⟩,⟨⟨Z822,Z5155,Z822,Z822⟩,⟨Z1814,(R (R Z6622 u104 104) u119 119),Z1814,Z1814⟩,⟨Z2802,(R Z7803 u104 104),Z2802,Z2802⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4244,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1175 85),(R Z5604 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2198 108),Z7166,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3155⟩,⟨⟨(R u27 Z531 27),Z4504,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z6113,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,(R Z7374 u104 104),Z2392,Z2392⟩,Z3310⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5011,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u27 Z1571 27),Z6392,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2597 52),(R Z7564 u119 119),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3618⟩,⟨⟨Z898,(R Z5187 u56 56),Z898,Z898⟩,⟨(R u101 Z1892 101),Z7044,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2918 57),Z3854⟩⟩,⟨⟨⟨Z345,Z4308,Z345,Z345⟩,⟨(R Z1223 u56 56),Z5712,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2262 108),Z7203,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3207 u94 94)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4568,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1404 27),Z6160,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,Z7428,Z2437,Z2437⟩,Z3372⟩,⟨⟨Z759,Z5079,Z759,Z759⟩,⟨Z1626,Z6473,Z1626,Z1626⟩,⟨(R u52 Z2663 52),(R Z7662 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3666⟩,⟨⟨(R Z932 u66 66),Z5350,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 (R u6 Z1914 6) 37),Z7070,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,(R u121 Z2945 121),Z3886⟩⟩,⟨⟨⟨Z406,Z4372,Z406,Z406⟩,⟨Z1254,(R Z5779 u56 56),Z1254,Z1254⟩,⟨(R u37 Z2290 37),(R Z7266 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3263 u119 119)⟩,⟨⟨(R Z642 u5 5),Z4632,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u30 Z1501 30),Z6246,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u108 Z2467 108),(R Z7462 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3439⟩,⟨⟨Z787,Z5109,Z787,Z787⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6560 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2771,(R (R Z7743 u98 98) u104 104),Z2771,Z2771⟩,Z3724⟩,⟨⟨(R Z1010 u4 4),Z5432,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R Z2009 u104 104) u119 119),(R Z7093 u119 119),(R (R Z2009 u104 104) u119 119),(R (R Z2009 u104 104) u119 119)⟩,(R u121 Z2977 121),(R Z4108 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28991 ok28991)
