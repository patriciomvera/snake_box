import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s21852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423370412) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 90169080578056) (lf 15503581351) (lf 15503581351)) (lf 1108007568553951430) (lf 9445854497302812360888)) (node (node (lf 17985404941) (lf 105564660170816) (lf 17985404941) (lf 17985404941)) (node (lf 105564660367504) (lf 1071933684510752780) (lf 105564660367504) (lf 105564660367504)) (lf 1008928926708973726) (lf 2105473)) (node (node (lf 12416458905) (lf 8265006135112823734324) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 9445723845626832846880) (lf 68723570860085) (lf 68723570860085)) (lf 131407277777095) (lf 3244331)) (node (node (lf 1318945) (lf 12013797408) (lf 1318945) (lf 1318945)) (node (lf 17248559265) (lf 1153042459476590672) (lf 17248559265) (lf 17248559265)) (lf 140203773452463) (lf 3473785))) (node (node (node (lf 1597587) (lf 1008913531397734458) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 8781641045777941495816) (lf 12416524453) (lf 12416524453)) (lf 6241869907) (lf 2072701)) (node (node (lf 1187981) (lf 1144037460319125600) (lf 1187981) (lf 1187981)) (node (lf 9002857885867424759972) (lf 87971265249306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8657838173) (lf 141304359002361)) (node (node (lf 18143888236557) (lf 1035953272043389028) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557073053) (lf 8707854084876131860516) (lf 106115557073053) (lf 106115557073053)) (lf 8121032805) (lf 3277117)) (node (node (lf 123705863938193) (lf 13289021510) (lf 123705863938193) (lf 123705863938193)) (lf 13490503816) (lf 1657385143260479568) (lf 107212853870620))) (node (node (node (lf 4764803079) (lf 126457260564582) (lf 4764803079) (lf 4764803079)) (node (lf 11611185293) (lf 8781343810401557757964) (lf 11611185293) (lf 11611185293)) (lf 68725987057693) (lf 141304224719037)) (node (node (lf 14295441555) (lf 1008916278163537948) (lf 14295441555) (lf 14295441555)) (node (lf 2023591) (lf 129752707727386) (lf 2023591) (lf 2023591)) (lf 140752589668512) (lf 3547567)) (node (node (lf 14832345243) (lf 1112473779751305228) (lf 14832345243) (lf 14832345243)) (node (lf 8523358271) (lf 122059079008326) (lf 8523358271) (lf 8523358271)) (lf 1925227) (lf 3293515)) (node (node (lf 1351717) (lf 16577839214) (lf 1351717) (lf 1351717)) (lf 128657491853506) (lf 1728691) (lf 125357412974692))) (node (node (node (lf 1188972293469052932) (lf 1135043458626453624) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16040583343) (lf 8781388846397831544844) (lf 16040583343) (lf 16040583343)) (lf 9298167940976811278492) (lf 115457138711704186634747966)) (node (node (lf 10268893319) (lf 1008908582655885370) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 8707709967489032486944) (lf 16711622825) (lf 16711622825)) (lf 130307497681061) (lf 3326235)) (node (node (lf 10805829787) (lf 1071955127001006092) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 127558247841886) (lf 1581121) (lf 1581121)) (lf 139104127590605) (lf 3359079)) (node (node (lf 6641602578041397330052) (lf 1153057309863182440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14430134419) (lf 16443547861) (lf 1008913529384468508)))) (node (node (node (node (lf 548871) (lf 138551552737404) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 8707709954294892953608) (lf 22542605918217) (lf 22542605918217)) (lf 9076798001593970114710) (lf 2056315)) (node (node (lf 918828891648401540) (lf 126455381098598) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1532083) (lf 8707854071681992327180) (lf 1532083) (lf 1532083)) (lf 1843297) (lf 8658083937)) (node (node (lf 32437673631771) (lf 9150593972437638709312) (lf 32437673631771) (lf 32437673631771)) (node (lf 11658900736126696767516) (lf 8781695102167609573408) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 131407143297191) (lf 3359023)) (node (node (lf 10625756950164884652056) (lf 16577232932) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1728707) (lf 1071984262045827152) (lf 1728707) (lf 1728707)) (lf 139654017630382) (lf 3391869))) (node (node (node (lf 872488965) (lf 963877535526600768) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 8707908112678497615880) (lf 128104447385737) (lf 128104447385737)) (lf 14967087323) (lf 68726792364093)) (node (node (lf 88520417976457) (lf 8264843990133075312664) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515699) (lf 90170288537626) (lf 1515699) (lf 1515699)) (lf 70925010313249) (lf 141304358969537)) (node (node (lf 51129237069837) (lf 9150621013826612281444) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971885) (lf 108864268189756) (lf 139100905971885) (lf 139100905971885)) (lf 128108608659657) (lf 3408193)) (node (node (lf 123708011454617) (lf 2023504) (lf 123708011454617) (lf 123708011454617)) (lf 745551) (lf 2023669) (lf 13087637648))) (node (node (node (lf 13355786375) (lf 1008922877850550356) (lf 13355786375) (lf 13355786375)) (node (lf 15906218125) (lf 720652911562194956) (lf 15906218125) (lf 15906218125)) (lf 12839492374438441811996) (lf 139104664527069)) (node (node (lf 12147957893) (lf 9298275991627431346204) (lf 12147957893) (lf 12147957893)) (node (lf 4362543145) (lf 990876586591518746) (lf 4362543145) (lf 4362543145)) (lf 15504023779) (lf 3227913)) (node (node (lf 12684894365) (lf 12013633548) (lf 12684894365) (lf 12684894365)) (node (lf 4228243487) (lf 140750776959046) (lf 4228243487) (lf 4228243487)) (lf 8255299691) (lf 3244369)) (node (node (lf 95119098552483) (lf 990900781685899334) (lf 95119098552483) (lf 95119098552483)) (lf 129757137707148) (lf 8121131093) (lf 139651064135806))) (node (node (node (lf 110512261111941) (lf 810733704497758236) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953444521) (lf 8560136003903971360780) (lf 12953444521) (lf 12953444521)) (lf 69825498701911) (lf 141304358985951)) (node (node (lf 10671546503) (lf 117661167353942) (lf 10671546503) (lf 10671546503)) (node (lf 4094124059) (lf 122056528871456) (lf 4094124059) (lf 4094124059)) (lf 1099008067021611234) (lf 3277089)) (node (node (lf 122606352326807) (lf 846775146571595802) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575613) (lf 130857453863016) (lf 12953575613) (lf 12953575613)) (lf 1135037413930598572) (lf 3342701)) (node (node (lf 8412526040113556504708) (lf 76974940848136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6241820755) (lf 1040503) (lf 1144021518205829148)))) (node (node (node (node (lf 1106053) (lf 1135014320159031342) (lf 1106053) (lf 1106053)) (node (lf 10920940888539839889416) (lf 122054918258696) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8120967255) (lf 16980599019)) (node (node (lf 11745353873) (lf 1008905282241953844) (lf 11745353873) (lf 11745353873)) (node (lf 93091568025198314593337380) (lf 8781650055176219508748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53332690051105) (lf 70926889590849)) (node (node (lf 10404369013426366930962) (lf 9372062987713613070400) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187757) (lf 11006509092) (lf 106115557187757) (lf 106115557187757)) (lf 9076870068535266164902) (lf 3391797)) (node (node (lf 88521357631641) (lf 16577429564) (lf 88521357631641) (lf 88521357631641)) (node (lf 12027664488512300269574) (lf 9445732885811436437596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8657952873) (lf 3359103))) (node (node (node (lf 1122437) (lf 1035935129564659776) (lf 1122437) (lf 1122437)) (node (lf 128105521160329) (lf 5903651734897633214476) (lf 128105521160329) (lf 128105521160329)) (lf 14967070931) (lf 141304224768237)) (node (node (lf 1204243) (lf 109962706780188) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 103364428267546) (lf 2023609) (lf 2023609)) (lf 70925010214945) (lf 141304224555201)) (node (node (lf 51131384602653) (lf 12013600776) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697964) (lf 127555966140476) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136904835899561) (lf 3162439)) (node (node (lf 8265006124671624773776) (lf 16577708126) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 876635) (lf 2007219) (lf 107214867136570))) (node (node (node (lf 13355901063) (lf 1144037459110920259) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 8707583855704349605900) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 139103322218701) (lf 9445872513900345131228)) (node (node (lf 810733705035399300) (lf 1117002670025932840) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953526453) (lf 1153006175592775706) (lf 12953526453) (lf 12953526453)) (lf 15772442787) (lf 3244301)) (node (node (lf 121508719763613) (lf 135799081926668) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575583) (lf 15838576720) (lf 12953575583) (lf 12953575583)) (lf 16846266603) (lf 3195229)) (node (node (lf 125906229436579) (lf 135805256138832) (lf 125906229436579) (lf 125906229436579)) (lf 6375989319) (lf 7852564533) (lf 878294296783290396))) (node (node (node (lf 6198790635083801870468) (lf 954848892573876252) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611218065) (lf 122055186694156) (lf 11611218065) (lf 11611218065)) (lf 105785658228184424664121374) (lf 141304358756543)) (node (node (lf 1253401) (lf 138551888281724) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261234) (lf 140748226822176) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1099008066820260004) (lf 3309861)) (node (node (lf 10671579287) (lf 891811142845382682) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 140753461313646) (lf 141300197744801) (lf 141300197744801)) (lf 1135037413527748780) (lf 3482023)) (node (node (lf 6912548903) (lf 8781280757807751200776) (lf 6912548903) (lf 6912548903)) (lf 134155184283858) (lf 2023655) (lf 1008913530189774888)))) (node (node (node (node (lf 1204359) (lf 1116999922052169780) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 140746616209416) (lf 128104447402149) (lf 128104447402149)) (lf 8120868889) (lf 17114816731)) (node (node (lf 11678236816) (lf 1008911879311720512) (lf 11678236816) (lf 11678236816)) (node (lf 12416622757) (lf 8781713105571002810380) (lf 12416622757) (lf 12416622757)) (lf 70925010329681) (lf 8658034785)) (node (node (lf 981886983952629915) (lf 1035945575461994582) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021037) (lf 129753378816036) (lf 139100906021037) (lf 139100906021037)) (lf 66527500755045) (lf 3408183)) (node (node (lf 123708011454623) (lf 1112516663926652988) (lf 123708011454623) (lf 123708011454623)) (lf 963880284776317062) (lf 7315726417) (lf 3473791))) (node (node (node (lf 1351813) (lf 116561655914580) (lf 1351813) (lf 1351813)) (node (lf 163834346553390) (lf 693631313797922828) (lf 163834346553390) (lf 163834346553390)) (lf 16846119067) (lf 139105067180221)) (node (node (lf 10403111059) (lf 7084387479601361141788) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 10335420442) (lf 1564839) (lf 1564839)) (lf 141302345474209) (lf 1157564759124213952)) (node (node (lf 103914654638235) (lf 1112510063367127048) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808193998979228) (lf 8560280145480326545468) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1049465172316979368) (lf 3162443)) (node (node (lf 303139) (lf 16577822828) (lf 303139) (lf 303139)) (lf 1925325) (lf 2056403) (lf 116561319952468))) (node (node (node (lf 1188963496369373188) (lf 1135032463510175844) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564847) (lf 7305649320498383061004) (lf 1564847) (lf 1564847)) (lf 139103053652125) (lf 9335178535360133824700)) (node (node (lf 954862087519223940) (lf 837768498280611892) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953526441) (lf 8191093047033168429088) (lf 12953526441) (lf 12953526441)) (lf 64328745918501) (lf 3162395)) (node (node (lf 121508719730829) (lf 1112516660705427468) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325179) (lf 127558113624156) (lf 17114325179) (lf 17114325179)) (lf 1941613) (lf 3211615)) (node (node (lf 125906229469349) (lf 1071978769118249054) (lf 125906229469349) (lf 125906229469349)) (lf 184724396580942) (lf 16712114357) (lf 878307490923020316))) (node (node (node (lf 7379454317793767399556) (lf 1026913083681701928) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105564794618024) (lf 140746884644876) (lf 105564794618024) (lf 105564794618024)) (lf 122610245099679) (lf 9445881521099734106302)) (node (node (lf 10805780631) (lf 1135030262943416416) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 1153009474127659040) (lf 1548349) (lf 1548349)) (lf 108203214782563847118798886) (lf 3424553)) (node (node (lf 122608365592731) (lf 1071955127940530202) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197728417) (lf 1071965570347958342) (lf 141300197728417) (lf 141300197728417)) (lf 7449927727) (lf 3375481)) (node (node (lf 15503532199) (lf 8559982879317617229832) (lf 15503532199) (lf 15503532199)) (lf 5839052823) (lf 141303956283625) (lf 1135014319756378152))))) (node (node (node (node (node (lf 155653) (lf 123158389948512) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 7305649318299359805448) (lf 15503515783) (lf 15503515783)) (lf 1108007568553951382) (lf 1153058410315284664)) (node (node (lf 147336437276676) (lf 116559776448596) (lf 147336437276676) (lf 147336437276676)) (node (lf 434227) (lf 1152998479011381260) (lf 434227) (lf 434227)) (lf 1144037465621479582) (lf 8658083965)) (node (node (lf 12416393353) (lf 9298167918430513791028) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311925) (lf 8560289137286418513952) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777063) (lf 3260715)) (node (node (lf 53330676293663) (lf 16577200160) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545760) (lf 1062971565098647632) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139654017663206) (lf 3187075))) (node (node (node (lf 1597603) (lf 1116999922454822970) (lf 1597603) (lf 1597603)) (node (lf 11342749833) (lf 9445723832432693313544) (lf 11342749833) (lf 11342749833)) (lf 8255152219) (lf 70926889492573)) (node (node (lf 10805715081) (lf 1035953268285292644) (lf 10805715081) (lf 10805715081)) (node (lf 466983) (lf 720660608143589402) (lf 466983) (lf 466983)) (lf 6510321697) (lf 141304359002337)) (node (node (lf 33537319477275) (lf 1117018065336205412) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472877) (lf 8781641061171104284708) (lf 139101174472877) (lf 139101174472877)) (lf 7047258153) (lf 3309885)) (node (node (lf 123708011454621) (lf 13288529990) (lf 123708011454621) (lf 123708011454621)) (lf 127556839325832) (lf 1007733) (lf 107212988088350))) (node (node (node (lf 1122439) (lf 136352865214584) (lf 1122439) (lf 1122439)) (node (lf 15906218149) (lf 6936696424625011425292) (lf 15906218149) (lf 15906218149)) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 12147990675) (lf 1117002669220626460) (lf 12147990675) (lf 12147990675)) (node (lf 9076653869361316282518) (lf 130852219371546) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 140752589652128) (lf 3383707)) (node (node (lf 103914386186381) (lf 1112477078286237708) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341807) (lf 127556637229126) (lf 4228341807) (lf 4228341807)) (lf 7449976939) (lf 3342667)) (node (node (lf 55528894308389) (lf 17181335680) (lf 55528894308389) (lf 55528894308389)) (lf 15906611405) (lf 9224480056518695862450) (lf 126456924602470))) (node (node (node (lf 84122371432583) (lf 1144050657881211000) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745468585) (lf 9445471633052583362572) (lf 11745468585) (lf 11745468585)) (lf 9298154428528259072156) (lf 115457138711704186634616894)) (node (node (lf 14429659287) (lf 1135009372222488634) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 108862389141536) (lf 16711622809) (lf 16711622809)) (lf 134706081112293) (lf 3178785)) (node (node (lf 105014166282395) (lf 1071933685114978316) (lf 105014166282395) (lf 105014166282395)) (node (lf 70922862567457) (lf 129757271130206) (lf 70922862567457) (lf 70922862567457)) (lf 139104127590573) (lf 3408231)) (node (node (lf 8412526040113757855906) (lf 1071986465699643500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14698569875) (lf 16443547829) (lf 1026927927893983260)))) (node (node (node (node (lf 286739) (lf 139651064365182) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 108860778528776) (lf 31338833158153) (lf 31338833158153)) (lf 6510272597) (lf 8523849851)) (node (node (lf 918828892453732493) (lf 136350985748600) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1466531) (lf 8781641047976964751372) (lf 1466531) (lf 1466531)) (lf 6510338141) (lf 8658083905)) (node (node (lf 10404224882845128286226) (lf 9298167925027583557696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11658900734477227950108) (lf 9445777888822361391136) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 9076870068535266394310) (lf 3440943)) (node (node (lf 87046201075363972919820312) (lf 1112510065246175268) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1859779) (lf 1071986461069115472) (lf 1859779) (lf 1859779)) (lf 7449976937) (lf 3416479))) (node (node (node (lf 2483101701) (lf 1008911876090257472) (lf 2483101701) (lf 2483101701)) (node (lf 12416524425) (lf 8781695088973470040072) (lf 12416524425) (lf 12416524425)) (lf 14832853203) (lf 114852675792889672658419804)) (node (node (lf 9731940489) (lf 6862945485923151052828) (lf 9731940489) (lf 9731940489)) (node (lf 1564857) (lf 7305649328194964455450) (lf 1564857) (lf 1564857)) (lf 8657838161) (lf 141304358772929)) (node (node (lf 51131384569883) (lf 9372081032898448162936) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971869) (lf 12617121852) (lf 139100905971869) (lf 139100905971869)) (lf 128108608659625) (lf 3440961)) (node (node (lf 123708011454609) (lf 14765416540) (lf 123708011454609) (lf 123708011454609)) (lf 876623) (lf 2056437) (lf 107214061830190))) (node (node (node (lf 1237127) (lf 1026943873429831776) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 8117288045344570212364) (lf 103915460010125) (lf 103915460010125)) (lf 139103053766813) (lf 139104664527037)) (node (node (lf 14295670937) (lf 1008916278968844328) (lf 14295670937) (lf 14295670937)) (node (lf 8120705081) (lf 999883785980477466) (lf 8120705081) (lf 8120705081)) (lf 15369789603) (lf 3326217)) (node (node (lf 14832378013) (lf 9396215820) (lf 14832378013) (lf 14832378013)) (node (lf 8523341871) (lf 14764703824) (lf 8523341871) (lf 8523341871)) (lf 909419) (lf 3260753)) (node (node (lf 99517145063587) (lf 999907980940656710) (lf 99517145063587) (lf 99517145063587)) (lf 5436465223) (lf 8121131061) (lf 878287699444989976))) (node (node (node (lf 92919001391241) (lf 837755302262030364) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745435793) (lf 108861046964236) (lf 11745435793) (lf 11745435793)) (lf 69825498701855) (lf 141304358985919)) (node (node (lf 14429708439) (lf 123158725492832) (lf 14429708439) (lf 14429708439)) (node (lf 105016045559963) (lf 127554087092256) (lf 105016045559963) (lf 105016045559963)) (lf 9003074085041039229092) (lf 3326241)) (node (node (lf 12819112095) (lf 1112492472388780058) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744829) (lf 140753058660456) (lf 141300197744829) (lf 141300197744829)) (lf 1067481769849749676) (lf 3285391)) (node (node (lf 8412526040113757855876) (lf 8117197971152999383048) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7852499029) (lf 974951) (lf 1116999920575774750)))) (node (node (node (node (lf 1204357) (lf 878307492533633076) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440712) (lf 127552476479496) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 6510272537) (lf 16980599003)) (node (node (lf 95668115996806) (lf 109963646206010) (lf 95668115996806) (lf 95668115996806)) (node (lf 11363716799950966136882) (lf 8707908114877520871436) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 6510338129) (lf 8658067553)) (node (node (lf 102815008792731) (lf 9372081002112122585152) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665325) (lf 120957285662756) (lf 103916399665325) (lf 103916399665325)) (lf 9076870067985174806694) (lf 3424565)) (node (node (lf 123705863954589) (lf 891816092325429308) (lf 123705863954589) (lf 123705863954589)) (lf 12027736546106338197510) (lf 7449944145) (lf 3383707))) (node (node (node (lf 11074084997) (lf 1116999922857476160) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 6051225687487578062860) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 16846151899) (lf 141304224768221)) (node (node (lf 1237139) (lf 954857689472204828) (lf 1237139) (lf 1237139)) (node (lf 1564851) (lf 8117414153830718210074) (lf 1564851) (lf 1564851)) (lf 141302345490653) (lf 141303956119745)) (node (node (lf 51131384569869) (lf 16577003528) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697948) (lf 129754989428796) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136904835670185) (lf 3211591)) (node (node (lf 8265006124671624741008) (lf 15570722920) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1486246157188972610) (lf 2056439) (lf 105562780491840))) (node (node (node (lf 13356032135) (lf 1144037463741677664) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 8781370831999322030092) (lf 1433647) (lf 1433647)) (lf 139103322218653) (lf 9445872513900345131196)) (node (node (lf 954848893111255172) (lf 8486529186987256873000) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416622761) (lf 8560280126788628873242) (lf 12416622761) (lf 12416622761)) (lf 8634112179769926238370) (lf 3260685)) (node (node (lf 12684861581) (lf 990890333708189708) (lf 12684861581) (lf 12684861581)) (node (lf 17114341567) (lf 15972810832) (lf 17114341567) (lf 17114341567)) (lf 16040943843) (lf 3277149)) (node (node (lf 99517413531813) (lf 1112516666074136668) (lf 99517413531813) (lf 99517413531813)) (lf 7449731143) (lf 16980582645) (lf 107213927710748))) (node (node (node (lf 7379382255801213173892) (lf 963856091828633628) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953428113) (lf 127552744914956) (lf 12953428113) (lf 12953428113)) (lf 105785658228184424395685918) (lf 140204578824415)) (node (node (lf 18143619768329) (lf 1008922876307046484) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150620029082) (lf 990879885126402080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1099008067021611172) (lf 3326245)) (node (node (lf 122606218076311) (lf 1112510064575086618) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953559225) (lf 999907975236288582) (lf 12953559225) (lf 12953559225)) (lf 1957999) (lf 3391859)) (node (node (lf 6912598055) (lf 9445363544462503018504) (lf 6912598055) (lf 6912598055)) (lf 1761367) (lf 2023639) (lf 1026927928699289640)))) (node (node (node (node (lf 1335431) (lf 1135014320561684532) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 891787498379329544) (lf 11342766217) (lf 11342766217)) (lf 8120967193) (lf 17114816699)) (node (node (lf 11678236806) (lf 123158725263456) (lf 11678236806) (lf 11678236806)) (node (lf 12685058213) (lf 9445795892225754628108) (lf 12685058213) (lf 12685058213)) (lf 53332689952801) (lf 8658034753)) (node (node (lf 981886983818403986) (lf 1117010368754810966) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557138605) (lf 130852890460196) (lf 106115557138605) (lf 106115557138605)) (lf 57731273498665) (lf 3424567)) (node (node (lf 106113677893785) (lf 1062952878165819452) (lf 106113677893785) (lf 106113677893785)) (lf 1035937878814244998) (lf 8657936465) (lf 3539327))) (node (node (node (lf 1105927) (lf 117661167542358) (lf 1105927) (lf 1105927)) (node (lf 163834346553378) (lf 8117261023746805940236) (lf 163834346553378) (lf 163834346553378)) (lf 1810525) (lf 139105067049149)) (node (node (lf 14161207443) (lf 900822190524940316) (lf 14161207443) (lf 14161207443)) (node (lf 1564823) (lf 120956614574106) (lf 1564823) (lf 1564823)) (lf 140752589668572) (lf 1157564758855778496)) (node (node (lf 121506840682651) (lf 1112516660436992008) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592315) (lf 8707854098070271393852) (lf 4362592315) (lf 4362592315)) (lf 9150634525732254580904) (lf 3195211)) (node (node (lf 11208532131) (lf 15972810803) (lf 11208532131) (lf 11208532131)) (lf 1794243) (lf 2056371) (lf 117660831580246))) (node (node (node (lf 1188972292462395396) (lf 1117019164512288870) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16040583343) (lf 738667310071709708) (lf 16040583343) (lf 16040583343)) (lf 9298167940976811344076) (lf 9445872510601273245884)) (node (node (lf 954862087519273092) (lf 864790096044884020) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12953526425) (lf 103364830920736) (lf 12953526425) (lf 12953526425)) (lf 107598678076773038304280612) (lf 3195163)) (node (node (lf 8117414157133615939724) (lf 1062947927746248716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819226783) (lf 129757136912476) (lf 12819226783) (lf 12819226783)) (lf 8389501029) (lf 3277151)) (node (node (lf 125905424130181) (lf 1112519964743286878) (lf 125905424130181) (lf 125905424130181)) (lf 14430150867) (lf 16980549861) (lf 109964250284060))) (node (node (node (lf 1155085) (lf 1035920282936459304) (lf 1155085) (lf 1155085)) (node (lf 95669055717520) (lf 891789697402585100) (lf 95669055717520) (lf 95669055717520)) (lf 140202699612319) (lf 9445881521099733975230)) (node (node (lf 10268893321) (lf 1144037462198173792) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026805) (lf 8191345248612301635616) (lf 35738222026805) (lf 35738222026805)) (lf 131407277777123) (lf 3457321)) (node (node (lf 14966579351) (lf 1112519960179884058) (lf 14966579351) (lf 14966579351)) (node (lf 12953526433) (lf 1153030364848586822) (lf 12953526433) (lf 12953526433)) (lf 8523735087) (lf 3408249)) (node (node (lf 11745419427) (lf 8707556831907562078216) (lf 11745419427) (lf 11745419427)) (lf 122609976631495) (lf 136905641238713) (lf 107214464712756))))) (node (node (node (node (node (lf 155655) (lf 125357413204068) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 8707601867903835865096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1108003719927611542) (lf 1121531563521933496)) (node (node (lf 774704907479523460) (lf 123156846215264) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 483379) (lf 8191345237617185357836) (lf 483379) (lf 483379)) (lf 1144037465621446814) (lf 8658083961)) (node (node (lf 101715631349897) (lf 8265006138411358617658) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570810909) (lf 9445732852826087604256) (lf 68723570810909) (lf 68723570810909)) (lf 128108608413863) (lf 3309867)) (node (node (lf 53330676293657) (lf 1112510064977739808) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 1071978764487606352) (lf 581699) (lf 581699)) (lf 131407344877742) (lf 3219847))) (node (node (node (lf 873787397950718084) (lf 1144021520219095098) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637749925) (lf 8560289124092278980616) (lf 15637749925) (lf 15637749925)) (lf 6241869851) (lf 70926889492541)) (node (node (lf 1187977) (lf 1117018061578109028) (lf 1187977) (lf 1187977)) (node (lf 516135) (lf 8117288053041151606810) (lf 516135) (lf 516135)) (lf 70925010313297) (lf 141304359002305)) (node (node (lf 51129505521691) (lf 1117019164847833190) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472861) (lf 9445723847825856102436) (lf 139101174472861) (lf 139101174472861)) (lf 8121032745) (lf 3350935)) (node (node (lf 106113677861009) (lf 16577511494) (lf 106113677861009) (lf 106113677861009)) (lf 127556839325832) (lf 1007715) (lf 107213659177000))) (node (node (node (lf 10134560903) (lf 138551888470140) (lf 10134560903) (lf 10134560903)) (node (lf 12684992653) (lf 87970325725196) (lf 12684992653) (lf 12684992653)) (lf 12839366271999406669852) (lf 141304224653501)) (node (node (lf 14295670931) (lf 9298167905236374257692) (lf 14295670931) (lf 14295670931)) (node (lf 4362543157) (lf 140747824168986) (lf 4362543157) (lf 4362543157)) (lf 6913040483) (lf 3178761)) (node (node (lf 121508719730843) (lf 1112492471449255948) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341791) (lf 129755660517446) (lf 4228341791) (lf 4228341791)) (lf 893035) (lf 3178833)) (node (node (lf 10773348921001831055364) (lf 17181892736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 14832738445) (lf 8389599349) (lf 136352529252472))) (node (node (node (lf 92919001325703) (lf 1144052856904466556) (lf 92919001325703) (lf 92919001325703)) (node (lf 12953444525) (lf 103363488743436) (lf 12953444525) (lf 12953444525)) (lf 9298167940976408625308) (lf 115457138711701987074490430)) (node (node (lf 10671546515) (lf 1135012670757371968) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 10738073632) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 130307766132901) (lf 3211553)) (node (node (lf 122606352326811) (lf 1112519959240359948) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806492703664705601592) (lf 130856782774366) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 130307497500845) (lf 3195245)) (node (node (lf 8412490009117514285188) (lf 5682227753418909384712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8043744303020015894674) (lf 16443416757) (lf 1116999920441557020)))) (node (node (node (node (lf 548883) (lf 109964250431534) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 9127460872) (lf 57727112224777) (lf 57727112224777)) (lf 8120885333) (lf 8389615675)) (node (node (lf 918828892453707908) (lf 138550009004156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466515) (lf 8560289126291302236172) (lf 1466515) (lf 1466515)) (lf 53332690051153) (lf 70927023611969)) (node (node (lf 10404368998033204142098) (lf 9371954901322555981888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11658900736126696718364) (lf 103365099356196) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 9076870068535266394278) (lf 3457327)) (node (node (lf 10625756967207516225564) (lf 1062939679261089828) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630279) (lf 1153052355081388112) (lf 1630279) (lf 1630279)) (lf 8657952877) (lf 3441021))) (node (node (node (lf 2483134469) (lf 1008913531800387648) (lf 2483134469) (lf 2483134469)) (node (lf 15637881001) (lf 9445777875628221857800) (lf 15637881001) (lf 15637881001)) (lf 16846135515) (lf 114852675792889672658419772)) (node (node (lf 10805715085) (lf 900812294920142876) (lf 10805715085) (lf 10805715085)) (node (lf 1515687) (lf 738675006653104154) (lf 1515687) (lf 1515687)) (lf 6510223393) (lf 141304224751841)) (node (node (lf 33537319477261) (lf 806221308240166920) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905906333) (lf 120958896275516) (lf 139100905906333) (lf 139100905906333)) (lf 136904835915977) (lf 3522881)) (node (node (lf 7084274890716363292816) (lf 16577691740) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 745539) (lf 2007267) (lf 107214464483380))) (node (node (node (lf 1368199) (lf 1117015865977405536) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 8191075021639542636556) (lf 130304812884133) (lf 130304812884133)) (lf 139103322218709) (lf 139104664395965)) (node (node (lf 12147990661) (lf 1026930677478359080) (lf 12147990661) (lf 12147990661)) (node (lf 8120639529) (lf 1044919782925271066) (lf 8120639529) (lf 8120639529)) (lf 15772475619) (lf 3178765)) (node (node (lf 103914654638221) (lf 16577036300) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575611) (lf 14898937936) (lf 12953575611) (lf 12953575611)) (lf 16040960235) (lf 3342673)) (node (node (lf 125905424130211) (lf 1062958375723958342) (lf 125905424130211) (lf 125905424130211)) (lf 6376005711) (lf 8389566565) (lf 109964250251288))) (node (node (node (lf 110511187435657) (lf 864776900026302492) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953444497) (lf 9395896332) (lf 12953444497) (lf 12953444497)) (lf 105785658228184424664186958) (lf 141304358887647)) (node (node (lf 14429642887) (lf 125357748748388) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 129753110380576) (lf 138001394393243) (lf 138001394393243)) (lf 1062977070778040484) (lf 3195173)) (node (node (lf 14966595743) (lf 12013748250) (lf 14966595743) (lf 14966595743)) (node (lf 12953575585) (lf 130857722298476) (lf 12953575585) (lf 12953575585)) (lf 1135037413930401964) (lf 3375473)) (node (node (lf 1368103) (lf 8190984947447971807240) (lf 1368103) (lf 1368103)) (lf 14832804051) (lf 2040055) (lf 878307491728326696)))) (node (node (node (node (lf 1335429) (lf 109964250480692) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378424328) (lf 129751499767816) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 8120967253) (lf 16980598971)) (node (node (lf 10604380294) (lf 1008908580776837178) (lf 10604380294) (lf 10604380294)) (node (lf 11363716797751741530148) (lf 8781695091172493295628) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 8657838175) (lf 8658067521)) (node (node (lf 837756402579759250) (lf 1008922878186094676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021045) (lf 122056797306916) (lf 139100906021045) (lf 139100906021045)) (lf 1908841) (lf 3473717)) (node (node (lf 106113677910169) (lf 990895284127760444) (lf 106113677910169) (lf 106113677910169)) (lf 127008023060679) (lf 8657952849) (lf 3408255))) (node (node (node (lf 1155205) (lf 1135014321366990912) (lf 1155205) (lf 1155205)) (node (lf 163831125229602) (lf 6936669403027247153164) (lf 163831125229602) (lf 163831125229602)) (lf 14967070875) (lf 141304224768189)) (node (node (lf 1269907) (lf 1008900885000749084) (lf 1269907) (lf 1269907)) (node (lf 1466535) (lf 8560136011600552755226) (lf 1466535) (lf 1466535)) (lf 123710025212065) (lf 1157564759124410592)) (node (node (lf 10805813403) (lf 891811141637423112) (lf 10805813403) (lf 10805813403)) (node (lf 9298023808194401632412) (lf 130854501072956) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117020816129425608) (lf 3227975)) (node (node (lf 8265006124671490523280) (lf 16577790056) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1679555) (lf 2023651) (lf 107215269789760))) (node (node (node (lf 1122313) (lf 1035953271707844708) (lf 1122313) (lf 1122313)) (node (lf 1360147564766552102) (lf 9445453618654073847820) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 139103053717709) (lf 9445872513900345000124)) (node (node (lf 954862087519273106) (lf 9150611973642008690728) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622745) (lf 90170691190816) (lf 12416622745) (lf 12416622745)) (lf 1876069) (lf 3293453)) (node (node (lf 14832345229) (lf 1112510063635562508) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 17180917840) (lf 12819325103) (lf 12819325103)) (lf 16846282987) (lf 3342685)) (node (node (lf 95119098552453) (lf 1062970470351863900) (lf 95119098552453) (lf 95119098552453)) (lf 7449862223) (lf 16712114405) (lf 878300893853155356))) (node (node (node (lf 7379454313395251101828) (lf 1008892088102420508) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12953395345) (lf 129751768203276) (lf 12953395345) (lf 12953395345)) (lf 123710025162911) (lf 140203773386943)) (node (node (lf 31338296188937) (lf 1135023665873649748) (lf 31338296188937) (lf 31338296188937)) (node (lf 1126003273486450842) (lf 999887084515360800) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1892455) (lf 3375401)) (node (node (lf 12819095707) (lf 1112516661644951578) (lf 12819095707) (lf 12819095707)) (node (lf 12953559201) (lf 1044943972181082182) (lf 12953559201) (lf 12953559201)) (lf 8523735147) (lf 3539315)) (node (node (lf 11342766243) (lf 84671522357256) (lf 11342766243) (lf 11342766243)) (lf 5839151175) (lf 8658034793) (lf 1035935127954047016)))) (node (node (node (node (lf 1597575) (lf 1144021519816441908) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 1071931485487497224) (lf 15637749927) (lf 15637749927)) (lf 1794139) (lf 16846250171)) (node (node (lf 9731940489) (lf 126457260146790) (lf 9731940489) (lf 9731940489)) (node (lf 16443220149) (lf 9445804899425009385484) (lf 16443220149) (lf 16443220149)) (lf 70925010329633) (lf 70926620958785)) (node (node (lf 981886983952621714) (lf 1144031966519083094) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557138589) (lf 140748495257636) (lf 106115557138589) (lf 106115557138589)) (lf 8121032807) (lf 3522871)) (node (node (lf 123705863938201) (lf 1071960077420576828) (lf 123705863938201) (lf 123705863938201)) (lf 1035945575395639430) (lf 8657903697) (lf 107212585435160))) (node (node (node (lf 1543577607) (lf 123158725681248) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966965370914) (lf 8191048000041778364428) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 68725987057749) (lf 141304224719085)) (node (node (lf 14161240211) (lf 8264979100320919928860) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 122056126218266) (lf 2023615) (lf 2023615)) (lf 123709958095008) (lf 1157563659344150720)) (node (node (lf 10537361549) (lf 1071955126732570632) (lf 10537361549) (lf 10537361549)) (node (lf 4362592303) (lf 13288210502) (lf 4362592303) (lf 4362592303)) (lf 1117020816129196200) (lf 3244363)) (node (node (lf 15235063971) (lf 15973376110) (lf 15235063971) (lf 15235063971)) (lf 1925315) (lf 1859795) (lf 123154966773827))) (node (node (node (lf 9740061028098481635332) (lf 1135033563021803622) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1958063) (lf 8117306059743079727116) (lf 1958063) (lf 1958063)) (lf 8265136760400524181660) (lf 2089087)) (node (node (lf 10268893331) (lf 1135006073687605300) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 8117414157129253093408) (lf 16711688377) (lf 16711688377)) (lf 130307766132963) (lf 3277083)) (node (node (lf 1302559) (lf 1112518859728715788) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 130856648556636) (lf 17114325167) (lf 17114325167)) (lf 1639378441399517284) (lf 3318163)) (node (node (lf 125906229502117) (lf 1112518865902731368) (lf 125906229502117) (lf 125906229502117)) (lf 14698586323) (lf 16980549845) (lf 954870333855924252))) (node (node (node (lf 147336437276676) (lf 98967590404148) (lf 147336437276676) (lf 147336437276676)) (node (lf 105564794618000) (lf 990868890010124300) (lf 105564794618000) (lf 105564794618000)) (lf 140202699579551) (lf 9445881518900173848766)) (node (node (lf 88520954929289) (lf 1144050656337707128) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026781) (lf 8560280130087163756576) (lf 35738222026781) (lf 35738222026781)) (lf 128108608643271) (lf 3162411)) (node (node (lf 14966841503) (lf 1112492472791433248) (lf 14966841503) (lf 14966841503)) (node (lf 17248559289) (lf 8781650087062056714310) (lf 17248559289) (lf 17248559289)) (lf 131407411994799) (lf 3424633)) (node (node (lf 15503515811) (lf 8781343808202534502408) (lf 15503515811) (lf 15503515811)) (lf 118211661586583) (lf 141303956185273) (lf 107214867365946))))) (node (node (node (node (node (lf 286727) (lf 136352529481848) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 103363220307976) (lf 1384489) (lf 1384489)) (lf 1108007568553853078) (lf 1153058410315186360)) (node (node (lf 918820095555379332) (lf 125355869470820) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1482931) (lf 8560280119092047478796) (lf 1482931) (lf 1482931)) (lf 1144036915530088606) (lf 70927023808577)) (node (node (lf 828750302635278472) (lf 9298167921729048674362) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11658630518499585720348) (lf 8707908125872637149216) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 131407143526599) (lf 3326251)) (node (node (lf 10625612834976808796184) (lf 12013830180) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1630403) (lf 1153043558988234832) (lf 1630403) (lf 1630403)) (lf 139654017663150) (lf 3375485))) (node (node (node (lf 1089541) (lf 109964250579008) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 8707863076682223829000) (lf 128105521160357) (lf 128105521160357)) (lf 6376087579) (lf 70926889361469)) (node (node (lf 1319057) (lf 774704908015468568) (lf 1319057) (lf 1319057)) (node (lf 93696104730989123072213014) (lf 8560009910810986151962) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 53332555735073) (lf 141304358969569)) (node (node (lf 33537051025421) (lf 9372063005305799114848) (lf 33537051025421) (lf 33537051025421)) (node (lf 103915996946589) (lf 8707863092075386617892) (lf 103915996946589) (lf 103915996946589)) (lf 136904835916005) (lf 3375425)) (node (node (lf 123705863905425) (lf 1466448) (lf 123705863905425) (lf 123705863905425)) (lf 15570903176) (lf 111830139851395718072385586) (lf 11543904323))) (node (node (node (lf 11208302727) (lf 139651400097918) (lf 11208302727) (lf 11208302727)) (node (lf 15906349229) (lf 7305631306099873546252) (lf 15906349229) (lf 15906349229)) (lf 12839492374438441861148) (lf 141304224522429)) (node (node (lf 12147990681) (lf 9371954881531346681884) (lf 12147990681) (lf 12147990681)) (node (lf 8120639541) (lf 891797393983979546) (lf 8120639541) (lf 8120639541)) (lf 7181492323) (lf 3211529)) (node (node (lf 10805813389) (lf 9395658764) (lf 10805813389) (lf 10805813389)) (node (lf 8523341883) (lf 130855172161606) (lf 8523341883) (lf 8523341883)) (lf 7449960547) (lf 3211601)) (node (node (lf 10773348927598900822020) (lf 108863664291910) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 15906480269) (lf 8121131109) (lf 138551552508028))) (node (node (node (lf 110511187370119) (lf 94568470151196) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468561) (lf 8117414146134136815628) (lf 11745468561) (lf 11745468561)) (lf 1826911) (lf 141304358985967)) (node (node (lf 14429642899) (lf 116561655726164) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 120957017227296) (lf 1531963) (lf 1531963)) (lf 134706081079461) (lf 3244321)) (node (node (lf 10805829783) (lf 1153019920293822476) (lf 10805829783) (lf 10805829783)) (node (lf 11806492703664705568800) (lf 129757942218856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1135037413930598604) (lf 3309933)) (node (node (lf 8412526037914533249156) (lf 6051162634893771505672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1744981) (lf 991351) (lf 1135014318951071772)))) (node (node (node (node (lf 548899) (lf 1116999921649516590) (lf 548899) (lf 548899)) (node (lf 10920940896786378440740) (lf 120955406614536) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 5839167513) (lf 17114833147)) (node (node (lf 10671497351) (lf 139649520631934) (lf 10671497351) (lf 10671497351)) (node (lf 1482805) (lf 8707863078881247084556) (lf 1482805) (lf 1482805)) (lf 70925010329693) (lf 8658067577)) (node (node (lf 10404369013426501156891) (lf 9298276011418640646208) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 108862657576996) (lf 106115557187765) (lf 106115557187765)) (lf 9076843046387410583718) (lf 3375413)) (node (node (lf 10625756967207516209176) (lf 12617932860) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12027736550504854511682) (lf 8560289170271767347292) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7449976913) (lf 3539325))) (node (node (node (lf 9463472261) (lf 1026927930309902400) (lf 9463472261) (lf 9463472261)) (node (lf 15637749897) (lf 8781713103371979554824) (lf 15637749897) (lf 15637749897)) (lf 14832853147) (lf 114852675792889672658288700)) (node (node (lf 10805715081) (lf 837764099160358940) (lf 10805715081) (lf 10805715081)) (node (lf 1515671) (lf 8707601877799440515098) (lf 1515671) (lf 1515671)) (lf 8657838113) (lf 141304224751809)) (node (node (lf 51129505521677) (lf 806229004821676040) (lf 51129505521677) (lf 51129505521677)) (node (lf 7084401006900703232156) (lf 122058407919676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136904835899593) (lf 3547567)) (node (node (lf 8265006124671624773784) (lf 14899634270) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 876611) (lf 2007251) (lf 102264245608506))) (node (node (node (lf 1630343) (lf 1135030264486920288) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 8560009903114404757516) (lf 130303739076749) (lf 130303739076749)) (lf 123709890928797) (lf 139104127525053)) (node (node (lf 14295670941) (lf 1035937876733116456) (lf 14295670941) (lf 14295670941)) (node (lf 8120639513) (lf 1071941381092147226) (lf 8120639513) (lf 8120639513)) (lf 15504007331) (lf 3195149)) (node (node (lf 121506840682637) (lf 891811141905858572) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575599) (lf 15570108496) (lf 12953575599) (lf 12953575599)) (lf 15906726115) (lf 3178845)) (node (node (lf 99517413499043) (lf 1071965574978715718) (lf 99517413499043) (lf 99517413499043)) (lf 7449747535) (lf 8389566517) (lf 1008913529116033048))) (node (node (node (lf 110512261243017) (lf 109961632940060) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953428137) (lf 120955675049996) (lf 12953428137) (lf 12953428137)) (lf 105784551419033653416149022) (lf 141304358887615)) (node (node (lf 7895918115861830975622) (lf 136352865026168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295844221082) (lf 130852622024736) (lf 855787295844221082) (lf 855787295844221082)) (lf 1099005867797004452) (lf 3227941)) (node (node (lf 122608365609119) (lf 16577151002) (lf 122608365609119) (lf 122608365609119)) (node (lf 17248559295) (lf 140753327095916) (lf 17248559295) (lf 17248559295)) (lf 9298226494919463764140) (lf 3457393)) (node (node (lf 3154452519) (lf 8559919828922833928200) (lf 3154452519) (lf 3154452519)) (lf 16443482325) (lf 2089207) (lf 109964250382376)))) (node (node (node (node (lf 1597573) (lf 1008913530995081268) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 130851011411976) (lf 11342766245) (lf 11342766245)) (lf 6510256153) (lf 17114816747)) (node (node (lf 11678122118) (lf 1135009370343440442) (lf 11678122118) (lf 11678122118)) (node (lf 103916265447589) (lf 9445777877827245113356) (lf 103916265447589) (lf 103916265447589)) (lf 6510338081) (lf 70926889394241)) (node (node (lf 981871590655615122) (lf 1008923977697722454) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399599773) (lf 127554355527716) (lf 103916399599773) (lf 103916399599773)) (lf 7047274597) (lf 3359031)) (node (node (lf 123705863954585) (lf 1112510066856788028) (lf 123705863954585) (lf 123705863954585)) (lf 127007083520135) (lf 8657936489) (lf 3441023))) (node (node (node (lf 11074117765) (lf 1144021520621748288) (lf 11074117765) (lf 11074117765)) (node (lf 163834346455074) (lf 84671790792716) (lf 163834346455074) (lf 163834346455074)) (lf 14698569883) (lf 139105067180253)) (node (node (lf 1728659) (lf 1135001674567352348) (lf 1728659) (lf 1728659)) (node (lf 1466519) (lf 108861986488346) (lf 1466519) (lf 1466519)) (lf 141302345490593) (lf 1157564759124410560)) (node (node (lf 88521223397517) (lf 990890333439754248) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298010295745849426076) (lf 140750105870396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1117020816129425576) (lf 3260743)) (node (node (lf 1335331) (lf 15839158380) (lf 1335331) (lf 1335331)) (lf 1794253) (lf 2023603) (lf 13423370384))) (node (node (node (lf 9740061028098481635332) (lf 1117018065000661092) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433767) (lf 90169349013516) (lf 1433767) (lf 1433767)) (lf 139103053717661) (lf 9445872513899808129212)) (node (node (lf 954862087250788484) (lf 9150620980841263448104) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711622837) (lf 738678305187987488) (lf 16711622837) (lf 16711622837)) (lf 59930430971941) (lf 3326221)) (node (node (lf 14832607389) (lf 1112511163147206668) (lf 14832607389) (lf 14832607389)) (node (lf 12819325087) (lf 122060555403356) (lf 12819325087) (lf 12819325087)) (lf 1126030764565946594) (lf 3162463)) (node (node (lf 125905692598437) (lf 1071977669606621276) (lf 125905692598437) (lf 125905692598437)) (lf 6510223439) (lf 16712114389) (lf 878304192388087836))) (node (node (node (lf 7379454317793767399558) (lf 1116978479159509020) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 864786797510852752) (lf 130851279847436) (lf 864786797510852752) (lf 864786797510852752)) (lf 140202833862815) (lf 9445881521099734106334)) (node (node (lf 2214797321) (lf 1117015864433901664) (lf 2214797321) (lf 2214797321)) (node (lf 1126004372998078618) (lf 1071944679627030560) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 61029942616135) (lf 3408169)) (node (node (lf 14966579355) (lf 1062947928685772826) (lf 14966579355) (lf 14966579355)) (node (lf 17248559293) (lf 1062958370958999622) (lf 17248559293) (lf 17248559293)) (lf 8523735143) (lf 3252619)) (node (node (lf 11342766215) (lf 693629114774667272) (lf 11342766215) (lf 11342766215)) (lf 6376054855) (lf 113643749955258445950943288) (lf 1116999921246863400)))) (node (node (node (node (lf 1335443) (lf 109964250529850) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 8707854069482969071624) (lf 128104447402121) (lf 128104447402121)) (lf 6376104027) (lf 9372081034554964132026)) (node (node (lf 10805715085) (lf 136352864796792) (lf 10805715085) (lf 10805715085)) (node (lf 16443154597) (lf 6936696432321592819738) (lf 16443154597) (lf 16443154597)) (lf 6510321745) (lf 8657838145)) (node (node (lf 1286173) (lf 1117015866312949856) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 8191246171619522560036) (lf 139101174472885) (lf 139101174472885)) (lf 7047274537) (lf 3178813)) (node (node (lf 106113677893777) (lf 13288128563) (lf 106113677893777) (lf 106113677893777)) (lf 15570903238) (lf 1657395038999380072) (lf 85771571191836))) (node (node (node (lf 2617319431) (lf 125357748936804) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 8559982881516640485388) (lf 12684992677) (lf 12684992677)) (lf 53332555767837) (lf 141304224719069)) (node (node (lf 12147957907) (lf 9371783744745506291740) (lf 12147957907) (lf 12147957907)) (node (lf 1368215) (lf 127553684439066) (lf 1368215) (lf 1368215)) (lf 1153045214564941984) (lf 3318163)) (node (node (lf 12684861595) (lf 806229005090111500) (lf 12684861595) (lf 12684861595)) (node (lf 4362592287) (lf 120959567364166) (lf 4362592287) (lf 4362592287)) (lf 1117020815994978472) (lf 3260747)) (node (node (lf 1017911383462019235) (lf 15972884590) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1925339) (lf 1859763) (lf 123158389719136))) (node (node (node (lf 1188972293469052934) (lf 1144040762276560998) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16040452263) (lf 8191093036038052151308) (lf 16040452263) (lf 16040452263)) (lf 9298167940976811344028) (lf 70927023726687)) (node (node (lf 10671562903) (lf 864793394579767354) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 8560136014899087638560) (lf 12416524441) (lf 12416524441)) (lf 128108474425509) (lf 3293467)) (node (node (lf 52229017165851) (lf 1071933684510515212) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 140752253354076) (lf 17114325151) (lf 17114325151)) (lf 139104127639781) (lf 3391845)) (node (node (lf 125906229436549) (lf 1112519965414375528) (lf 125906229436549) (lf 125906229436549)) (lf 14698602707) (lf 16980549813) (lf 963877533110681628))) (node (node (node (lf 17985282052) (lf 102266125287482) (lf 17985282052) (lf 17985282052)) (node (lf 105564794585232) (lf 999876089399083020) (lf 105564794585232) (lf 105564794585232)) (lf 1144037465621479638) (lf 9408965512754617893054)) (node (node (lf 10805780617) (lf 8264979113515059462196) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311931) (lf 8707854082677108604960) (lf 68723839311931) (lf 68723839311931)) (lf 128108608643239) (lf 3195179)) (node (node (lf 8191210140627843104918) (lf 10737836064) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695649) (lf 999920069864292432) (lf 141300197695649) (lf 141300197695649)) (lf 140203773485231) (lf 3449251)) (node (node (lf 11745419399) (lf 87970057289736) (lf 11745419399) (lf 11745419399)) (lf 122609976533143) (lf 1153058410315284712) (lf 107215270019136))))))
set_option maxRecDepth 524288 in
private def p21852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3092657c25d0b0932b661080a706da09a4161804b012532ae0a580ff03691b3e3c286ce994303fc6504ca986f60112653c03903c91b3e367807e808b011402382c2994332840694ca58e8e328e3c286cf0101328600c80708deb1bd41074c9f805e021a365c14b10dd01e639286ca80ef01dc0088078993b176c3294c49875230ae314844697530104615418f81ee128c0c74719808228ea153c2a70b4e2ea438c41eb875231220f1c227058500560f5801503c5326e026825f012d326616980d0992f05c41614c738856170a5c2c00b02212dce5b983d107a62e12551caa3025a31ca551ca49024e2a8a397c6bf0dbd1c76153872f0e39317635c8c5d0d751b6e3c286da992b10d456ec0b502392ace559812b02622a8a559caf302462b2254fc01f01ad299e2fc86bc94870e8429c48e185d2238251aca9f148628d40928a66953f2a7c090812f15652a7e56e8129153d324e3638c918f0a1b3a647c995132e0b0a646c3890781322e5968623166d32260208029154b2a9403e42f385120bca643c019012932160b08c3c9907186433d46d980521b62640c04318ff00c40384c7d8cde09842c34aa58d9e1e143638a3b81ee0162518ca31025a048c0988a3a94632a94099812b14612a965258127154931ee1d4862718f312a42234c778b86319c1c583c08ee71dcc2d34c7185d20ea46384c758222002c11d4c73824628e2638c309021e2e9438f4c5182463142637c0f7000131b60af8c37892e018607b818880bf05dc61b400180c2000402f4bd581be2f52635c6d30dd2063a607c5f3181d0bc614482f098d3010c04e8096983710a460d46eb8e4a1baa3c7c5f30f1d319e2aa85530b85312662482e90e06319636e810e98c7079c14c82c296e72df45bc83d516e52df61e783cd16f9318601083c098bf19b42c34c5d8ba6196262dc61505e1315e1c585c2826f04dc62b808698b3123c2234c498756312262bc3b7022d3156129823698a70f9c06b47218ed61c82628c2e906111b5e39286d6989f049c0404c4d8cce161a374c76b0dd11d463c28750880b17cc2024c4b813e30d4008809498930ba411c4c478852120a621c4290cda310a622c429188712cc2414c418086027404a4c3f8262111a61ec0b50cb530ee02180a3012930e60968080986f02d421a8116986b0f1404f814f010d30ce014807e986317cc2f7847e8b7f0ad42df850c985f0ee4616c5010b091b6603e86cd0d9e1e0c3c286d90d8e0434002805a8bf717ec2e14c2b8052016a36ec76b0db919062568a448c6b127c2568ae686ff18d432085c286e30dc41bf82c298530ed4613c28d05160092612c16d090112862508c250926127c5c84c2589422e042458b868943125425584a116fd308e1e3808c9843059c0b582c283ab07c40ea47678eba1d9a60fc0e708051c5e2f783590e2d19ee2f7867a983b182c2f486830af61982177c28905dd306e25a846098331b5c2a287250e871d0c1d94c1780fe0f6460ac6d70e4a1d32177c35705dd180e2f68602979b17b45e646c98eee1b22303c5ed0c0d1d963c28764975b17b45d647298e520a4a609c2e317591e463c9879098232e943664bcd8a662f32607c0eb0f1f0f6c202477f8eae1e0c3a2472d8e5a1cbc3c747138efe1c4a606c5df01b1302e0fc850e981313742e147118e220a4a5f6c5ed05c22fb2300c5ed0a621802603c35d0b090a4e14182928ee317bc30786768df71dc437d4c058e561df63bf877c9807176c32a4c018c1e194a3bdc6fb0ee21e02388c7110ef52ffe0c48bfd8d9e1e143724bfb8bbe19525fcc5df0c1e1952360c6c10e592fde5698a8702422bf25fac4c909d12fce2f685d517de0ab43004bf18bda176416b860097df132428747298e521c463c587108e2f186c33d46c38d861c5c15346f98efe1be23b0c7930ec12fb62e986008edf1dc43b74beb8b760b0a5f4c60f0ca2091c32a4be7851217bc30d85c285430a1c15046f58ec21e4c37a4be58376081232dc42f022d195e32d85ab0cad2f8e144861505e92f862f980e307b6100a5e3c5ed0baa2f1a5efc28905dd13ce2f881fd099e1432276c4ed0b5a13ca5eec0b5022d2f6e2f084e897b3051c5ebc035010d2f5616d8195020d2f4e1be836f05852f4612783c7006e022238dc3c5006a0554043470b84aa0a9c385877f0e350e6e1c3839a979f17b45e6c2e10c0d2f2e2d585b907e11c3612080888ccb17a41a5866504aa1e643b8870c85bf0b7c0718106979307e42884bc785c218125e2c2e30c0d2f0e10084c90a192f062ea85fe977f03ac23e835f080616e433d4bbd812a025c03a807301d60d6c16f8ba28dfb1e0c37e4bbb85a20e0a5dcc6d30ea71dac3a94bb78bb6170a382c02b041a016a35fc6bf0e092ed62a683c0976703fc06846f18eba1bc25d8c4310b851bfe3c286fe8ddf00b4377807e975f010402d4bad8ba6180a5d5c01b002a08bc03a4ba98f161dca398c7830e612e9e37e87830d9911de1af860f08ed03f607e82c2974b1e0c36c46ef838a1b443bb86ee88ef17bc23b86a30cf52e8e2f881f905850bce1ac861b05e52e860e681db00492e7e19f818306cd2e7616d81a5020d2e6e2f785811733080428948d78a2e148c46b44db8a2e131426d4b9781c6100a5cac22d043a0b0a5c9c2c505f60d920eac4c509f107260e481d50049) (ReplayFast.packedGroup 6 0xb403f4dcb8cda16226e4c241011936560978d950ed1371e1af867e8e1b00dc38640b9827602e23abc42909011bde1df856a89b7136c3ab86f69b8b0efc22e4dc380962f4a6e0c5e7180a0d926dfc4b308fd36f601a8155011936ee09e8bdc9b7312b46d68a3a982b36dc60a87689b6f00a46dac12f00f936ce36487189b3f00a46cf4db1879636be25687191b5b01e41ec414f829e022a6d5c0a10e35059609a816517b936a62f685369b4f05b404a4da582da06c26d1c643097211841df85669b43094c04c4d9f80fe104e64884130e8e0f62209c0410d9a1b4439886c900b2104c1c84d9d87020a023b4c4a707b11bce379876880f301e43a64d9b8c86116a6ccc6c70d8a1bb439881c50a2e0a425d4c1b903891b3e1e580290d9e2ea26cbc7350e9134462a6825d193634442b54d95982a01f25d4c0410d8e1ccc5d44d93982a01fa6c8c4250e75363e0b68b7284ef029c5b9825d18420dec1108276815702ac66e4d8d8a9a161a6bac5e31ae9362e05982c29b13001451d4d8799de04426c2c0a119b9360e1298d489b030bc430e83c09aff03c406b4d7d8056333a1a1c3430e1534561e98d149af732c46bcc17b012935de68f856a9adf1b6c37f8d6f02191cf639a873c9aeb07741504d738a8a1cea634cc4106b631a26b8c545046d0d5e08d8357022d198e024839b0cc60e626b7c00b046d35b616385e69ad705dc6204d698156359e12480888f2702843c94d658ea60eca6b1c1fd099e06fa6afc043014a32c410d8d5e9ac30b0c6afc103190135762138d5b87aa1ce26a8c043014a35446aa4cb1812a32c404b4d5984be09841614d5787da347a6aac043014a32126a9c17b02fa0b0a6a8c095012e040c07d8cb186b632c21f0c3e10809353e0a08d4d816a046a667c71900820f441fb8cce9a970f0408d861d05e135260ae809a9a8f02dc1fd83e49a8b03c40c44d4383a200926a0c15f1a7f109c0864d3d8a9608da69dc04b009a0b0a654c3d31951325e0ba8c969a5b02d46968bdc8deb07c437a81d49a731e242434d378206011269ac01b03cd34ce1c38bb49a63014c1614d2f878619241f784629a5b118c08d835786ae1dca695c20d175d34a616a81069a4f0f1c6694d25878e093c01b808c81170f1c0568249011534362ec8d0c845300cc114491987ee13dc48c4d2381a217940694c3b82da30ea690c4b908c1347e2a8854f0b85347606880d30bca0a8268dc0ff190934661fb83909a2f31cc2e18551078134562a5873a9a2714342de84029a232f1c2c24ba98522147c5d44d0f8a9a30b2686c2d70c05036e05b83e481ab036c00980d49a1732446194c93992601fa684c0a716e6097464d816b02ce30845ca8d0786f609fa682c3c30ace3236324863718e632342e14cc582c23312681c3550ee534062a682430ad506460518043032205ac0b38cff843601c267ec63d0b8533ee1e186430acd33e62c284f5052133de35e86bb0c1e19fa67ac3590c3619fa604c4e3181133ce0418ba7046d33c604a804b058533be36e83b299db15342b54ceb84420a02082c425022103f608280fc8daf1b5c03e4ce98d9a01f2673c0ff00e13396272856a99c711bc3ad873699c3177432a4cdf8e621b1266ec03704820212114c22900e1336e35f823688ff19b423f4cd981ca03a40124cd7803201ca66ac1b9046d2f660548bd899a7027c5ec4cd180920092667c6c50e620e42666c2370e0e1d0a665c225050133260a3808489bf06f426f4cc78a46016a662c13517b9330e2dc8404998309641784cbf809e094c04d4cbd8376009265dc425021d32e633686b8996b2e942128cb5021932de5d28425022232d60068738995313dc1484c858066088c0384c7f86da32a263dc02900f9316e0278c1c983f03fc63f4c1d814e2ef612e8096972705a41614b7d81f2040416144df89be13ec2694b73814e1e4e12e80988f17013c04d47898c360d64178421b843608ac1614785809e02523c1c007046d198e0218bbc8cc304c463d45f78aaa31320eac5eb03a913e62f584f88bcf179c2fb45e98bd2198a1c9c5e90cc10e3e1c2838e85230e141c9428385060a4214ac28305290e461c283908eef0cec5c94775826a32123b9c28918b51c965b983cb16f91c1e39287068de71c9437946e18e4a1b8239dc7850e751bb63c286ec8ebf1e2c3b9475d8f161e223abc78b0ebd1c263c987088e471d7439147358eee1cd239cc7830e711cfe3c187568b4f1dd42d343b38e7e0eca39ec73d07651cee39d83b28e831d041d947398e720eca609c5ed1825302e1a58c1c97e717c46054bef87c2307a300c2e10c012f262938bf2978f17c45f74bbf8bde2efa5e2c5ed17892f062f68bc0978717c45e14b998be22f221cec387073919de2f7867685ef0a2417b42f585120bd233fc5ef0cfd19e62f7867887cb0e241f246058bda18122ffc5ed0bfd19f62f7867c8a1f17c42874b978be22e62289c5f10a25142e2f8850a8a1b17c428645118be214421ccc3870731134e1c584d2837f0a2c0df45bf8be62e5a200c5f3080110262f98408880717cc20144078be6101a2dbc5b70b7d1dae2988bc68eb71dac3ad42058a120812639c42d18e532b605380ff190208ac10d8c21195a06b2659c25717c902e605381610cb606c400c80b906da0dec0498cb184ae0b0a612c429096a)) (q (ReplayFast.packedGroup 6 0x88475c4ecf884a107c5654d7b808602946bd4ecd884e057c0874e859d0a111a765c28705120cda764c28d0512046a763c0e501be37ca5c8c49b09622e42762c16101293b0e0bb809504ce026a32dc13b02c2321c32d4ec1816a04fc01c829b01b13afe0bb8c3c9c9b30f40a08e4c9d7b0e9c1cd4ebb82da026275cc297002933c62f182a082730cc409c82f685b3308467840e984ba15346578bbd0b0e09ec13e809901d20d7c16c8ba29d6f13042304eb58be603ac1614eb38c8a37426d4c5f11b513ac60a48b7d03593abe2808cae98370f0c327815118351d76021821b00d21d72756c5db09dd3aae1b982809d5303ec6404e79814a025a65bc12b196d1c5e3b887169c5b04a47164ce387a2338a738c3cb0ed1368e1e18da29bb70f346ed4e37884a38da70ec68f1ce10eb600783ac99cb00a470e461d84863392268c4d10c3938e61a88e789c5f00c47174283858e0a0a09bc09f026d38060568e388a3712e470041d58a3607526dec3c51b7905661e281589cdf0c7c7374c138d5a304a3c7c0e30f1d137e2a984de97df17cc5f746018baa1802753c64f0786091c2b64ea585360052751c54b04753a8632785689cbb0f0c72e4e9f8c9e3a6274ec41f08dd187630e8556980f1dfc238491b980e160a2fac3f70bea246a719c0391c6530f60a08c3c9cef1afc73b4e9b87960dc274cc42f028a118a0b1c13905d6058c08a4e978a9a161274ac2e30c0532860188ca09d2702fc0124e91879a12341ec4e8f879a299a746c03b14753a2e20f844698af0e2462b4e499c921b42744c24f0add3a1e0508bbc9d0b0ea41ec4e83827a017a0e2c5d70bfd015e02b80070389367e1e58d9e9d030e1420f83d10e71330621c8099198234620b2c43502c939fe0208a349cfb029c70a4deb98f632446f54e7b808602945de4e79832a381218cc3191a05361e174854b1b0d346605a8114997b0e1c0298cbc946b0f4468c47178cfa1c5c1a983348c5b1734306855b0c5928c65188a349cef1b5403f4e75853607a2739c76f0b3d370616485250b961a6c6e04e718b8a14942f342838b960a0a737c2d11cdb177c1504e6b8d5e0b745d64e6986ba19f21aac35505ed2f3e6868bcf03cd2fa62e98be89ccf1e441c94b858dfa2e9411c823507622e12716c4251c5a30440404e638bb2398a732c3510705398e16b86049cc30b5c2ec82a08e43049c174808306161c843694e5f805a305a72ec64f0ad9396e1c383891b5939663df80249caf1a845d6413782c2321c09b4e55825e02020acc1591c95193632685c28d8700f43614e53809e0092728c13d17ad392e01b8e4a9c9f00dc12580889b4310941748e3700163682726c175016a352a725c24b011939263648c6e9c8f09740508dd6996f0ba42a58cb69c8b0ef40124e43968a2db4720c25d1bad38fe2328b629c7b05741b0818c84ef326c13b4e3b803613cc1cd4d2b805634aa66fc1c31631227e264850a8e1717d444f405d99be017219ec33d0e150ebe0208baf19be32a21d6c3ad001a0ebc71b82e90dbe1afc11d4e39829a09140424e3785d204ac0884e35829a0212719c29b03c138c609f805e9c5f02cc07d80d69c5b04a40864e2b97720202714c4e709c2170a0c9c1a103261e1238ec3cf079a2d9237bc3b70ded0a1614283450e39318621c82ed18c1389e2a683c31b9e320c1e04e2589ca388e1e38ced849e33b21d9c54505d20ecc3a086dd0d7e04440058dde99c701041fb8ce30721388621281250219387e0988491083e30aa70ec12d010536865d286fd021e08d40ae8da086e3010414841b3812a06cc025804d06e1386e07584029c3313942b446d7888e1b5c3aa4e17813e38560b687849c27304403e4e1186e609e2707c6450ad138361b98cea9b3710a42598d9a9bdb37b40404343868608ea698c0511a611b0e01f86c2953f00e454f81e89c1701b40834e09870e0f02703c04f0731381616d83829b5b038c20242bb85760aac0834c6198c2046a439c87710e2103443940599b5a016269ac0111a69380e1e58dff895a0f626fcc01f03cd299e24d83d891cb0f140ac808c91a306ec1dd8033008e0092467cdf911a2147446748e38486374a46fc3cd09260f6246ec501009e236e201839c91b30a241438dfe8c7f18fc53340e181c2239446e82fb11c5038607088df0602236a070c2ff0606236206ec0e101ba009243cc52510f138060a8864708bd37fe0a883790c8e0cca6fec6dd0e9537ee26e8c728f2b039c012475d81ca0092317c60b1baa18bc3ae87949adb172c6b64df98a4a147c4924df7877e37d62f885ef0b0537ce01c80d09b1700e406a80d3050e362a466c8cd0a46149449148cd91a214844664df18e8e1da20d7c14906f206ba6f7c129084a04326f6cbb9088937ae3a38de888cb107c1e6873a88bf117c1db84649bd3127c1ec4571805e15c26f3c37504f933fe09d865a81fb03f467f4de582020dec0da4de38cbe231a022c0ff00620db41ba837b1a3a01140598cfe9bc30f1c5eb4cff815e33fa6efc545047535a602083908ae30f1c6b445698ad20ee42b841fb804a309c0fd82c28c23184430983c086970d2c1c94ddd8022006c0f4426184c205ac04c4ddb883e1d026ecc60f0d4619426ebc04f012d375630583929ba715342b64dd18c1e19ea62cc41f18b1373e21483c09b9b) (q (ReplayFast.packedGroup 6 0x2d4c0168d931d1d309e02180a51aaa261c61489a1070e375c6138253004e00bc73b89489853010c4c380a5070a0f4c0188c29114a094c2a581b91f06252438d8087135604f4790896c9f07094c4c3802d1ced32b621283ad1df915d665b8744892f049c7bb422b884e057c09083d51c2601f400686cd0e7e3b4c2ba84708323357c0188069008602940b58c81195a086c1158191092d3dde01680829aab0294021809700e700c40348043014a095c12c8d55045e086c1cf80729e373ab403f4e778a9639dc66a477f8ff6070c402440781c6101a239c77f08e53b6e0dc8ea29d5b32447c14eab848e3aaa754c2451e3525064a0893f058535861c583b5077a15b4756856a949b129c2468a4c91b729a40918a4e8b6f17042db88da836b0e0425c81b4871f0fdc1c74d559d523582081c24300663dd46aa825904ae029476d8ea9020613946d482c281f7091c7bb407381f601ca5f5c0830c9b2e9c69e463b8c76193229dc5ed0be216a42da853a9723129c5c84b7f89522dfa1d8c5b317d50cbe0a4829b065d08ee1f680b701a5043e085810f00160ec411d4f9986c60c2259dc32701ad2bfe110821705852b86570812d02662bfa570cae1025e2cea7cbc3cb07b13e560fd81ff05853e4e1748f8e9f2309e40d5827a9f1f0ea41d58c749f1b189c62c417382e60b0a7c5cb0505e21dcc2a885669f13190c25c86b888270f2c2094f8784a63bea7c2c2471c1d31fe1df8462808b03fc63f80449f071d1c6ff44498c4e11227abc4e51ead3c661128f188adf193c1e1856e9a6f00c403a8d3700ed3e067ba827b05020d3c5e98e049eff0b0c6ac827f1efb0d4c2c34f7b8c661ae27bcc25104f535ee73085369abf35ec15782ab1abd3dde1bb82809db702940348eda9eeb0a1c14581e09ee705dc04a4f71972a09ea5d4c20d17513c7e5d686030bae118a631c0391e3e006c0258c629edf0dcc13f4f6d823e017a762c2871d893dae6a98cb3809e085c2848cb29d0b129c3148e849ed304b461b4f679dae1cc43664bfd824206245fe807c9ecb17f46a94be5809a2f927b1c2e91bbe002c0854f6186ee09e27afc0f10b5d1e0e35f86c90f0628ea4bdc0a712f53d760998127159133a66ad813319d13ae611f8eb892f708bc640497992f225ec1614f5b847e09e229dc4f10a75346e69883ff073932160578d1a98ff31fc6424f598bde162278cc3751e313d5e11f8ea49eab32d43664eef847e3bba78cc23f05013c462808dca899314fc29e84c909e13bee1748e2f824e2e146744d2d83fe07ea63cc62318f102c67a3815f016116be14d8efa828305042178d2c892f3c4420085af07b63c647178149054111be24b846e9d1712447454f539bae0e827a8c2e917093bce21a8ef29b6702cc6d94f4f8296117a771c13b085e3b8a7a6c3d11da13d2e64b878a9c2704847098f469e930e2c0de80249e8f04846a04f458bb613c27a1c7311d353b1616882c2849700dc12541379d8a04da7a0c5810a6d3cfe0ae87849d8b004404f8ec49e7b15147694f3b812a006406882d103593ce614c80d49c6b365c51a424b849638d279bc5f30bde121279ac54b037233322fdc2c303c617ec29b4f338c5204ac2234cff82c233fa798c15d18793cbe1ed85bf01a13cb62f083f08a530fec1cc852907393cae2a183d30e713ca61fb883a8cfb0d4c33e4f2787e635a2792c41f1ae536860958da0918304c44604f238a120e72766c12305d23b326d9c0b502fd352601d8d489a9b19cc30f4cbf997e06323b1c13d1a991d7e3af876303a935fe6d98748816306240588d7e9e43109466646bb8cda12cc35d4f1f850e0a2c0f34f1d851a0a1c06b4f1b82a6021278cc03101f602cc0694c538162314a78bc2531e1d3c561f785c29e2704fc08d446f87ee11ba06fc0df05853c4607d80b301dd3c3e2a28cd48767109409583b29e1b109477e4f0b81d605fa65fc15d197d321e0bb8c8702393c265f780249e0b109478246f38a8a2ea4379855c9e0f0a6c1984f05824a11126b2cd651c3d3c0e740874f1c3d078e10c81e29e0332d43a24eff885e118a5f2c50317c911be0af842708dd3bf609183b29df702d409f8df29d5f04b40c64e4d8a9a3aba6a7c42f1c99350e2178d4e84fb096404c835104f9077e0ef8d429cf30a1c14581e8914b010c73c48a3914614744524ef9825a04cc5794ef795ba056a6bcc04b1af13bd62128129088d3bce0bb8ef18136006408e4eef853605247754eed870e0e8c3db4eeb86ea0ce2774c3b7077e15b2773c04d1961059e053804f0f0a059c6584ee58be217cc027839c9dc7058408c4edd848613941128da9002a0a1c76e4ee187b60fc20b5c0a704b205ac0494edd814e3b7412b825905b23b7e1bd822d05013b760538097013209ec025816b1729320607f8c8081d3029c12e8ebb04c215342c380e904fa16ec1c0867a960b091c750475d891a1294582406980d202946eb825904ae1e141c3804300623aa46408c270206357c75a86638be20e72034c0a51bae09643c28e7b008608bc115866300d20e6c1cc85b701d62e8a331c22b045e02946eb825904ae1e141c38e7b0086309c3318eb5073a17c4279875c9db7010c0188ed9873e01d269ec1b91a79345e1e18d169daf0f4c6b44ed584ba153462f4ed3879a3b4621387389ab7107c2a58d5a9d73) (ReplayFast.packedGroup 6 0x8ac6c983cd182908ae24d893d045624b249fc3cd05660adc233817f083e25c40348931070a0e3420f83cd1d2230543a387450e761cc42a28dfa925f24fc60a892e93c70f3449a8c15129d25c605080350f261e146a88ea9133a25c44e68cad1325267615a82b305520adc1c2807313c6267477e897899a301a449e8073126924de034893119a224dc74887450e621d1c3a8841f079a30546c98de11c3e38dc4a783851ae538de05080351d52263a6f0cdfb014204f46f089b69bf7253c4ad80731d3625846edc4f51b5f097474b4d9385160a341c3804f004a00d44a44cd18512350a49bc93712a6028409e8bd7076e3b2249bc069126e126c1e68c878052305a44cc28b051a0e1c6684895886a321a394c2c505f61ca43bb4891828a361a436c89511220bec44c486985120a1c435886905f621b26c3c42f1d9135de5d28e36988b034c16a80d8970f0f0c6bb86490ad119c611f864f1c31191e2718d1681b7163c06d458b809e0e1c2c5463f809e0e1c1d3858b9c0e38ec78440db913e036c59e45758dd230da06dc0db0ae90e560278ee5042e08841ca44fd974a3e4c65b42ed816a0bb478940db81b629b21cacd531b25061e0ae806082f7099c3c5410b81ee06240ae8f170f15036e02783870a86036c5a580f71b6e04bc25186d50da61afc374818902ba1e143c58d9304a6099c66a8d71162206dc01c81e1004a02fc06188a681b7036c2c58b4e81b72e1c6c380291d7e2ae4090807d0da21b2451d800518de081c07b89a70da61ba43668ba50daa1d9c02785430b1a2d5425980db073a05ec12b878b02ba11f40c3810b06c20ba435c8647165505ee027839d07fe12cc7728bd302f618841ca853709aa15721cacee50bfa1a846a98c4482f71af435c85fd0ce20b0a06dc58d16aa12cc2148ee5072a141427e848102f6036c31f4d87970e013c7728e0707360ffc1fd850509fa18fe2c689a716aa2f4c259863f0b8619a47bd4b878052361c55c812100fa1b342a18b4d170e2ae26c3cd4305ce00a403f86d10d921b5435f80291476001c7514d41986e2d325f5c23f1e0d2e1e5d28d5d001a350455c4b81899a1432371c1891d3a1cfc3714a27970212445c34a0582ba30da44fc89f006a02846a88073140a2bb2504c06913fd227e039806913fe227c0398d9f148928162c7889f95ca01ce5f58073113e00d40508d511d521c6c1e9838500d2163c5048a1f026200d40508d5100d2152c38d8a1f1d52282450289fb084a0ba43a18d870e0e002c7514a05806a02846a880690a961c6c50f8e83016a04f45138cdd17ae376c50283b70d7e3c825f5cbeb00e615d41e9806913d2283c652c12f194a1da25f5c06917d6227c0398c958b26284a5f5c06900e6227c64a8daf1bf624cc4988beb140d37ee1e9812d1d5a02026d7c0731aff01a44f44d3989c637ea521c4e50a9e07940dd8513148532562c78b9980d2285244fc0730aeb01a450640a59732227c27981e480e701cc01a80a11aa23aa438d83d3070a02942c78b5b0aea1da42a58e831c7e1d1a2bacb3315822d6c2ba8768814b01cc01a80a11aa23aa438d83d3070a2d2c5958b51014a3c346c2813d15711b1e05a815a80e701cc1e986c71b5e3e7a363c0731cf60f4c6d783d3129a25243638f5717d6295c537802b1afd1b1e1e986c714de1da43a387450e623b5c1f98a6507a60e146ad8d15196e29c420e8a3702ee34e464a46c79f46295c01587190d8e1b1437f87311eea34f27d1c2431c32190c7d0c59514f13e7e2c98a729cf739ec7cd4f9d82422aea7cdc58f14e9036e1f680da80e729b401480729f3302847c1c0351d513dd62bc8e9a9eaf08947ab4d7f9afe1da2790cd1f023502960528b109de305dc04d4ea1886a05dc2404e7b87a636be0148dae9cef104c03f4e038c8615a26c9c09b04d602526b3c49b04553556173811c8e6f06e47878ddf04a60b9c778446d87a60fdc73f865f0e6e1d6c2364d51878e359a68fc2e71db52fae3278157048e0f0c7508ea71dd2137427183bd08c60fb468b40a5814a2d445f58ccf814232a61e38249006a02225f5cae517d629b2613c17719292fae0348a0d00561c6466786c7169a32446db8b4b1d7e2ae40908082875f00ac1d74a67816a3c4a4bdc2e91db50ebe10683ae814b0294572473d8e7a39fa4b7c6251f3102961e9838500d22c4450688a514da028401a871b1d522d2c59581310c5202945a68e831e1a2ae2452c02b00e508f6005823c80bb0104106805d1951040e166820e814b356c3a78e8a80e7324c38c406980d201cc73d89c080d301cc0348e7b137a3542039c07300d2088c05288a51372090c081827a914b01cc2c789a88adf347c2b7407380e601a411180331aaa3dd4121858f136d15c63238e9880e7010c0528097134e01ca034ce7b00d227040348571135225ec2c989b48ae301a42da85a9130622944a6857109e226a42b889b912de16644da496f845e36a2452c0691312010c052802d14ce26c47b988a512de094c0908bea94cf01a44d48ee5134a0f4c4c4802d1b26299a034ce7b184e26f40344d658b322da26afc02d0323364c46f40698322309c73d8069168d30a664887471c0506461c28c27014a39ec58d80311abe06445b28aef07a230a453b871b0ae23aa45ae8b6d166a107c2a28d64985339ec5778d5f16ca)))) (q (q (ReplayFast.packedGroup 6 0xae44028ba304360e1c28a83a5107e145c420480591a608041de83b50ace235413988d70a42201246bc7f70a46215a46acbd71ef1234e46988d711aa24a24bec20311d122ce06388b300d22f5245bc9d313ba266431488b6928725f44a18955026225124bec97d132e04b44c2497d825e04cc4be48b3869a22cc5ee8bde91670eec4c94093809a095c049443d916a22dc21e88b283ef077c67841f585aa0a1c16181f703ea23a60648e9283a707dc6c0407780ee23a464c81d297fb00a45fe4d938aaa0f026c3c1770f15264e1db89928bff17fc5e085d30acd31ae6db812f18d536060fa80249aef185c33b4d4b89863a826a3c3b91b89348616e8f1e9a2b114c19286569a23135c5ac4d0b870e0e9266bc2e9157d334658682e91551242e26581be9207240c17d890a975300ac5d44cb98b7a16b41f848d58a3e2352469c5250a3a14844694c058ae62e5a3b7c76f0f31264e5ef82f1016a10e46a547558dc21d520bcc4351b761d8c0bc89931b0115d62ba86d28e5b25dc3a3405980820162316c69505fe0d94396862c85a70b4c73647118b961c446b64be586ca30146b649cd87862732039c18100e5086610c8be4995b0e147a6475d894e1d72640c23f1c19059e772816692ef0e1468a473b89c225da306c4311a8d028e0518c80898f090c70c43e1859a3872073c0e707c111162518dec80bb00ac02e434582c2029c3c242a7884a0494088810d088a1cec223818f068a18341f584c705920a9a552c0ad1549328e1e88041139f124c4e741d380ee23a468e81d301a131d61c28f2a8c8f1e242c344dd89ba191a4bbc1bd0a0e25da607c6431dd227325d9c1471a492e061298586954b051c66e49e3977a012c12e827d1ee127665de804f1a2123be5de8c9b1b8501661e5805891d3004c66b48e791ce23bc20688e893af1c1c06b49d59a1a0342495c69b1255243e342868b0d06243a495c695125515f62be820117010bb621c82ec939f38d41ec49cd8c8634824e5c4351c11272625b8cb8935f1e9c39c499d830e1e2a4cdc3cf1bd126561298f509327050c72549278786366a267c1fd099e143a3afc6b30c0513162f584c50ebd24264c9899512121a2c49349958d121a7c48849938d361a64342890c92f300e473a49778a9e134a23fc42908fe303c62149718786190c6e94969825201f24b3c0371b911c1e2eb86028dc31b843838c74926b009c4d3492f809e0e6a2e0c0350e36051c2d8411585120a340b081350229104e4db80270826349c4a44413936e009c497803912ce24d420989308b6316c42e08287051a0fc406c441380fe104c14589a0926b009c143828d01fe24d40a58df292cf0a1c1468003005224c407f8df3023e05240a581350102263c4d5896d1aee1b3249ac0270b62170401883f11269256e0188bb2925f261c016807f0daa1afc01382890372256c4d5813b125e052c4b6898f024e0ba477d8ea310d622ec12989bd015e0e9c68783a092b700b403f8c910e8e009c74889af00d2029c70a89311b3e2682497c247125d254e12180e8929f090c11284e5002924fe301853685170a2c14683871ca504ee09d8d86926f15341e18dce926b03fc78e487b8a3a149443d492f85120a1c3278151066d24b61e58ead1b99225e1e181570c9e10a423148958602377a332c02f113108ae0ab822a831b1a540c64027804e26022dbc4f51d36342c39943919b2e39fa115c64f1d95009e115802700d20a242db8d43126226bc4a4896d0852048463d86cd19221cc43a38391134226bc214804f095a0e1c145828d004a00e44c3806912620a246a1896d024231ec64887470d9a2e9436a86bf07b20ea41e789bd04ba18143c589b702ba3d8c2cd8f0f0db2263c4e181ef0cca055c259866d118d0e46034893100e60f2c0208391137a0f641f98489096211fc4e14605878634ca2dbc9490b6e01a41448931135e26dc4d58c27094e04bc6db896d0da610943748753088e111431083e7135624c415482b705120a1c08380d5031e056c1b08247066116de06d89ab00d216c41548289094e24c44d78949137a36dc613812f04ba1b34369896d0e621d4c2128ef518f2188431489c3131e0ddc33685890d6e13d43028e9b0a022682115c02705120284115825d0f262ef46eb815d002216dc44a89ae8b6f35442dd85b10e363aa432c85b712d2264c4cd89950796151473881251e0116de2db897713aa273409182e91ce237f465d45b78b6e0ba44b645b78512225c31489aa845702841458289051a08ac44a89d900e616dc4e5422b85160a3411585b7870e013c01a8024845702841158073006a35442c789cc8457273c1e580350142354415982a9056a0adc4bc871b1d52275c212899c804f0acc15b8467126e05fc497802701421e4c3c2871b13ae01cc4e44027925e0acc15b846702fe01a4145828d12da16dc496893519a208ac1c3804f004e009249ac121084e057c24d83cd00d209743c58935127e161c32e847119461d6249fc3850a823d3436680808b6f109c0af849b127a254c2db8ce3129d16de23385bb0566170415b804f0f0a1e2c12e826704da19fc4b080db12b616544b38643080616dc2b486b70a5e381a49ec0291c2604840028aa4925f0acc15b846702fe0f34034841f12e224fc4f1878b04ba24bc1c3828b051a013c012802700d2) (q (ReplayFast.packedGroup 6 0xedc3b140ab83ee07d4055811f03fe22cc16a8287017e34646a1811b032a0eec21a8437128601a464b85bf100a01341ce83a283ef07dc08f80a105a507d605581f7023e08cc0fa82d3034a0ec41f241f5815607dc0ff8233118e0db40d280c9017e03fc68581f5133225d4093895883eb0b5476281f51a5a09ea1a8c12d024e2a82169c0c901090af60dd81e481570b4c08f81ff11660b541cb85e319e2074429784e506a20af42d985ef01560e9432c86b51c72381468c81a519ba11744c881331359117616082bd12aa25040958944874b0b54169839719e207442f18351015616cc05f84e5023e07fc065845f0ca60e041d288b703bd0e961da83bb08b902ae15e811f03fe032c16a81a9124624a470280ab11d21ac44a183b50776118a1a8c2d505a607fc4be81f705aa0a1c13d834f0c250b4e0fb811f1166032c16a828704ea0894169822f0542248c06485a908be02141a88b94872f07dc1438da9072e14dc7308ca71a1a06ec5e9439783ee07fc492892104f507de08f81ff01960b54139826f03ee06a41b68d7509a60e5c22f83a501fe39ac6d488c889a70db40ff82d519ba0a8473080ff0b5223241d2439785aa35d4459823303fe07dc1b6819507020e5c13780ff1a1a134c4668505025625544648a868a0b0b5451f8505128123360ff8233128a29a4464cec50a0b14dc28283a089a707dc459827306da06541cb84d3026604a44b588da89a707dc459827306da06541cb82d509a6049c4b988da89a7024c6474397823e34620fbc11f116607dc1db8397017e046a1cbc1f707720ed41378273023e07fc11982d5050e134c51883e519ba33c41508e611b5216b429b88051ac63dfc47483970a25134e0fb83b5023e07fc06582d5078a0f0c269845f1cda073c47488b780ce041a269c1ff05aa24a447481cf04a107de139811f0196134c45b8bd71462118c1dd827309a622dc137811f03fe08cc06582d5050e117c21489231252327c47480bf118e073c0fb8da91cc213044648536916f047c0658eff023e22cc16a828717ae0d444a186139dce3b12269c11f11660b542ef8e6d048602fc2698d43023610e432c44d3823e09cc16a8e6d19ba073c45b824303ba177c137823301960a1c4638a311b5211746a383bb0c2631cc32984d3119320145e948b783fe0b5449486b111d238e470288b18776396c1a988c89147294c44f8a4684370ee463f41ff846622cc06582d503fe177c2ec85e3018e086c6a183b11146233445848a388be06a4463853f045e041a29ecaa316550ec638d82731b79086e0ff85e30762031c2ec85df0466086c0d2827504e614fc2b48b17116202844768a7315c223c459886291a21086e0ff85a904360db40ca88da86df2e5429f421b8a7a031c06481ff0bc617642ef85a9046622cc16a828711460dbc10d8106914738e47028d1906a622dc137853f07ca228c5b548b7810a0d44437453d835207fc2d482d5050e041c0d4821b06de130a10dc21b1a6d0ec614f81ff85aa0a8443c836d076217cc72d8ec5037623a40ff88d087630b5415088790702343406583b10486239a1d8c2d5054221e40d283811a1a14f445980c7032a346466e836d017e032411983b10cae23441328269130a3b144e9897512b204a445b4985837607fc0f28f4909d1234643c838105aa0a840d28d0d0a7a06541b68233132626142f88ec5100a23441de85869327024c43d49858a7a1624468c8d111b7024c76248d193c2277c2ca89d087630b5443c81a5070206540d4836d01963d3c3298093076114f6112853f0a7a0774492827a919b09cc43748c9890e1302463c8c711b628fa463c8c7156a04b455348c7824e048456f48c58bda17bc35a46258c4a322c59946258c4e18945ad48a391461a4c34188c69147232434c88c487cb0f9456f8ab5024a2ce21f2c3e5154e04ac57e487985aa1436034810687cb04c40918ad2846714547318879034a228c11983e5053e143416a8e0a8a1b14544668bf5119d0f9643c88a305aa25f446688cf04661384064829f017e09b428a80cb050e0f944688cbd0a192346284854d10f6161a1f2c5f109c209b413981a5014a2f1c2a682b91c0a317c5ce840711a20f9462685c292fb0694705492980ce248a46ac463098522761f2861f0b8521ee2f783531d8921e643d8233114609ec44e81dd10f2235243dc8d5114621ec492c34f0be2080476248d591aa222a1a8c35106da346451849238352041a46ac8a3113a08cc28a82d5050e073c0ee8857119a234c2f8880511d20e5c28785110aa63dfa451c233044634a411981d904ea227416a828706da2e8c451489d84660b54143889d044623541b68ba3124614541d348d5913a235411949238a2e148449248d5844634a244ec8d5113a24860368b9c913b235426a82330a2a22740e788d311ae23a403383970745235e26a852111ad22761198039046613540f281bb113a248470282bd1f01248626a828717a617c446948d589aa233244ec4d5119a14541d2c0ff074d08ce16a82a10b5a39846788515074a24a416a82a10b5a3984678851504ea08cc46a806f113a248c28e8920913b145c44e48d585aa08cc032850f070e2352494c8d30a1e0e1c466839711ab358c47443a58192031c16a8cf11cc202fc1438e6f054216a41d281d311a620160fe897c874b) (ReplayFast.packedGroup 6 0x1fcc3fa85230a4a2154446885a8fe70e2c28e851f0a2e1fdc44687f2913b147428f87f6911b17543b7488b83f2144a444c7c30aee1f22442c87715e22d544428b37025a221e04086cd0e620ef41c38069169228640398e9b16e213d4657488580ee29e22dfc3bb00421f6418285bf106913ae3f9852510ad01de00b84eb076a005c00e80a1012a025c044808704ca01dc12287b50f622cdc17f87c702aa195a441c7ad05f61ec243bc0a710ee21e60348eec8a130ef41da82470a1121de00b801d10e621d61178ce6882f0e1c02a841690e70e1c20bc3a10f6d102e41e840b082e21c641d8e5b0f9921a61c583891386271431d436d86da396207ec01d002e03f401080ff190a3472402c4331b251f8e21786048893129422440cf88b6033c230428d851a02f471447d184022f1c2c147958be217b44674431886238a23b8c77111f61a1447b47718d121a6447e45118a1e144426686750b0d176606b85d91cc11dbe277824309d10c5e30785d30d42194a155c0ab130103f615582ad05520ac415780fc80ef0c5c0894031806201da3afcd3107391d0e69d809a8e231f443ea81c30fc51c36010801701a1018e07c80628403160c10085868d57133c287838b004919662a68582895312a4224463d87da0fbc63b463196b6344458945c18a9a0f0c6fa8c5718e62ed22b7c5c1176907ee32781fa873709342b741fb9cba0e6c0fd462f885a118a30fc9cd1a72368a2afc55f0ac20f02309c64f03f5176659d80d28b8310ac26e45bf86ae2f8a2dac24d12f11426284856c8b6717741f845a98c6218f462b453989ee20c2286cbcd104d142631c864b18ad141617788ae88f311e470d410383de040a27fc02b1b6113ae0508d5089a733140b08135014e3302264c0b70991132e1fd839c899300e40ab829b07da03621cdc3bf1a5e355a029c0530a120e6a24dc2491b7912560168c931a5511b6014845f893e305a22ec3a71c0d110e1e68c168883153425e8c5f098510fe04b804b04f609f457f435b8d42374208cc3831cca0d3408c40df86b6037a21ecca71cc110562eb8e9487cb0cac5fd411382260bba076c0ed0f290f4e6bb87710ad90de6050870c8667034c06b829b02b5045624a846c81570de44db89a7022a02ac4c788d907a502ae034811501562524053814b027625b4093886910ce21bc1328f52822b029c4d389ab093e0de44db806912620a2414381150b8225b44a48425025200a436b86210c520f944c7838106650f964d38379136e0f4e2cd89c287630e044e443978c421b5a199c14906650de62ac836b8826269a1a3c567048613ba18ec44f07e10c3e2a583d30e850a760b08b7283a7243c49589128333066404a4107809e3af2064c413138d02fe25a816d188d02ae05685c080df0a1c146895a80d70b1c3884067894a12a457240659186149445640638196018c0558107087d018e03185e301560c7418f82d50352032c1cb806703b201bc06480bf053a074c22f806b00ca23541da802509962eac27541d3853a018c03380bf019207642f180ab0776074c27885b509350a76055831f063a0c6c0d480cb072e07ec2614067872e06a406580630bc602ac18d831d063e0b5414d829d1246019c18784f10716132c474430f9dd223541e184c2853b02ac18d831f063a018c2f181070352032c14d829d072e130a14ec21b1cba132427641fb84363972037c06f1245041e05583771a1902161d88a6e80c7032c031402f805e0212031c063034a21e2031c2d500c606a4286406380c610fc055406383f6018c5ce810680c717640fd80ab05aa398c301810706d61aa40358063053a14e2083c5d90bda02ac16a82871cc6180c1bc836b020e3b1410f8d3683f702ac18d831d061e0c7c17c82d503f617643018e6312421a0435986a90a5a1054443888d10fe223c44485cd068e15dc31741fb83f6248422e80ab06360f940d484c2882b10f4220841511f11106221844111e507ee49080ab05aa0de4083806f00ce07ec21fc31b07c9105621f88f487cb22144458415110507ee05582d506f2032405f836b0d5613fc14e88d307ca0eec04b89b503f50f96055831b09fe0a74469831d0192021422e830f14ce0f9214ec0ab053a02fc064830f063e0a1c2f88ec503fa134c722861f18ae201227fc0ab053a02fc064830f063e0a1c29b8da91d8a13fc0fe84d31c8a227472d880489a70eec012445d80d2117224dc3691d89117622e845f835234a222ec0ab063a0c7c065845e87cb219c1d2cbf7074a28fc0978aa6874b0e945fb42c185823b9a1d8cf9d15cd0e960928129149d0db620a87c486971f6c01242d38af60d2a119c55b0ede167a0ffcae709362d2a0fbc1ff024707dc5738123157507fe5968ab1024a2b6a0fbc13102562a820e7c3b7090506560ca81a5012902ae16a82d3015506ee0298f22815707fc49082d501560a842d481bb1d8a0db403482ba837738e404940ab8156031c1cb8d0d039e06ec0fb41cf83fe248406380ab019621c20ddc0ab018e06ec0ff8415039e06ec05580c7173a21d20e7c06d10e906ee1cb8d0d05aa032c05580c7053e08cc0ff81a9124624a4036806f11d2032406581cf03763e042f98872872f0b54169c3810a1908ce3ee8e5b0fbe103420587e50ebe1f820fbc1ff03ee069443b41f785aa041c036887683eb))) (q (ReplayFast.packedGroup 6 0x3f403b844f889e165c2cd8b4e889f2d9c2ce8b5087cb235c27542a3802e00741c38ed91dd9066600e8198842b2cac1748ab8842308541518210868f209c29788b2861b14bc42242e185c22eb20d5c69b100d06660d5819886130e2c1c3883117e61fb2183c85b0a422152159c5ef0c1e315a0cec5d509dd03f607e8307033a0acc1c3838b0a1601dc1de83b507ca0c242b58d050ace090c124830d068e145c3f9851d17da215a1a3cb3116d22c5c5ac8a73026615e43268f76861b0ef41da80fd060e067415983090ad6159c03b838b070e142c42a830d16d216545a7430d8fe614845f6885a85670e1c1c5850b00ee0aa415980ab0556263c4d089b3137a0e0c1b1853886130ef41da807701fa0674184856d07ca0c1c186834687cb26d42c889c0868f03f403b83091ac20d1c1a8c023002e2fc430081e0868f01dc07e88c706130e2c3b785630baa16fa0d1c80f0d1e20420cec30701fa01dc1de83871bea0f941a889b3089e06743e8830d068e0bd445985e30bc20d4c1c181a3035203520cec44f01fa0f941a889b3070e0c1c59883bd1bea01dc1da838b003a15ac6828d010ace09245ac8e6d162e188453988771eee1b5436987230ea61fec62c8b61033a143c15c87730ffa0c247618cd6833b01dc1de891b0b0a160c3b98265033a1ff434c8832889f03f41de838b070e0ab42878cae868f0ef41da838b18ae183c1a3856c87cb0ef41da85fe86a303f41c5838700d236bc1d18bf3108614943f7434b84e6221a186c3bd076a0e2c646860f18050c1e07e8077077a0c344da83071bea2702183c387134a17bc2f685f109ee216c42f868710620dd444f40fd80ee03f4183830d91921422183c2470bda17bc46340fd80ee0ef407e89a91bea16544e040fd91920ef41da807701fa0c345368249060d0c3607e83bd076a01dc18682490696159c1de859514ee0d44459852f0a4e161413387b686a3165453b83bd04ca09cc2c28527110d0d2e07e8077061a09241de83b50c3a23241c58c8d0ac629bc252859514ee11245328a57077a0d441a5819d0b0e0c6413187fd0fda070c417419d8776005c010860f0f1233843fe80d701b220b40ce847686a301dc4678bfa869701dc40e8812861b23241de83b5060f15b42b584610a5e200207ec8c9077a0ed403b838901fa2cac183856b0ada302430784610b2a149c2c18b34860f2cac1de83b50c3a2c3401688c9071600741838621191a21dc5968083094a1b4c3a98c591dea2cbc7618ab0860f2cac1c38b2907960ef41da861d161a00b403483a1060e0f9207ec8c9077a0ed430e807701fa2c44186856d0ace11244598e610a5e20544228303104d0c361de83b50c3a0e1c58783cb0716323458984a500d2321c50040fd80ee03f41da88c907160ef41a58c8d00ce00b430e838706a211841868363089d11861de83b5071215ac463860f18110c3603f86d30dd21b54391862100f6158c43b830d0612118414782e702ba1c421a8c07701fa0ed4464838b077a0d2c6468067005a01ec30e8e610ba6315c30a860f06a2020c36a86d30e461ba43fd87fd0fa6158c388815d08c1019e0338b4b09622b9a230c3871d5e113e571846115c90d2e07e83bd076a18742b6856709c60d2c03b8017004216fc2978e610c060b8c2ec80d1089e0f922dfc8b3089300741328273012d0d2e03b80170712008426183f105ea3a542ec42f588922134347884e81fb0ef41da861d00ee005c00e82f50ace03f41a580af10e90d5e3f3868f0fc90d2e1ab834b0b7e14bc730881f108a0c0440a45bf805a11242df8627110a213a2dfc38716962cfc230c3cb182d0d2e0a5834a88931a4c34c886087cb20f434988448697008c00b801d00420e1c1d0834a86af00b41dd83b500420e1c08f8133024e046c55d8ab9156e11841e583078912305a07ec0770f120c1c08f838701fa0e84423868310890c1e18387230daa3dda183c0770f12230c1738309060e189c1ab80770f12230c1dd83b5029611842df8d2111090d5e01683bd010606e436a86bf1db608d45c08b5c85eb0ed4464838b077a323430e83bb00420f9430a835705e90f96016887701061b4c3a986d50e4601dc00e88cd07ca1f5c1748ab90b2a307456143e58c4201dc00b8021070e0f943fd87fd06120ba455c8abb08920f9c06b80ff033a0e8420547fd80ee0bec3fe868b0d3620945f488228ff7188403b87fb061a2076345869b103a2fa440c43e580ee0f9473788cf9cc2183c45b48cd877600841abc13506ad205e40b868d103923260558934918f202c3428806916f22dc345869b10c5230e345869510c911de23b8ef68e230eec010811d1dee1f5c3ec8cd104de1c4245bc8370d0a20ca459c8ad106a1a3c41948ad8d361a54430488d8d362132443c7c50d1e1f1a1a8c3bb0042047c08d8350910b221434786950fca068c41948858fce21840d1869b106921de1dd8021023e21dc1ab8b2d02522ac243bc3bb0042047c099812706ae2aea3e9c0770776202c3e987ff0d0a3bdc73282dd100d21a6174810e8feb210c208883a88370e241c387c5083610443ce8dad0f7501de44287f500ee29e443b8af1110e2d523fac07714f2271443b8af113860ed409781210fea2d7c5628c5710d20fbc74c47f580ee29e443b8af1077a0ed408f812118c22b123f9c5150716) (q (ReplayFast.packedGroup 6 0x69c0d2811900ce03f403b819b08a60c5c34f868b10a5066e0cd81a5033e01da0d3c1a500ee06ac0cd819f8d2a067a0cdc11900ce066c0d381571cc1069e0cd81a50232019c03180fd00ee22cc03b84530656177c60081a6835306a403b419b80c601dc0cd88b30336069408c806700ee114c34f888c834f069c42986871099069e34e868d10c5066e0cd81a700ce046422981a500ee0b8434f87f0835717b408c838b071218ec1548bac834f066c2e980670232114c0d384d5034a03f403b81ab0b76261c329832d0efd06ae2e985ed07160e2431d8c57062e185440b81c3161a0bec410868d1049066e0d3819b103621140d58bcd0ff106ae0d282c501fa01dc0e18b1903562c5c296885d0b1a1bd20d5c59700ed066e0cd81a4834f069408c806701fa01dc0d3838b08a606ac7a2884b0d3a215a0d5c1950d3e212a0d3c1a500ee069c34a8858834f01dc07e81a5032a22b20d2c06301fa01dc1c581a7034a13c427685db068d0696031882f034e0464033806301fa01dc0d588351166156c58c81d50fda070c40981a50ffd0756031850c8357114c41686890d3220dc41981ab062d069e0338023002e069c13281d506560cb40f4426584ca075603181a700ee22cc1498d0d03a90a4e0118017179d099608c806700c603f403b8453105a1a2434c8837062e20ca0d3c11900ce018c07e807704ca069c22985db0ca620b43078689106d069e03180fd00ee0e2c45985d5034d099611f80630ffd069e1a384e88233019c08c8063034e20d407e865703570cb43ff41a780c603f403b8265034e13b441786310c462d9c28b85230611069e03b80fd04ca069c31280630356065441782950fda070c14942958a66209a149c7ff064e204a132c0770c42018c459807701fa18943108d0d00c6008c00b81d5047e0d440f441d580ee008c00b8347104e14cc0f34119833604620d5c0770c4206a603188b2834f2c643118b1283371a5403b411980ce04640cd80fd0cae0cb40d580768337046445680768333178c278411980ce04640cc819f033606961938e608337067c40d82c50336206c07e819510b2174403b87f903862c640d282e30c0e211414a852d0e1e21743b0858d03a906961c481a50bae0fc20d2c017004217620cac38b0329067e07e838b033e175418684e8833f008c00b8d0d03ce066e5e688448333046440441958baa13c208cc0770d16019c07e8657065a174c328860f1015019e03180fd00ee1f6403381190fca065434b868d0fce1fa42e9860f0ca1065608c87e5032a34343ea41958fc2005c010828f01a204643f280630fb201dc60986950fcd046603380630fb203f403b86910d3a1a1c3f387e10fd237642ee87dd08321f2c26187e1034e1e82033c0630fb201dc033869b0fc9019e03187d900ee019c34f87e080cf018c3ec806718261f2c22687dd07760ed41c483871e3e0abc202840f0fbd019e03b83bb076a005c01087e708c61a443f2841513a9018e033819900c6066c08c819501fa01dc32b8625109e1a24432406380ce052c031419b80ce018c0cf819b032a03f403b82f50cae115c0d2884d0f9e106442441a58d321f1208cc067032a03f418b82dd076a018c0cf807707761c1c22d86250f8d018e03380fd00ee0ef400b8021034a02346fa8119050e0b4403180d31a46315c0d4860f0e0e0bd20d4c46100ee03f40d2808d032a0464168802100ce018c00b8d1d044a0ef401183870b06161c0d48bc904ca079208cc07701fa02340338195002e008406880d9023210542ee86530c1e06a20d2c3bd032a019c00b8021034a0344691828708c203f403b8023052617bc62b82750c1e09cc13682f5011a10f429385848527343407e8077011a06a603b83bd0b0e09943b8419580ce06a40338195033e1ea20cac29300ce005c00e8021032a0342149c31f00ee343423b41a986360c84191811980ee005c01080d101b206a420a82f480e3327429b406780ce03f403b83bd126a02346fa811900e20b742e9838318ae0c8c307858704da1ea2038c06700ee03f404683bd1bea24d41c5838900e20c8c31d84c3052501c603b80fd011a04641de8df5126a019c2308017003a0e1c1c18e05055e08b4163827304ca01c42c3860f0ca6176c1d0836e858f01dc07e808d0232381403381a30e1a3454149c8030d32201a0d1c31f1775019e07e807700ce0b44046811907060c6c23b8d0d00cf01dc033834b00ee019c23b4119877a045e1a78f7c80cf019c16e80170042275a046c08d0b3616345a9408d96a216545b64067882a0b7404683bb076a019c22d8157070639944584067811a0b7408b832100ee130c0338802822f01dc1c1835300ce130c427868310a5023600b80210e1a023420a80d8811b0ef41da808d0e1a0b6c1dd811918c2008408d8311022e3b2423080fd00ee0e2c011801705ea03645ea822f098607841f784f11b52315a046c70d08c2145407e80770716005c1c4802101b2105404683ef03461a3c341881910c60d4c5f38e05066e09bc11f87f709e2215c2ad8cde834701dc1c583891036218416386850b9621941a98be71c0a0cdc17c826f04ca08fc14987f9034613c438a88590df6070c081408d811a01dc38680170042036420a835714622f2c1b482f706960cda046c3b5002e021c139808c88ef2024347880688c3) (ReplayFast.packedGroup 6 0x8c5b6856d0b3e1db4133879118162032011c0170ab206544008273047e07744138b3506062052010c06700ea232462b80210045019e1de85f10bde37d442088470aee2702011c8430876018c34086090c6621142e2862b0f1a1df41f087ef0046179c6b682cf102a032c3e6402180ea2324010844d05a2019c41e402190860e2c2ac8bdb0a2a178403a80630d022114043802110021f6c0cc8815060a01aa043c06307760ed41c58389108a1ad40678be7046501de03a80770212021c4da80fc821301dc03a85350be203f6031883f0ab621142ee86331192315a03bc07500c60ef467d8389070e2d14421883f0a422d9c03b810908023ca45b1407580c61a041c480fd00ea0fc416285d7108a210c41f88150a4201ac181882708922002081c3cb1f2e365c14840df86a60b743548382810f0e2c1c3829517e60f9203bc53f052614d203ac3891e59019e10987f480470e2c1c385150a3a2fcc42040218712178418e401d881a10644384017802e01dc04380750f6a007434d87c50ba60acc1548e56803b005c03b80870f6a1a2c3e44017802e021c03a83bd07160e2434086ad0d460b1c00e84f50b06008c1658067050e177c08187c911120d0406f836505f2046c2d485c30c120e4c3cb877d0f520adc010411b8562277c73682251996077429b410389ea0e2c28a889d052a076427740df8e4e1e44395877d058e0d0401182cb003a1a042f385a30aee0e4a033c01700ea1a8c3e48023003a1a0406f87ad00ce1e5c3be851d1ad9019e16383410046007427a801700ea1a8c34088890f6214741c98d6d0b4a1de43b087a909f20c6403340df858e0d04011801d09ea005c03a86ad0d021eb4165838b05f61ddc5f2872b0a2a0a5438985db09de07041414023802e01d435687c4803b005c03a86ad0f8a00743e185f10046037c163801700ea1a8c340838b07121f243d687a5068235b46e0878111061bec3d482890c2a0c642e187ab0bb6070c08140df802e01d435183bd0526161c13187a88047005c03a86a3058e17c42ef838b07120a1c2e18615059a1824340838700461de43c887c905a60e4c60287aa804701d42f885df07160e2414385c30c660b1c16586810bce17245e587b8803b005c03a86a30a2a0a943e14017810e01d41c583890f6a075c2f685d3023601dc35087c911920d042e185a906fe182430a87b105aa1eb416b82a1003a0a0400b802183321f0200ec22504463bb200bc38900ea075c2e9811b00ee17b41c588c906fe16a435087c9010e1ed42e18609068218543d882d50f5a0b5c15081c10046008400b801d1cb208442f4879b0d821e5c37c87a504fe0b242918b9f06ce083c3d1818503da037a16ac2fb0eee2cac59987270b1e399a166c3410676209208dc11b0f7d0b1e04387b4856f171c28c85e68237021c34f87b4810f0ed400b82cd010e0b1c03a83bd07760e2c0118389003a008403186a50d620e041bb88c90f7239643e487a10bba084408d85c30be237d461882b682370eec01086150c66046c51842d18bba0aca166c075058e0e243dc85dd08ae0fc2152c38b070e0a9428542c780c601d40118017003a008435886af06d90ade44489da84230adc233846904221eea162c3890bca0fc20ccc1dd0331070e3d287ad03861f0215bc46b0f450a961de8017003a00841c382010d56160a0ccc38b03310a8e2f685ef0d6d0a5618385170a3a215a0cbc531032d0a4e1c583871115084e1dd8389070e100420280eb090508461c4838701d610220c2c023002e0074010818483af008c00b801d0042075a0c2c7b51cb206143ce41d7883639620cbc3bd076a0e2c0cb85d503ae15b4274407580ea21e4117887280eb1e943e380750f8a0f8429287790f22084420b82128423018c340838b070e0a940f781f105261eac3e187c9172e15cc6ea4075854621cc28a87a5002e007402a80750a5e14b43e087c30b9a156c10881c30f521eb414a81c11cc10a5618d83130f6a1ec4164833b0c59084626d821085270e2c1c381ef03e21eac5cd87c28467018c3408843103e2054180806a84270b34109877b07c1067628a80630d020e2c1c38b970a4e15cc41f82330725065e1c5819c80df04ac0cb404580de011209dc2b70275040e292810284cb0e14187425f878e3a2210cc069140d07ce345892a83ab0f4423741ab84be08620d4c3df08f102c609080b0834f124437141a582023cea0cfc42b1d6d066e5d28da0832f1bf427e4045815e0112026c04d18c504ee1578d1a82330f0c6074109896611fa06dc18101b5034e1e18f8a817304ec05c406783e61eaa031c0d300c6019c08f80170042036420a80d081a73434031c07700c622cc069810900c601dc14385df056622da084c067023e018c03b801700420e1c06c80d10f1e0424226869b10521044416410980ce047c00b802101b203f62ee838907e1034e033811f00c601dc00b80211066069c08c844d01b201dc03380631066069c22680fd032e047c00b80210212034a0cbc5df0c2a0c54329410985aa177c0d3811f07760ed4010811b10460bf40cd82a1156204243f5819715b6259c0908a6482330e242d9811883370ca4403411981fa01dc03380631066069c08f8017004222dc6068dd880cf069403b869b0336069408c806700ee067c22981a78d3e21320cfc1a90337))))) (q (q (q (ReplayFast.packedGroup 6 0x129c1c2824f1a4a139408f81f104be0b8c745425f827a2af204ec25f16da2f44132809d1455099625383cb070a2f4469284e5013a39c43a3813d03e227f212fcb65072239c2114c58f16b9010e02c81d5008601ac0bc84a71ce21d1c3a88229060e109444f8e83158508a644f80a1032b3e0c59a4179913e2d72021c06b00860a9c0bc404380d612b41e5819504be0f1c13283d9142a1d3404e8d6b1882010c3758ac102ba08a40928d4485c7188470c425f8796097c50a8b6d16b602746b587691c9e2b043a28cb716650656043805503290a9e1e38b6682f32da45ac8e710e8e25dc2128179157d09961e38b5a84bf02845e841f18ea2349408f8d91084a1504223862104bd0166035805914ae13fc6bf41d5913e29da08dc069140103d636d86ff021d03ce174889280b336ac02c4087913e2db202dc59514310166034806b05ea0a9c171808707960e1402c825d00b6279c3b487470e8a1bfc39f80f501e6279207ac751070a04942128d9103aa31e42a089ed18be27ca079c2651e4a27b202dc25d07960e1473887470e8a1cc474d8d6909ea0fcc65785890a82364427f8a3308ca297c3368d4a80b3129c44f89f112be29844b180411ce200ac3a387450e92016437f87310d9203d40798e9b00b607c408d42f585c6021c03582f500d227aa17ac4ff14b90a9e1718a75010f01a40438b17142613fc035408780d6021c153830505e90c1e3148c3e860b280403583cb1be21bfc1e58385037215146b98ddf1b221074173876313e90bd60358087142a0a9e27f82a71ce21d143988e9b09ea1d1c1e58385113e028458d8caf0a8a0ee46c88e5115510a9e27f8e710e8a1cc474d85eb0e921b241e58d690e9a1bac3a386db0ea2129c1c2898d1b6203dc73f83f907ea000c0008b2703e23a0c1538aae85e337dc618408780d60bc427f8939143e227c51080870b36288a178c98b1642227c59180870b362c92171c06905c60bc403582f513d239c43a287311bb63a6a17ac2f5113e27c217ac4ff113e2982178c02705c201ac44f8a1709fe2c6a171c06900d6333c52e89eb00561c6436287311d3613d444f8daf15150b861e38249014202244ec42dd826212a216dce3105e10b5e6fa8bb10525040e27a810285ab08fc7b042d3848e18e46e942d18796117a167c493182d005e00b8804859b005c2af42cb802e3362164c0171f2903b600b80ec82f3005c0bc40dd802e0372163c01711d10b1600b8bb4856f005c49b42b3802e13720efc01703bd0ac600b8d168553005c71342a5802e1842150c0171b9d0a5600b8ba08527005c1e041c9802e0722012c01700490a460948aa080d701ac50442898b322baa143c75d16010a0e00b8d4e84cb10d40bb87368427107c246844684230eb41d9420387c638a20f6c22d1edd04262cc8b1680ef152c21282e90dc20992035c06b0b322bac0848dab00ed065e2f88f58810f09742fb802701120914743804b0142326c043879280ef2b8c0cb806b041e009c044824500ed022674380110142278c04483b91be901de2b983cb15ce25fc03b8ada838f091447240779bd200ac02083cb070a1d1c3a287491ae601dc39886c90842108c26c8e9b098a016a035cae30406071c0f681c70406065c571806b04220a0c2db8dae8423293c5298d2b1b5e1b1427a8f42838f080c0cb802b15c6071c10880270426032e2a68daf1bea13ec06542138406065c015821283db07b452842838d9e2c22108c203032e2b8c1088a51046700ac73b421395c639dc451421184062b8c10783cb1b5e13d474d87330e6a32443a48c3307b2292c52684a51daa2952107c06b15dd080e6678aec83fb1a946e841ed8d9e2c1a0eec4e709c218dc2e04197832e04260848ae31cee29120ebcc431eca1aea0e3ce7714a1070e6a9874280cf019c2634197832e009c56a8aed1306163c0cc8aee833b0f2c6f4419984820974050843e832f0f1c1bc8ad4832b00dc1e382490c3a08947128a42830b10a46df411b837215141a18f0e821300a452240fd8b262baa03cc0791d21033e0998c2a8197005c2a683c30ade3412043c8ef04fe08b45ca8d530cde12f462e40778a8a06e43b286ed0dfe157444a81c680eb16d40118e3280d7227c57140678a9a253c12e8243044a161c13c860f1eae1a945fd4063826a3462011c1f90a562f1a010c01703fa080c012401d82fe1d0a00bc017070e01a41d04017802e20e400e80171072102c0318681077a1acc35386ad104e211c422834100421dac3f780671082160c2bb851f1baa1e640118e7280cf149c152402180c61ab442286a7108e182c359882706820ef41da8567107e156c0108b6700ce067440685870af62db2033c847077a21042c1857716d9008628a8517054a210200ec01d1085005e00b85e10bae01da00bc07500ce232403183bd07120e1c62b80170cd2100441d802119f603f45a283f716c5008603a838b0712005c5f3881f00c6019c4648c570c66211434083bb076a008435486a7104e033c40a85cf0e51005e03388c918ae211c03582a5002e149c010401780ea018c31988450c12019c21d8681002e20fc07e85cd0c561e1c3c88c0b101a099c400406b80ea211c0338063077a21042c1857700d633ec07e8b6c80d715dc031807500ce232462b8633108a1a0400b83bd076a00840cb87ef0a3e) (ReplayFast.packedGroup 6 0x46c0ee8043008a06040138041005e166c53981ab129a29e462181d706fa354a132c25d035608947ad837306d2065c0e1423389923b041768f1483bb166408dc11b00860f0c0228181004e01040c2cd0103ba238a057c64f02ae093414d833706720d3417b4059878610bc1624043805e29bc1c680450302010c01782f10b2629dc02283cb0ed21d14398837109ea36bc022838d0302010c01780478b3229d2022c047015e01142b9838d00d600bc2cc8d8f061e2a32023c045071a01ac02c8046815f01141c6806b0082254c1558041008a0e34035802f12ba029c12e8c1d16e6326c130804b18422bfc6834045871a01ac0c28045005e25944b0838d015e029c6518a91184a3aec6d38d7901ce096400882c906f60a8a022c045005e061454c838d00d62a2c1e5849f07b21d143988747005e0e140578e7f152215140b28d91148108c62128f32830b01142c7811b805e29d2009c0131bf101de2a88076808b01041c6806b1dba01141c6806b023600bc539411b8ab2104c020802f1946164c4b28a910b3a029c121827d153a35e457f8d9c808b0e34035804500d201040178edd13dd0116034811a808300bc022804114ad03fe2ce8a6280ab00843554041846201541e58d2b0d8a1cc46b483f306e213d436487490b320104022802f046637a42ce8daf01fe2a240c28a9a8467015411883af008a00bc53b423180d2011401789e8823700bc2c989f0815f01a44f8404580aa1b3c08d80550d9e0994022405980763072022c05500b21674119804500d2283a022c02d071a011416d806a808b14541c6839f005a0f2c6e68c17192212243a388df04620c3405782f51956047c022430d9432284432183b085eb02bc36542338b2601a450b405980aa16645cc4055805e0f2c1c6823300b2015417a830d150e37a40b28a3f084a1cb4189430d85ea01541c6823300b200bc18683139b1e2a52186c429005e052c2c785951526273454b42f580aa0bd4119802f19462a32151c4b5029603ce0538da480ab0e341198059005e0c3415182f500aa0e341198059005e03cc1d08a6f014e127c44d8595096e29e2079c2a305ea01541c6823300b200bc7cd8c1b096a25341d08a65014e02fc05c82f301e628da188c42d05250a8e17a838d0466016401783cb070a0a8c6518a85061e152c6f4874712ee364420e8cc514790c36055831285470c441c6823300b202ac01782a3019629da151c38d0466016417a838d005e01542b982a3005e3e82151c0a70c860e0418684b905461ae412380b919ea299451b83a101e50c46119802f062229d2189c94d1a1229da187c0ab061d0c462c782f500820e341198059015600bc023830f92ae34245484031829600c217ac23305e300bc6bf42338466367c08d42d1848e379a132c02d05a1087610e822d038508ce1788233005a01a413242f185e20e34496806a85e300b41e58c1705ea0bc41c68d9f091202ac24984ab00d2029c49d8a25145a05b461289270f1e06ca17ac2f11b3e00b403f86cd0796305c244838500d224ec514858f017228ac4fc8d8f1e7a2892178c2f51b3e0bc2186c3810c8612e47018d9d0ed61af2178c0ab019601a450b89330b2a0bc450c42f584660bd2184c25d060b065c68442f580d202ac50a89330b1e342450b42f18296187a171c65d1b190b6e1e58f1a84cb0f2c22f8a0e84bf153467d423185e226c20f8c2e71bbd03fe51a8a8e817b04cc7c640a9817a0472043ca111836281a023c3cb139d00be6d5802e8063190c462861e805f00bc0188035014235442cc8b5a806301a41e58385071a333c0188aa500d61da43a287310142361444f8f83027a011c0f882a6808f23244dc8199010d00c666785990796285458c80410e0a083401580a8805f011c01a807b071a010c01881471c0202b401783a3166221bc09b812b157d02a60dc8d988063011c5ac402f828e02a401780ff006a0e34700839f006108be79c8d8a843f0edc33a816f090d011e023807b071a14540218cd30772034605580a39bea342203bc4330525011e03d838d0a2a010c051804700ee2f641e38b6c80ef011c051826504be28ba023c0a304ca01ec1c685150086051c01a8aa5011602b47c18b3300ee03fc1178c1f194200640238cb91a46034428984f11af501de50f8077026e27ea051c58f04ca01ec1c685150086051c01a85b1013e285c4e080a318d208c410f82d884cb01ec1c6851500860f2c1c28265015a3e0c2c78b5d026e0a9e59a83b31585099612f807b071a14540218147026e027c7c18265166501de095807684cb01541c683a110de2d6c0958ac084bf01ec1c685151a4e010e034804282070934752409d86be3632021c05900860274539806b04be0f2c3b4805900d6010c04e825f04ca1d143988747094e0f2c1c2825d054e15146c8846513ca27b40bb8ef31c62026c3c4803b02061622153c25d07960e1474d84f5195e16242a285551b22119451b8a711de619d416d426580b2010c04e806714e9097e02c804314de027604e806b07961da43a2873103e30de4743825d077200ec67c409d96b2009c120808880870164021809d03a905e61268e0e813b01ac0bc809d0b1e39c43a383cb070a3c945b2409d82f201ac04e806b070a39c43a2825f03e2356c5b0425f870a356c5b141f1879601ac73887470ea2)) (q (ReplayFast.packedGroup 6 0x32e12e878b02ee2ae2048c091048e037a048cb2b1df2350457240598ab2104c04880cb003a075c034814d1406024452c805904be0adc555806b127a2c7a0ebc06903ae00740a68a0a83af053400e8a6b03ae0f3401582ce83af0534048801d056e2d020a6c09101ff01a43f183c3009e097472682d5183a1e2c6c6835f01d705fc075845c812301a40488a0101222c4c00e8091029a296407f848d083e08d2051c65d014503fe048814d003a296452f8e4d1daa03fc58b414d829a024400e8b0e829b024412e878b1b1a057432e814d091a107c051414d809e307401481d71b6e31ec0a68f6d15b1075e7268b1704ba1e2c0ae804f183a1b4c374859d03ae3b5458e41d795b2129c0978060812309846af809081470f3460383d881230244051806905922d5c76a81d685ab0974162878b08f63632164c25d1c9a1e2c6c6829f171d0aa64fa82531df6281a0c6c20d005a39246da40918122028c03482a9031a3934509418d81460984154818c858f11f41ce418d809e393460e818d094e12945818ed51615063612e878b02ba013c60e8e4d005a0b1c76a8177074a05343698c910dd21d1c1ec83a90dae2bac0c68b6a858f00b45818db5025e1b4c3748060855301a41548a111daa167450c42a9893e0aa2155c129084a1b62154c2a90145095601681b91866305c12a86d4855309740278bbd183a083428a8069074e1104465827111d5098653782610123107c24683cd01463a443a2873f009e09740488bbc84c3028c13080690a9a097472685870f162a3414fc47d08b90246048878a84c3028c0348d7f0a9a0974130878b0b0e14541d38e0708fa29c212ac3ab19b508d61e6804f04ba2ef43c580910eb61d2c46f40a3803a2cfc14f802d04aa0aac2a6825d0b0e065c6d785590826007415480a30a0601ac2538db50da61d4c5a08ed50cea2d2410e81c3058e2ca411a86271dea2ada163c2471c210aae12a801d16823b542ce8b48855300745a1429f803a29aa130c41f091a0f3412e807900763a445de809b053e1d1212ac48d079a397a03cc0790e0907be00e8b3c8007000c71641bf884a079a0c2ccb9037d03ee07d876b0d6d05a62a68df5027605a41ff85070b02121c1db8ee90c9607a209cc1391dd503462a685851b1a133c33782cb1745007600e806791920b82010c0cb00cd007600e88c901a200841e1818481a3153430e83c300cd00762a6801d1d4e008412388c901a209746d78069032e363428181ef005e2b945888a0d1afa2d320f7c675043a38440e140df9d6615a2068c54d003a3a9c0688020803b037c0f7802f1656095477c801d1b5e08d427a82a90d9a1cc41558b4c846b09740bb823484ab07bc1634235886a36343c48adc83df016400ec02f003a28e4556802d03de00846e686d10d92095455080690e3227da0f7c02f1656007451c8aad005a23241308aa301061b443648069019627dc6958acc803b00bc595801d0592056c559823503de2924174825d1daa363454182f306c621ac4578273117107be00e802f16560b24559815b03dd08d600e82c902b600bc595854d05aa296c53f8a7d149206e41e8842705d21244766815f0dbe1b6c35f8759046a11c4129865d0b0d0b560178b2b156607be01085150ab215cc12e8d8d05e600bc15486d50d9a1afc0f742c9803a0b1e01082559192153405141ef974a0ba47a8810f10d622bc1a485a104e21db4455870903de095200ec54d07860a8400e42a9810600b4588401d805e2cac1308aa3058e0e3446483c3005e153412e8daf00d20b146fa8d8d05e60aa4225856700822f1c15f82ad00390b1e46480ca85532cac1d182e9117509861c682c704bf029c12e8daf193609846c68bc704be0aa2163c0ab01950ae60958a3885473044766429f8e7e02420f4c01705ad02460ae809105c611c2010c021005e2d2a0a6c9691b6a2a82032c14d011500860178b4f0ab2019401782b9165604cc0108069058d0086464838d00d20e8c01c82430a9a09746d780e91bea3634267802103d215a40f2829f0c1e195463e82a300962bfa15cc55900ca0ae4034802f058f2c4424a8a0c8573091c1c68daf00eb133c03a42ab87a20e3a151cc7d0b0a317c04d8db300a908be126829b153d079e097844483ab02d401241bd8d463742062c04119050196032802f16a101360de8039009a3d240f382c701860314117419d8072035c363822e81bf00bc5364065805e23241708a6c804300e42678023178e09e40f0802101be030c0324163858a005c218404185722f1c48d402f805e367c0348163142a010407cc58f142d01060348163142a24cc49880f9005e01041c6825d03aa284c1128d0900d6166c50c82d5140e30a40ce41d580d2058c2cc8a14833b30e4627806b0eea27d20b1c06901f201040b18a17113e3b7464a4163878624cc49882c5085a10ac7148d0081f300bc6cf8069141e01a4464802f0082058c0ce874719220204099812901f2281a0b1c02f07960e340ea40f9807224cc4fa8161016a16bc0b180f9020207ee164874283bb055c0fd41d78b3a2d7a0eacca500d5046e1e18e9e808b249c021c3ef1aad00be0178043008a06040ea404383ae077402180450302009c020802f0796046c539894d14e201a426f8e8f0a8a27a43a28731195a0dc451b84f5195e08cc1dc828283af) (q (ReplayFast.packedGroup 6 0x8c35280330b0636342678269194d00ce00a80230ab2007400980c9003e1a940284023800e090c2ac801d0026032400a854d1bea31f412e81d304421d0c01c80d0802b008c2ac801d0026032400f80070a9a090c074825d022e37d40d1843f0b0e09d46e880150a9a1384273856103d1008e011854d1bea001c1218559003a004c064825d1b5e074c0fc85110442070a011c023000e014c0098033000e090c11183a301d212fc02488ea8067001c12181d28047156400e80130192007c003854d09c2139c2b081e90ab2007400980c9003e15842a682c5018a1f4200fc013000e153400f8023006619b46fa81170fa208042c185690a1e09bc02640338a9a01542b380550066007a02ac00700aa001c009801f0046014433a856501d236bc5e382ad00ea0e0a011c0070046015612185688047001c27384e1003e15340f48565002636bc01181d2803f001c121801e80830bdc5f5401f800e007c2a68df50ad2004c6e980510cce38a402083c71dd225c40eb80670f1201b40e9837d04ba36bc4778743178e023c15f817f051a00e402a406d800e076c0e68aff03b20b2c05d80dd1dee37ca033c569000e004c1bb8067004636ba028c54d0fa1007e03480070486004c2a685690fa2010433d85b911c60f0c1d184bb17822f2c2508401122a247c20689168027001c2ac801f00260dac28086590c1e153448d8df509ca1cec028813b0cda078c29b8d0d0ba634d426585c280a31534280891b0cb237d42728d0f0e7637440de835b0d4a3d040f9822703c60ff43af40138ab20dac00f854d000e13942808659123637d439d8051027619b433981e30a6e34340098d35073a0fec04e85fa80a3007c2a6800709ca38642808659123637d439d80510cce01b204ec039197901b6280804f03560e745f781c90a6e17f42fc82c307fa170a028c501123619ec2dc85ab0a02013c1ce88dd17de0abc0e4893e803f001c028801f00a70f0c6804051800e139c00f873b0ab20144029836b18e5014e302801e80a315346fa404981de035c0718b7f15e9007e034801e8067001c2a68df502c5007e02480070e76153446480b7000e012446480530a9a37d4019824d0e76007c0bc85691d72192c31c85c307f6130c10f83a701d5007e024805300661584028801f06ee130a00fc09d0a9a37d44648007049a007c05940519192001c12683a700da36347c881d900a101b61ba854d1bea093412d806d03420ce40b482971ab101b61408c8103b6073403640538092153446480070e76014c05bcd0109ce07a2029c00700660124464809d0a9a37d4126873b00a615a475c864b0c7234c42e183fb0195014e00380330092232404e854d1bea093439d84e701be0dcc0728053016e19cc2e1828d07f606743af858104f502de6fa820102e6073a029c007009200cc46480b7074e014a072c8c904da3dac3c540df800e232404e83b70a9a37d403380b303b6073457f80e501da120205bc3b70a9a37d4126873b016e15a475c864b0c72170c1fd81bb0902037c5c940b78ac23bba024c0b7000e00cc024873b0a9a0b4c68088e3119237d42738039064a0c7c13c85c281df03fc5138af881c712742478af281af12c43ae849915f502de003854d1bea23240248d0100660b4c71480b7016715346fa88c9000e02740ce806680a30dd419883590c360142036c25b1ab234c4076839880a30dd409c4049806601440a48007053600e4126873b0a9a37d4024864b0c7215840818e791bba170c06583db05be08ba024c3a7000e00cc126856900a20524024805380a6001c273854d1bea00e41e3824d013a232400f819d1c66006c1cc806706e605bc16180e301de0cca033c25d1eb501460038033029a01262d78ec1074e2f84703403380ce01440038bd10cca0f1c1278e231ba601241028d33054a00cc71481d101ae0f7c036839880a3001c10184e700ce0f1c39d854d11c623246fa82a50b86300c05b80510532077c0598d3080a3001c27383c711c60a94464873b0a9a37d42e18d3307be032c2a68df5006e093c5e8801b00a2078457f826b0cde3632101c067078e33b40034033809208140198899004a080c69940d7806602dc13080d684f302dc06c826187ba0b320b7c05302dd097e1e68472846b10cc6a642058be6198a0fec1fd1206241a0fec1fd06060c0448241fd91fe0bfc48041f38d7a199c67e41ef96563d7415c8a7c83af254c003409d84b602743c541d384ba09e2077cee101dd02ce12d8d8d0cde2fe200fc0390032007c0598aff03c20a641618d590409072e48781d303e61a3c488419d844234c414a416f9d6a03ae698839880cf001c121806901d209743c58d8d06be019c075825d1b1a1e2c034829e829b09743c58d8d000e090c0748069053e00e41af824302fe0b2c76381d1039615a40fe827881ff2e441434067800e32cc2a68df5119209743c58c970486088413c837d1b1a0d7c0748e0502e221ec0bb867b17960672003c067000d0166124805881bf05bc33a848481970e9c1cc4059806a04f4611400780b22c4402c800703dd0246048887c800f3934003409190fe0bec440400781fe0164536805900d2283402c8b4f00b2001c12e878b02ba08341558b4a800f09746c6878b06be05740278c1d01960834016807f0da21b4c36486e90e0a001c37784d50121) (ReplayFast.packedGroup 6 0x2b0c0948866802f005c56a8aef15da373464887470b362bc4144825d00d614046e58e9115d1005e01780bd014e390c00b8bbd18b6363c684803b161e2d0403c8b42802f00bc06b80a7168e2c6c56181491c2a373421281290f3e1c7460c4003802e2324017800314d629944f48039003629dc1e78051148a04c406d8a75048601d4112894f09ca131c14c82bd0c4202443a387450ea232dc7458a3714e201346818c268123266c53b40759f3e29da028ca65014e059c1a2878506f60a6451b82ef012208441218a74803700bc535804f14ca001c12e8c5b013629d4522815d026216645398501073a16241f9847d01ee29c41e681a6800700bc00d8a0b140e00e4027800313fe014450b83cf01b62854121854b1caa1b5436685930d7e32dc50989f5044a253c27281d505320af40db8c55009901460178a0b000627fc253804f140e001c12e809b142a032403a8a11084a05dc4fa4003814e0d143c2805113ea057400140e39bd20f5c624409d81d62d0a00dc09d003602746db86d30ea61b54391812f005200e407180e9000e253c2638b35051e188418587211d160b9c5618c2716c903a66db86d30ea61ba409784a7005e10ec1e480e9165203645a240e9894e013c074804f166a2db470f80b716ca075461384d11395038e01780e3168e2d0c00380eb8b322d12071cdb70d9a2e9436a86bf025e00e402780e3000e2cd460a810709e607547c98ac281c736dc36986e9025e129c07180e984ba061c04d40e7958205dc5b140e59666166459840e39b6e1b4c3a9812f094e2cd45b680d99892305204ec02f01b202740728edd01c6163c5a240e5879e2b6c0998dea81c7089421d80a702ce0d143c28e1506f6040414c82ef05ca17f425d84a10b2a21b459b409d81b200bc06f80d9013a03f412180a702ce03761bd8cea813b164c04e40d9805e02f40148097000e097406c8d0900d62b6c576804f0f161404064839d0b1211f457440d9800e03640538c5b019e390a06ccaeb0b322bb204bcb4715de2cd402780a7068a025c7c38ac2813b163c5b34053894e267200bc8c901b2005c0298a7701b629d47ab8f9e80a700bc535804f01b2060414d803904ba014c13280c5027e0272029c00701b901062cc8a72802f232406c801701b6006c5cc8f571929006e1e78c14802f036409784a7005e0a6c01c80171416285c027825d0136057404086cd0da62e943748753031203c42d789f51e0a314c6f7401781b204bc253823f1b6e1b5436986bf0dd2005c1128f571c6606dc00d804104ba026c71e8f5a80832db46b8859b04a63d845b8401781b236dc36986e9025e00bc05e84a700a62da45a1825d19661e2c0ae81891ebe10ec00383c91b6e1b4c3a984a7157e24f477a8b610c4205f46a9801706e60102029cdb719221d1c017823f0b323054747859d00a6001c12e8b4516c62dbc1ca8f6080a708fc5a3871d072a014c08340dd808e29ca06cc0d901ba03f47ab858f15d9037611f8eef06ea029c197861501ba3c6401780df8b262d0a06ec0a7068a0d546eb40d9805e0364577800704ba2bb42cd8af106ee3d6c112828881b302f411f8eef06ea029c06b832f04ee18541aa8dd7168d035e1a2816116e62d1a068c02f167d033e2cc8b428197331c2ae40c9883e123403a40c5809e14043c5839d0b120d7c78540bd9dca2692024c0b51e92012205dc3d10e7902de561823116690276280809d073902ce0f58210813b2fbc79780d880eb04cc71580ce80db107c0f34067803e0b62029c4f31c650056003801500a62d3202acecd0e5e25ea013c17b0f09005634080130982009c0368681093a00540038b530cbe01d459583630786015448688a104e6019a03ac9a900650056036802700261a0425f849d000e2d4c32f8015078e09240334015800e2d2c34084bf14da04bc20f8b5307aa197c24e86810a9601a450680151b6e1b5c36686950e72214433e882a80db004c0138ae480cf0f4c47d40559aee19dc30c8292804f009c0038595199e29da013c5950b3a01541e18013004e1a040038aef13822da40348a17127a2b0c14183c30c9e2c140a2819f056500ce123803280ab16540098007079a2bbc5ae8069182a285a009c013169a001c00980538b2a2d92010c1b919e500760538167048e3b7a009c0ab00a6007432f8681000e004c0348a0d00aa00840a78a6d00ce2cf4036811519ea109c7718ab880db2cf4506865f07420fdc08a891d084e039c67f8ab880cf2cac05383451bae1e1455c82151cd20bbc093814b117d01560348a0d1dba2c4401583d51696107c02a8b3d070a019c5958ce91a4e29b2033c0a705a2094c79a405580d2283476e8b110056029c0b383451bae08b476f8ab904a63aac1248b2b1df629b2029c595003901460538069068a0aa46eb401d800e2d4c003849900a6007402883cd00d2053c50b8a770056305a00ec00700a2070400e8d2714ed0146003805080a7001c34080a7048e0dd41688e6911021a2c447405196363b742ce8b6880431a043278ea702a2091c1ba8eeb1aee34340e5401d96ba2c6c59a8dcd177202f200ac0291419004e5a7859116a5001e00a80130ab200740648021000d01367728f4a8093224411940338456077200fc2b5003d008e2aa8234803f0afc1604015800e090c2ac801d0026032400f80150a9a)))) (q (q (ReplayFast.packedGroup 6 0xc2045cba712f502262c98b5880f3190c26340679f3629da032c42907f611d4158864908b501861e7805980523c6a029c38109721ae435e8cf51cc207f2028ccf50e2e191419a4003824a109400140479216009201fc16d1d76024c12c8eb0807b1b9437386db0d92362408640178da21b4c36486e901ee28ec6a481888013005459b4003802e0c1a000c0030002232401e8009079e163c01f804700a2014c6938b1880a710942a5897b0d7e0eb43a040519a4e2cca023c1371a4e2b0201fc0ad176609044dc827d01ba019a01ec003000200f444f80a1079e10ec7cc81f7195200fc212858f168a2ccc3c2854b05d2057417787af19de32ea01fc58f158100f62c7889f01420f3c01e806b15da013c6eb824917a2152c7b9825315aa2ba40dc841f007d00f60508f9900b200f201fc7a7199900f61e78b451666013c6eb81310a963dcc1298b63083e00d409e81d50f3e06dc6664003800223240014037800e285400dc5991425005e17487548023166455f4009815a3e0a001c0a10006285c00387931c822854505838507960024508817713ea0ecc7c18a068013001c50a8e87002202847208a0b070a0f2c00489ff0a8a3c0c50382450b3202245094009826e38044fa83b30431000e05080030012006c01780bd002e00dc5a3803d0f26097464d859902ba05dc0be8d5316862adc10e812503da09fc59483610c5231c41084037894e02840278e411bae1e147b9825302ba2b0c2128125007e15146b786e500c1005e050802f017a005c5a3803d0f263a1c12e85990096166c5a18b4913c623bc122827f006e05d45ca40178142006c2538e41002e00fe6548b6c802f2d9420f81b91bae094c38e843b0a8a333425e87bc8013028409b80091b1e39f46d38b4700220e141e58e01054e00fa004c1370142002400b803d007e001c3c98ac116c60574212848d19c500fe6938b6c807b2d1c0038e42802f002409b80171d0e09740088e01006e0e141e583050b322afc1d98b30806f2d0455b8b29079a084200bc0a1168e1c741c28f83054d002609b80a1071a316c5b2871d158612340048e4304220652004c13718b62b0c050878500ca09240458b350226064c47040038142000c01780090142006c01784a704822f446c2811f002e390c01b8089168e013c3c28f7302ba03dc0c481530dca1d4405b403781422f440178e43048200dc0678e411bae0e5408384f31786079200dcaef1c8201aa00bc0a117a209040178e43002e02245b28aef0e3a151420f8f83166a387c4d7874e802f00bc06780a11c823592001c003070a0f2c00b89891636001c6848050802f04dc0508bb3049609041bc83b9002e0a9c5b640179bea09da001c0a10006002658d8e41161d000e05e813701422ecc12582411c8609dc5a38b351586385c38e821080032324001801700360f3c4f48a570056251c4a5802f14d63e7c023849f1bd21d1c3a486ff0d9239f452280f71b7200040028009007e00f41058053146e347c61340538db61d440928e211e0a3644082828507d60fa42a385490b4d011e0178a6b14e212340298a6513361d1c3a2874d0b1e1d4436d86ff0dd629d400a8a79008e29140988e8b1db634f417f8cbe808f29940178a6b014e0d1402383810f0a1ecc51b82ef001a1ebc0ae82fd1a7d014e0178a6b0876163c53a8015003a29e41bb86451f0a12f435e852f0a4e24ba023c0a7068a385451b8a710a963b4a00dc01714ee00bc5358047003629c2023c25d0f16013c0038a75008200ee28082c70b11006e0178a6b18b62914253825d0f16057420f801b14e6140405185888037001c02340178006005c00d8a07140200b401d8a17079e00bc03c8a0a807704cc7bb86d30ea61b5435f8007142a18a41098a110b3600bc50c8a0b1e1e16641298f111425006e01d801700062324048809d019236dc6488747003615640038b3500a637a44dd89bf1b6e1b4c3a986e90da21b2409784a70052198407b8c6f1476063c0c4820b0b3e0cfc361876c80a70634064401b9b6e1b4c37486d50d7e04bc2538091005e006c12e80d700a609746db86d30ea604bc253802f01c6036459440e39b6e32443a386d30ea604bc253804f0f1614042c4839d182a3a3c23e8c49165d035e6db8c910e8e1b4c3a9812f005e03947428b4516ce1e2c106815d1d1e0aac07340c995b62bbc0998dcd000e1b4c6488aed0ea61d1c071409d805e02f40148181014e025c72080071a120272048c02f00522c6c5878b0d000e097462d813316321e2c56a8629094e032436b8b15084a05dc554407585d62df200bc003002e2804016802f141601d450b83cf00f301e46ca89fe80f3029c1a2878513ea057409489690a963d5203ac02f1416013c003825d142a1e2c6e68c910e8e166450985010b120e74748847d142101460848b18802f000c00b803b879e11b200bc8c9002e00ec0038b1b000e26ec4df8db70da61ba436886c9025e129c0148c6f1476063c02882548077232400b8db70da61ba436a86bf025e129c017801b04ba00ec029c99d168900ee4648017005e00ec587802f1b6e268c4cf86d30dd21b4436486d50d7e04bc0148f0f18de28ec0c780518416082401e833c8077097446480171b6e1b4c374812f00a5006e253802f168e2c6c0858b6c802f00bc00b8007048e2bbc0a480a701ae) (q (ReplayFast.packedGroup 6 0xdc55084a301ee020445a803f82ba009a01bc0ff0052053403484250026128c07b81330dae22a417f82bb17be22f2009c0ff01f63bec00982e904a6017c3c582430a09006e0758211012d000605388c900020dd400d803702c2018c175809301a23ac201bc06901ce029c07280cf00b202b42a180290252109404186cd18ea038c73e878501ba0574065401b800205241ba80a7003605840b280370361006e000814906ea029c46480d100b202b4094803f019e091c00d8051097603742508de301b1000603480ff01ce134c00080cf00b202b4014808300de1b320aace13001a357209ccf3f01c5040e09c810282a700d402c40cb87aa32d2045c5450195021e0458086829f001c072414d825e0a42092cf930421027612181248117027404580bd0c52045a0a2c0d709ae018209fc401080e08ea09dc4d71751000e00180ac8273000c054408197fe0202099c0f7094631aa092c437087238a437b411f816a3552076c0ed0006021208bc4d70056083437940bb870a02ea089c12710d103565e280d4821b119c00a401f855a007a06acbf1038a0352000c00103dd042e0008ece8213000410a4107800214f2081c001171504060008b8881ff000459540fd80022a0207dc00115ed03e60008a4881eb000451c40ef80022a0a076c00116ed03ae0008b8281d3000453f40e780022832072c00116a1038e0008b3c81bf00045a540dd80022d3206cc00116a9035e0008b4e81a7000457240d1800226a2067c00116a503260008a1c818b00045c640bd80022b3205bc00115f102b60008ab881530004567409d80022ab204bc0011595022e0008ac8811300045684087800227da042c001158d01e600089d080eb00045bc40718002286a035c00116e9019e0008a7a80cb00045bd406180022c4202fc00115ad016e0008a5a80b30004536405380022542020c1b703a900ee07a86e4806f006c25d400180d20002017c57d052500b60bb8784803b01d4031401b848e014432280fb1f09000e2a28002802f0bbc43f400984ba013c01d878a80030024000803700390006004801b0002283c464801d000e00bc00b8a0a803b00240008a0f0036285c2c7849b1429006e004801b005e282a00dc0090002283c464801d000e285400d825d0f16057462d89ff009e140401d8589073a284474784ad0cba0fcc12f401d942e325450b80f9142a007450084c70c86016a00ec9e9005a24cc00e89ff00fe1b5435f8edb05ce350c4fa8d67002628445038079160900764f489330296187c50c801508ce059404389f50027022c24b4009800200240098dab01a1004e0098e470011005e28083c50e3600d40aa8dbd038e09c41338c2d032e16241df85550c7a086c6a383170d4601c2009c009000236ac050822919522d6a008c035015a3322004c013005e00a4004800100222cfc00b81911681005e12e802f1b1e01ac00b81211d7e2ada008c01300120974014800718b6004457684ad002e04b40908b33158238c460b83cd16c5004600080090026007462d80290022010425680530052305c1e6859916c1014e12e878b18b6013c2808c2f018a0e742c4817108062efc1ed8571050501060c88ae8802300240098c5b04ba1e2c0bb804f00760a2400b81210021007612e878b18b600a45738635002e02140bb844316ad005e2568029002e31ea009c0091192004c12e8a45005e29ac3c5804f000e29d4320804102ba00bc53585010b120e7432e83f308fa29c41e684731d1d004e0038a7506120102004c0011192004c02f8009003a00bc06f8b46803b014c014802f003a2bbc05e83a7095a025c4978e0716da016404e405380a6018407e4059878610a4149854f0afa1e2c021806480a700bc014801d81120e9c03340098026017c0178009003a2d1c030806a803b004c02f8009003a2bbc029871d00b1014e01780bd012e2db4014842900f2014c58287850f162cd4129825904ce3bec0698b8701522b0a04bc029095a025c029809d8e3a305a04bc0290f16094c2a2807f0daa1e0c368405381ee12b40ae817717fa2b0a00ec01300be002400e83cf00a6018401482cf15d1014e1e7802f017a01e4582805900a62b6a03cc04f0a520aca029c3c308520a4c2a083cf005230cc60b86d509561afc03c8cd512f6094c6c38aa0803b004c02f8009079e00a42c78f1b15d9002601780290302002404b8b47003a02740468b70801300a40178089017a00245a0858f168a3b740198493002a2ca40298b48801300a40178089014e0d146eb8253013a02dc00e801500123bec56240b78b1e02345b74089814e39f40518ebb0cb62ca41298efb156d017e5ae808916ba0f3c05b805f16ae07fc5ae83cf190d017e5738dff0e8e324463d811f00be021205bc02f167e00a405383451bae2aec1298efb165a00742c78b5a802729bc53b8013148a036c53a894d0066004c5228a7701b629d405b8a7107860f3c6ff8a650e8e1b6c7668283146d02de52280db14ea0f0c4a68429052616540228a78802729dc0098f9e80cf059c4978e07055e0ab46894013929a019c76e803314ae29dc1e78a650eea28dc4bd87010e6a02dc5388013092629e4029c64300a502de73e8c251e4e29aa051c15106ea12d4079409d89720e040278e7d02ce05ac2fe8cf680f32bc403c8ad4812338a45c340318972) (ReplayFast.packedGroup 6 0x38c402c80dd00da037c6a182e7001d005e06980ff002e037c098801900b2054c0508d51007e03940dc815d0042377c38186dd0ea632ec70f80ad005a0372010c2e70096042200cc0d301fe005c06f813100d2039c015800307ce339403686d50d9a1b4406e86bf174a1b2400c814f04ba01bc09280ac8033000400bc06901ce03fc0698dab00b2339436a86bf03720014007cddf1db6003a002c2e71a860422001c0d3000a054c00b80dd00b2034446480191f3200fc6a8871b01fe039406f85451e0612440718003009e04f405a8171188a32c200bc00500b2008474180191f3200fc0848016807f1e4c3c2803e805b05dc0168793007f038c44f80ce8043034c00280591d0602b412482450032090407280ff02121c6c030812301be066c0dc84250c52000c38f8ddf18a21c0c0c18c6480330284009c00500b1003e0a780ce801b0be405681091c5d002e00a80d8800b01a40738029000a003c056800b01a6003406e81210a96020c0aa86cc801b00142a5800b01a6003c056812100f6001406d80e5113e038c2b9806901ce00a4010825301061e2c36a86cd02ba1afc5d2810f0212225c000400b801e02b400280a7001603942a1801301fe049c62786cd001a03744ca8eba801b2e946ae8cad001a1e9c071803f1a7d004e002800b01ca029c00780ad0ae601a407380290032037400980df0a36023406c4013884e0f542a1812912d21b3463a81391969002e00780050ae601a407380290016006400980dc8033028c000401380d2039c0148005001e002c056801901be25a400986cc8033091c0a886128027109c1ea854b048e029c4d7400b814e02b407f8109024e020c36a86cd0d7e2e945c28ea304a6002c75d8111084e0372007c0d11192004c00780d2802701a407380050026039402f801900c201cc071804f009a0374014854b0372020c36686d30dfa1ba411b8253140a026a02fc12f025a037c08d80fe809b00140bb816501a6227c071878b04a6152c7b6802180d2039c014805f00420182009c07b01b6034c06888c9001f029c009400580d2039c067825d029e30cc36a86cd0da61bc435f8753000a003c07f84d301a604b403180dd1c3e013406f406380be05dc21a873700c1003e0a7854504ba01a40738ec11c62018406e81b90276377c06b82e714ce350c1df80df185a018a002c0ad1192033c0a7806901ce30cc36a86f1001e0014030813b01ae0c2406981210da61ba403c80dd001201c203cc0d318da02b2038c8a501c5001612e80d1119208fc21f80a701a60484002400f815a033c0a7854500d2039c61986cd174a1b5435f80ff0212044c0938ddf1f1e057400781b91da22dcc03080dd00be034a02bc06101ae05141068056809b05046a183b90c8d001602f80dd0032039403d80db019e01a4073802900fa1b4436486cd174a1b5435f876704ba232411f807101b20ddc7b08207042e088411280d7175e038c3c5804d02ba02b40878f4705ce00145f58621011501c602f80dd00d2039c014807d0da61ba43668ba5093a3b040568039053602c202fc01901ca01a4073803701b201ec06d80cf00e2017c07140718012113a02fc0691912039a01bc02900f601f436886c90d9a2e9436a86bf01b6033c12e80d11192317c01b8dcb0aa601bc056805f01fe08fc7b08395044a2fca02fc05f024a023c62180de80df3a34778401980d2039c003801901fe01bc06c807101ba249c000407198f61b345d286d50d7e060400380cf113e038c027854b01a2232476680ad013a01c40ae809b04a6047c11c40718aea31ea037c0150302001c067889f01c60344464860d0002090c1e180770121006600c801e80c73a04071405f9df6360c08940198236006200dc42905261d5c24384b30afe006c33c404b83ea3942023c0a9113e021201bcc9b04ba372c72088ef0132317c266827f1aa608b4287401f800e000200ec5bd0b5a13841cd401b8866185c14940198786055c057864f0c5d000600080de8027058404984d3026a0dd400e81ac8023109c05d40018002004c66780a100d23e0c07f8011026e3a0c09e820f074212f425188c0802302847c180ff0022083c25180ed113e040a008c0a11f0603fc01a8069154a051c00883a1003205740b6810b0e4a006c24580e719c6038a00cc8c9012a02640d280190096096413181fb0a761e5403c40138142007c3c28ee5009e23247c1803501fe004c05a8c97027a07546228d850309004e0098ccf0946000c072401381a602847c180ff1bae094c3c2815d199e04dc009812b0159004e07280b301590006000805f019e036c07240018002004c0288047006e083a009c059002601a40734013802602d4014805f094604bc07b8db70daa1b4c35f86e903120574013878b04a6018c08e82e7019e152c11c4063883a0e5c774405f8002034a028c0fd113e019a023c069008d004e02c800100d2004c1078037008f032444f8070806f00a46db86d10d921c64071401380d2039c0008013015a091c014804f029a109406984a31b6e03dc09986d70daa1b3436983610c421afc5d286e9031205743c5856904a6095c067854b006e0b9c11e8104806f0cd41988beb019a030c02340138002056c01b8489015a03fc014814d084a004c6db81330d9a1b5c5d282ff19760574013878b115e09645ef4037829a))) (q (ReplayFast.packedGroup 5 0x19fc30b8310801b333c02988c9001a03bc00c801f078601141504019999e03e400b80f501d20034077800700a2014c07e80690002190c01980ff00aa016c01c84c70c7d0036006815d000e333c07c801701ea014c03480e7000203dc2578033020e03fc17483630076062a006c681000e333c028805311921e2c3c2802704b209b400e800107860a8400d80770a9e0fec33c8b8705662f0400640178032005a00ec10d01d1006614e8002802f00043ba8002801b072c48484510019004e0028002801f1514008400d854a2eda002ce7d1b1e00040078c25001a363c0538d7919860012007cd8f017e0002006c0ab096e05b46c78001188e19a46258429001e003479b80a71cfa0e0405180b901e635e40d984050f1e03fc17980c70b7a249c2ab825105261164070400d9192004c007800d0f1e0fcc0b684b71e6e363c61d81b3013e039c067805901c63d9c619400d807212dc0b6800f1b1e0004623866900260f6c79b828b1e2a05b43c582531c2e013c00984b718763d240608165035e03fc073805900520032009c16d1b1e00046258012801f12dc0b687571b1e0002002c67902fa0012004cdc70cfe00161ae809880070014000800900c2000c02c83c506f1000e00780ff01a601ec00280cf0012018400180d11192036c072800107da0fbc00e82b0801f0024030803901a601a40738005019e000c1f3812d113e038c027854b19ca1b5436686d30d7e2e94374800f04a6026c0ae8113015a006477880df00da0372007cf51046e0104056400580d2053c00480610006034c06888c901ce0014007815900b200a403f86d50da21b4c35f86c90dd2005c00c80ad02ae0fb41f7803918ce03dc636871901ba038c150804f08aa0084060823f114d00867a480250b8606dc0f88022803330f475f815d186e037200bc15900b200a40688121015a00e47468048801f00147cc80df001e02b4212800307ce034c0f38058801f037c00280e70012018400183e701a6097400780591caa00a403686d101ba1b24037400f82863612002c00900c203444648199029e03fc073800900c2000c1f380d300b204b467286d50da61c8c3a9800f01b20b744b7800501bd003e07f814f01ce33943668ba5025a0f9c01b80dd00da3b3406f80ad1e62039c67286d30dd23da2004c01700d2039c0158009015a003c35f86d51f3201fc02c400980d2039c01580170382000c1f380d31f32016400481bf01bd002602c806901ce048463d86d30dd21b4436486d50de2034446480f70e3231b407180dd0852002406780db01ca010c1e18292801301a4073814f0012015a007c1b9002e000c1f380d31f32) (q (ReplayFast.packedGroup 4 0x29c1d3800e80130024030806901ba00742138005000e00040738003019e035c07180a70296017408a80f1036a0362004c00d0011003e703892f1bae1e140d4802e801b001412180dd000e000400b86711dba1394701801501fe022400c80b68013002401c800501ba001c00b806901ce02f408083a70b16152c008806a801300e4002824301ba001c0348515074e162c052800f00120032007c005000e14542c580dd0002052c007813f023201d406280d50be9002600280070012083a007c005000e14542c580dd0002029c0a5813f0232035448c870b00c900160078003000a0372007c0e50036007403480e7001e038a00dc8c901ca000c0538c5b02ce0004067858d0036036200ec0170159006e25c801a80130024090806901ce00a42138c6d02be00f200dc14b1bc90066004806901ce0a8c672400980b2000c552800900b2000c464801700d200d461a8e0101fe039400c80870612000200cc00900b2000c01a8c351c0203fc0728005119201a407380df01ba018431481170422035c1ea8309019d003600b80468013001c0008ccf0036019c1e1801701ea003400280e9084e029c003806901ce007407783811f1200243358018803b03a4003811501f9006e667800d1192059c1bd8007000a0f0c027816b00323e2400a80ee8033) (ReplayFast.packedGroup 1 0x4c000800b0009000600180050012001c00088c9006100260048005000e00041e180690006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21852 : (runProg 6 (evenMask 217) (s21852,get4 s21852 0) p21852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h36 h38 h44 h56 h71 h74 h85 h88 h98 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s21852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4332 u22 22) u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),(R (R Z6796 u34 34) u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2217 u108 108),Z3100⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4802 u8 8) u22 22),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u88 Z1253 88) u120 120),(R Z7014 u104 104),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,(R Z2430 u103 103),Z3264⟩,⟨⟨(R u74 Z603 74),Z5601,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1507,Z7478,Z1507,Z1507⟩,Z2626,Z3521⟩,⟨⟨Z777,(R (R Z6310 u34 34) u98 98),Z777,Z777⟩,⟨(R u88 Z1652 88),(R Z7807 u104 104),(R u88 Z1652 88),(R u88 Z1652 88)⟩,Z2850,Z3862⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1026 88),Z6872,(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u37 Z2281 37),Z3158⟩,⟨⟨(R u88 (R u71 Z382 71) 88),(R Z4888 u8 8),(R u88 (R u71 Z382 71) 88),(R u88 (R u71 Z382 71) 88)⟩,⟨Z1355,(R (R Z7297 u34 34) u98 98),Z1355,Z1355⟩,(R u44 Z2447 44),Z3291⟩,⟨⟨Z673,(R Z5774 u36 36),Z673,Z673⟩,⟨Z1540,Z7554,Z1540,Z1540⟩,(R u56 Z2658 56),Z3602⟩,⟨⟨Z818,(R (R Z6534 u34 34) u98 98),Z818,Z818⟩,(R (R (R Z1866 u98 98) u104 104) u108 108),(R u56 (R Z2882 u24 24) 56),(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4572 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1133 88),Z6930,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2345,Z3197⟩,⟨⟨(R u74 Z489 74),(R Z5150 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1391 91),(R (R Z7359 u34 34) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2486 u104 104) u108 108),Z3339⟩,⟨⟨(R u74 Z704 74),Z6040,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1560 27),(R (R Z7736 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2700,Z3668⟩,⟨⟨Z883,(R (R Z6564 u34 34) u98 98),Z883,Z883⟩,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R u121 Z2944 121),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4724,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u71 Z1194 71),Z6957,(R u71 Z1194 71),(R u71 Z1194 71)⟩,Z2379,Z3233⟩,⟨⟨(R u91 Z546 91),(R Z5447 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),Z7441,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2574,Z3449⟩,⟨⟨(R u71 Z752 71),Z6094,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1606,(R (R Z7759 u34 34) u98 98),Z1606,Z1606⟩,Z2796,Z3784⟩,⟨⟨Z930,Z6700,Z930,Z930⟩,(R u121 Z2106 121),(R u121 Z2980 121),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4364 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z992,Z6836,Z992,Z992⟩,Z2222,Z3105⟩,⟨⟨(R Z296 u69 69),(R (R Z4808 u8 8) u22 22),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7024,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2435,(R u56 Z3272 56)⟩,⟨⟨Z621,Z5735,Z621,Z621⟩,⟨(R Z1524 u22 22),Z7484,(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2639,Z3536⟩,⟨⟨(R Z799 u8 8),(R (R Z6364 u34 34) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7813 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2857 u103 103) u120 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,Z6878,Z1031,Z1031⟩,(R u101 Z2304 101),Z3178⟩,⟨⟨Z390,Z4914,Z390,Z390⟩,⟨(R u91 Z1378 91),(R (R Z7310 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2451,Z3297⟩,⟨⟨Z680,Z5854,Z680,Z680⟩,⟨Z1544,(R (R Z7688 u34 34) u98 98),Z1544,Z1544⟩,Z2676,Z3615⟩,⟨⟨Z822,(R (R (R Z6540 u34 34) u98 98) u104 104),Z822,Z822⟩,(R u37 Z1879 37),(R u121 Z2930 121),(R (R Z3992 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1137 88),(R Z6938 u104 104),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R Z2355 u38 38),Z3201⟩,⟨⟨(R u74 Z499 74),Z5190,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1399 27),(R Z7371 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2516 121),Z3353⟩,⟨⟨(R u74 Z709 74),(R (R Z6062 u34 34) u98 98),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1570 27),(R (R Z7740 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2714 37),Z3691⟩,⟨⟨Z910,Z6578,Z910,Z910⟩,(R (R Z1957 u98 98) u104 104),(R u57 Z2949 57),(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z183,(R Z4755 u8 8),Z183,Z183⟩,⟨(R u88 Z1232 88),Z6988,(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2388,Z3240⟩,⟨⟨(R u91 Z555 91),(R (R Z5465 u22 22) u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),(R (R Z7448 u34 34) u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R Z2588 u98 98),Z3472⟩,⟨⟨Z757,Z6250,Z757,Z757⟩,⟨(R u88 Z1634 88),(R (R Z7764 u34 34) u98 98),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R Z2801 u120 120),Z3817⟩,⟨⟨Z934,(R (R Z6721 u34 34) u98 98),Z934,Z934⟩,(R u44 Z2118 44),(R u57 (R u27 Z3012 27) 57),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4416,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1012 u24 24),(R (R Z6843 u34 34) u98 98),(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u44 Z2229 44),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z334 71),(R Z4831 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1329,Z7029,Z1329,Z1329⟩,Z2439,Z3277⟩,⟨⟨(R Z643 u5 5),Z5751,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1528,(R (R (R Z7523 u34 34) u98 98) u104 104),Z1528,Z1528⟩,Z2645,Z3564⟩,⟨⟨Z804,(R (R Z6496 u34 34) u98 98),Z804,Z804⟩,⟨(R Z1787 u36 36),Z7836,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u56 Z2864 56),Z3880⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4536,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1035,Z6917,Z1035,Z1035⟩,(R u101 Z2313 101),Z3186⟩,⟨⟨Z406,(R (R Z5092 u22 22) u36 36),Z406,Z406⟩,⟨(R u91 Z1382 91),(R (R Z7343 u34 34) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2455,Z3306⟩,⟨⟨Z687,(R (R Z5990 u34 34) u98 98),Z687,Z687⟩,⟨Z1548,(R (R Z7693 u34 34) u98 98),Z1548,Z1548⟩,Z2688,Z3642⟩,⟨⟨Z827,(R (R Z6552 u34 34) u98 98),Z827,Z827⟩,(R u37 Z1885 37),(R u121 Z2934 121),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4671,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u85 85),Z6943,(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2369,Z3205⟩,⟨⟨(R u74 Z506 74),(R Z5379 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1421 91),(R Z7376 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2532 121),Z3375⟩,⟨⟨Z713,(R Z6072 u104 104),Z713,Z713⟩,⟨(R u91 Z1585 91),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2734 101),Z3743⟩,⟨⟨Z918,(R Z6616 u104 104),Z918,Z918⟩,(R u37 Z1969 37),(R u57 Z2955 57),Z4128⟩⟩,⟨⟨⟨Z188,(R Z4759 u8 8),Z188,Z188⟩,⟨(R u88 Z1239 88),(R (R Z6996 u34 34) u98 98),(R u88 Z1239 88),(R u88 Z1239 88)⟩,Z2406,Z3247⟩,⟨⟨Z565,(R (R Z5471 u22 22) u36 36),Z565,Z565⟩,⟨(R Z1495 u85 85),(R (R Z7452 u34 34) u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2592 u98 98),Z3495⟩,⟨⟨(R u71 Z761 71),Z6258,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1642,(R (R Z7768 u34 34) u98 98),Z1642,Z1642⟩,(R Z2805 u120 120),Z3830⟩,⟨⟨(R u27 Z945 27),Z6729,(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2164 u98 98) u108 108),(R u121 (R u91 Z3040 91) 121),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z6847 u34 34) u98 98),Z1019,Z1019⟩,(R u44 Z2239 44),(R u121 Z3143 121)⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),(R Z4852 u8 8),(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u74 Z1347 74),Z7034,(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2443,(R u56 Z3281 56)⟩,⟨⟨(R Z668 u69 69),(R Z5763 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1535,(R (R Z7528 u34 34) u98 98),Z1535,Z1535⟩,Z2649,Z3574⟩,⟨⟨Z813,Z6520,Z813,Z813⟩,(R Z1813 u103 103),(R u56 Z2871 56),Z3884⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4556 u36 36),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z6924 u104 104),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R u101 Z2322 101),Z3193⟩,⟨⟨(R u65 Z443 65),Z5127,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2477,(R Z3314 u120 120)⟩,⟨⟨Z700,Z6008,Z700,Z700⟩,⟨Z1552,Z7719,Z1552,Z1552⟩,(R Z2696 u120 120),Z3661⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6560 u34 34) u98 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1892 101),(R u121 Z2940 121),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4688,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 (R u71 Z1182 71) 88),Z6950,(R u88 (R u71 Z1182 71) 88),(R u88 (R u71 Z1182 71) 88)⟩,Z2375,Z3209⟩,⟨⟨(R u74 Z510 74),(R Z5431 u22 22),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1425 91),Z7406,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2559,Z3441⟩,⟨⟨Z717,Z6088,Z717,Z717⟩,⟨(R u91 Z1592 91),(R (R Z7755 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2753,Z3752⟩,⟨⟨Z924,Z6682,Z924,Z924⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2976 121),Z4148⟩⟩,⟨⟨⟨Z193,(R Z4793 u8 8),Z193,Z193⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z7000 u34 34) u98 98),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,Z2421,Z3259⟩,⟨⟨(R u74 Z592 74),(R Z5492 u22 22),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1500,(R Z7467 u104 104),Z1500,Z1500⟩,Z2616,Z3510⟩,⟨⟨Z766,Z6286,Z766,Z766⟩,⟨Z1648,(R Z7774 u104 104),Z1648,Z1648⟩,(R u56 Z2813 56),Z3858⟩,⟨⟨(R u91 Z971 91),Z6775,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2179 44),Z3089,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4344 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z6797,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2219 u108 108),(R Z3101 u108 108)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4804 u8 8) u22 22),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7015 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2432 u103 103),(R u56 Z3266 56)⟩,⟨⟨(R u74 Z605 74),Z5636,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1513,Z7479,Z1513,Z1513⟩,Z2627,Z3522⟩,⟨⟨Z787,(R (R Z6312 u34 34) u98 98),Z787,Z787⟩,⟨Z1655,(R Z7809 u104 104),Z1655,Z1655⟩,(R (R Z2853 u103 103) u120 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4504,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1027 88),Z6873,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u37 Z2284 37),Z3172⟩,⟨⟨(R u71 Z384 71),(R Z4889 u8 8),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u27 Z1364 27),(R Z7299 u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u44 Z2448 44),Z3293⟩,⟨⟨Z674,(R Z5776 u36 36),Z674,Z674⟩,⟨Z1541,Z7555,Z1541,Z1541⟩,(R u56 Z2660 56),Z3603⟩,⟨⟨Z819,(R (R Z6535 u34 34) u98 98),Z819,Z819⟩,(R (R Z1867 u98 98) u104 104),(R u57 Z2915 57),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4580 u36 36),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1134 88),Z6935,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2348,Z3198⟩,⟨⟨(R u74 Z491 74),(R Z5154 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1393 91),(R (R Z7360 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2487 u104 104) u108 108),Z3341⟩,⟨⟨Z705,Z6044,Z705,Z705⟩,⟨(R u27 Z1564 27),(R (R Z7737 u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u37 Z2703 37),Z3670⟩,⟨⟨Z898,(R (R Z6566 u34 34) u98 98),Z898,Z898⟩,(R u101 Z1939 101),(R u121 Z2945 121),(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z172,Z4728,Z172,Z172⟩,⟨(R u88 Z1228 88),Z6958,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2380,Z3234⟩,⟨⟨(R u91 Z548 91),(R Z5452 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),(R (R Z7444 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2578,Z3469⟩,⟨⟨Z753,Z6095,Z753,Z753⟩,⟨Z1622,(R (R Z7760 u34 34) u98 98),Z1622,Z1622⟩,Z2797,Z3786⟩,⟨⟨Z931,Z6702,Z931,Z931⟩,(R u121 Z2109 121),(R u121 Z2981 121),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4368 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,(R (R Z6839 u34 34) u98 98),Z1003,Z1003⟩,(R u44 Z2224 44),(R u57 Z3106 57)⟩,⟨⟨(R Z297 u69 69),(R (R Z4810 u8 8) u22 22),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7025,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u44 Z2436 44),(R u56 Z3273 56)⟩,⟨⟨(R Z639 u5 5),Z5736,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1525 u22 22),Z7485,(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2641,Z3539⟩,⟨⟨Z800,Z6380,Z800,Z800⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7815 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 Z2860 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4527,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1032 88),Z6879,(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u101 Z2307 101),Z3179⟩,⟨⟨(R u88 Z391 88),Z5076,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u91 Z1379 91),Z7311,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2452 44),Z3300⟩,⟨⟨Z681,Z5872,Z681,Z681⟩,⟨Z1545,(R (R (R Z7689 u34 34) u98 98) u104 104),Z1545,Z1545⟩,Z2677,Z3616⟩,⟨⟨Z823,(R (R Z6546 u34 34) u98 98),Z823,Z823⟩,(R u37 Z1880 37),(R u121 Z2931 121),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4652,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1138,Z6940,Z1138,Z1138⟩,Z2365,Z3202⟩,⟨⟨(R u74 Z501 74),(R Z5375 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1401 27),(R Z7372 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2523 121),Z3359⟩,⟨⟨(R u74 Z710 74),(R (R Z6063 u34 34) u98 98),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1571 27),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3692⟩,⟨⟨Z911,Z6582,Z911,Z911⟩,(R u37 Z1959 37),(R u57 Z2950 57),Z4052⟩⟩,⟨⟨⟨Z184,(R Z4756 u8 8),Z184,Z184⟩,⟨(R u88 Z1233 88),(R (R Z6992 u34 34) u98 98),(R u88 Z1233 88),(R u88 Z1233 88)⟩,Z2392,Z3241⟩,⟨⟨(R u91 Z557 91),(R (R Z5466 u22 22) u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1476,(R (R Z7449 u34 34) u98 98),Z1476,Z1476⟩,Z2589,Z3475⟩,⟨⟨(R u71 Z758 71),Z6252,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1636,(R (R Z7765 u34 34) u98 98),Z1636,Z1636⟩,(R Z2802 u120 120),Z3823⟩,⟨⟨Z935,Z6725,Z935,Z935⟩,(R u44 Z2129 44),(R u57 (R u27 Z3014 27) 57),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u24 24),(R (R Z6844 u34 34) u98 98),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u44 Z2230 44),(R u121 Z3137 121)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z4839 u8 8) u36 36),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R Z1330 u10 10),Z7031,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u44 Z2440 44),(R u56 Z3278 56)⟩,⟨⟨Z647,Z5752,Z647,Z647⟩,⟨Z1531,(R (R Z7525 u34 34) u98 98),Z1531,Z1531⟩,Z2646,Z3566⟩,⟨⟨Z807,Z6498,Z807,Z807⟩,(R Z1788 u36 36),(R u56 Z2865 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4544,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,Z6918,Z1039,Z1039⟩,(R u101 Z2316 101),Z3187⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5093 u22 22),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1383 91),Z7347,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2464,Z3309⟩,⟨⟨Z691,(R (R Z5992 u34 34) u98 98),Z691,Z691⟩,⟨Z1549,(R (R Z7694 u34 34) u98 98),Z1549,Z1549⟩,Z2693,Z3644⟩,⟨⟨Z828,(R (R Z6554 u34 34) u98 98),Z828,Z828⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z2935 121),(R Z4007 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z6944,Z1148,Z1148⟩,Z2371,Z3206⟩,⟨⟨(R u74 Z507 74),Z5403,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1422 91),Z7384,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2537,Z3376⟩,⟨⟨(R u74 Z714 74),Z6078,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1586 91),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2738 101),Z3746⟩,⟨⟨Z920,Z6660,Z920,Z920⟩,(R u37 Z1970 37),(R u121 Z2973 121),(R Z4132 u22 22)⟩⟩,⟨⟨⟨Z189,(R Z4760 u8 8),Z189,Z189⟩,⟨(R u88 Z1241 88),(R (R Z6997 u34 34) u98 98),(R u88 Z1241 88),(R u88 Z1241 88)⟩,Z2407,Z3251⟩,⟨⟨Z570,(R Z5474 u22 22),Z570,Z570⟩,⟨Z1496,(R Z7462 u104 104),Z1496,Z1496⟩,(R Z2593 u98 98),Z3496⟩,⟨⟨Z763,Z6272,Z763,Z763⟩,⟨(R u88 Z1643 88),(R Z7771 u104 104),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2806,Z3835⟩,⟨⟨(R u27 Z954 27),Z6730,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2170,(R u121 (R u91 Z3041 91) 121),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1021 88),(R Z6848 u104 104),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u44 Z2242 44),(R u121 Z3144 121)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4861 u8 8) u36 36),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u74 Z1350 74),Z7035,(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2444,(R u56 Z3282 56)⟩,⟨⟨(R Z669 u69 69),(R Z5765 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1537,(R (R Z7529 u34 34) u98 98),Z1537,Z1537⟩,Z2651,Z3575⟩,⟨⟨Z815,Z6522,Z815,Z815⟩,(R Z1814 u103 103),(R u56 Z2873 56),Z3886⟩⟩,⟨⟨⟨Z88,(R Z4560 u36 36),Z88,Z88⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z6926,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,Z2329,Z3194⟩,⟨⟨(R u65 Z447 65),(R Z5128 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),(R (R Z7356 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2482 u104 104) u108 108),(R Z3315 u120 120)⟩,⟨⟨Z701,Z6016,Z701,Z701⟩,⟨(R u27 Z1554 27),Z7720,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2697,Z3663⟩,⟨⟨(R u65 Z859 65),(R (R Z6561 u34 34) u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1898 101),(R u121 Z2941 121),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4700,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 Z1183 88),(R Z6951 u104 104),(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2376,Z3210⟩,⟨⟨(R u74 Z511 74),(R Z5432 u22 22),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1426 91),(R (R Z7434 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2563,Z3443⟩,⟨⟨Z721,Z6090,Z721,Z721⟩,⟨(R u91 Z1596 91),(R (R Z7756 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 Z2764 56),Z3754⟩,⟨⟨Z925,Z6684,Z925,Z925⟩,(R u121 Z2093 121),(R u121 Z2977 121),(R Z4152 u36 36)⟩⟩,⟨⟨⟨Z247,(R Z4794 u8 8),Z247,Z247⟩,⟨(R (R u88 Z1250 88) u120 120),(R Z7001 u104 104),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,Z2424,Z3260⟩,⟨⟨(R u74 Z593 74),(R Z5493 u22 22),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1501,Z7474,Z1501,Z1501⟩,Z2621,Z3512⟩,⟨⟨(R u71 Z768 71),Z6288,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u88 Z1649 88),(R Z7775 u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u56 Z2815 56),Z3859⟩,⟨⟨(R u91 Z973 91),Z6776,(R u91 Z973 91),(R u91 Z973 91)⟩,Z2207,Z3093,(R Z4320 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4348 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z6803,Z985,Z985⟩,(R Z2220 u108 108),(R Z3102 u108 108)⟩,⟨⟨(R Z294 u69 69),(R (R Z4806 u8 8) u22 22),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7022,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2433 u103 103),(R u56 Z3269 56)⟩,⟨⟨Z608,Z5656,Z608,Z608⟩,⟨Z1519,Z7482,Z1519,Z1519⟩,Z2630,Z3524⟩,⟨⟨Z796,Z6328,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7810 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2855 u103 103) u120 120),Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 Z1028 88),Z6874,(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u37 Z2285 37),Z3173⟩,⟨⟨(R u88 (R u71 Z385 71) 88),(R Z4891 u8 8),(R u88 (R u71 Z385 71) 88),(R u88 (R u71 Z385 71) 88)⟩,⟨(R u27 Z1371 27),Z7301,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2449,Z3294⟩,⟨⟨Z675,(R Z5780 u36 36),Z675,Z675⟩,⟨Z1542,Z7556,Z1542,Z1542⟩,(R u56 Z2665 56),Z3613⟩,⟨⟨Z820,(R (R Z6536 u34 34) u98 98),Z820,Z820⟩,(R (R Z1868 u98 98) u108 108),(R u57 Z2923 57),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4584 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1135 88),(R (R Z6936 u34 34) u98 98),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R Z2351 u38 38),Z3199⟩,⟨⟨(R u74 Z495 74),Z5176,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1395 27),(R (R Z7361 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u57 Z2490 57),Z3351⟩,⟨⟨Z707,Z6060,Z707,Z707⟩,⟨(R u27 Z1565 27),(R (R Z7738 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3689⟩,⟨⟨(R Z906 u22 22),(R (R Z6568 u34 34) u98 98),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u101 Z1940 101),(R u57 Z2947 57),(R Z4040 u8 8)⟩⟩,⟨⟨⟨Z175,Z4732,Z175,Z175⟩,⟨(R u88 Z1229 88),(R (R Z6982 u34 34) u98 98),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2381,Z3236⟩,⟨⟨(R u91 Z550 91),(R Z5462 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,(R (R (R Z7445 u34 34) u98 98) u104 104),Z1446,Z1446⟩,Z2580,Z3470⟩,⟨⟨Z754,Z6096,Z754,Z754⟩,⟨(R Z1628 u24 24),(R (R Z7761 u34 34) u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2798,Z3811⟩,⟨⟨Z932,Z6715,Z932,Z932⟩,Z2112,(R u121 Z2982 121),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4384 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1005,(R (R (R Z6840 u34 34) u98 98) u104 104),Z1005,Z1005⟩,(R u44 Z2226 44),(R u57 Z3112 57)⟩,⟨⟨(R Z298 u69 69),(R (R Z4811 u8 8) u22 22),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7027,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2437,Z3274⟩,⟨⟨(R Z640 u5 5),Z5737,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1526 u22 22),(R (R Z7512 u34 34) u98 98),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2642,Z3540⟩,⟨⟨(R Z801 u8 8),Z6389,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1765,(R Z7817 u104 104),Z1765,Z1765⟩,(R u56 Z2861 56),Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1033 88),Z6880,(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R u101 Z2310 101),Z3180⟩,⟨⟨(R u88 Z393 88),(R Z5078 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u91 Z1380 91),(R Z7312 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2453 44),Z3302⟩,⟨⟨Z685,Z5954,Z685,Z685⟩,⟨Z1546,(R (R Z7691 u34 34) u98 98),Z1546,Z1546⟩,Z2681,Z3619⟩,⟨⟨Z824,(R (R Z6548 u34 34) u98 98),Z824,Z824⟩,(R u37 Z1882 37),(R u121 Z2932 121),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4664,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1139,Z6941,Z1139,Z1139⟩,Z2367,Z3203⟩,⟨⟨(R u74 Z502 74),(R Z5376 u36 36),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u27 Z1403 27),(R Z7373 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2525 121),Z3372⟩,⟨⟨Z711,(R (R Z6064 u34 34) u98 98),Z711,Z711⟩,⟨(R u91 Z1580 91),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2729 101),Z3696⟩,⟨⟨Z913,Z6590,Z913,Z913⟩,(R u37 Z1960 37),(R u57 Z2951 57),(R Z4084 u36 36)⟩⟩,⟨⟨⟨Z185,(R Z4757 u8 8),Z185,Z185⟩,⟨(R u88 Z1235 88),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u88 Z1235 88),(R u88 Z1235 88)⟩,Z2403,Z3245⟩,⟨⟨(R u91 Z558 91),(R (R Z5467 u22 22) u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1483,(R (R Z7450 u34 34) u98 98),Z1483,Z1483⟩,(R Z2590 u98 98),Z3489⟩,⟨⟨(R u71 Z759 71),(R (R Z6254 u34 34) u98 98),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u88 Z1640 88),(R (R Z7766 u34 34) u98 98),(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R Z2803 u120 120),Z3826⟩,⟨⟨Z936,Z6726,Z936,Z936⟩,(R u74 Z2150 74),(R u121 (R u91 Z3029 91) 121),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4432 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1015 u24 24),(R (R Z6845 u34 34) u98 98),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u44 Z2235 44),(R u121 Z3138 121)⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),(R Z4842 u8 8),(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R Z1331 u10 10),Z7032,(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u44 Z2441 44),(R u56 Z3279 56)⟩,⟨⟨(R Z665 u69 69),(R Z5754 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1533,(R (R Z7526 u34 34) u98 98),Z1533,Z1533⟩,Z2647,Z3568⟩,⟨⟨Z809,Z6510,Z809,Z809⟩,Z1799,(R u56 Z2867 56),Z3882⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4548,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6921,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u101 Z2317 101),Z3188⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5095 u22 22),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1384 91),Z7349,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2465,(R Z3311 u120 120)⟩,⟨⟨(R u74 Z698 74),Z5994,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1550,(R (R Z7695 u34 34) u98 98),Z1550,Z1550⟩,(R Z2694 u120 120),Z3645⟩,⟨⟨Z829,(R (R Z6556 u34 34) u98 98),Z829,Z829⟩,(R u101 Z1890 101),(R u121 Z2936 121),(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z141,Z4676,Z141,Z141⟩,⟨(R (R Z1173 u7 7) u24 24),Z6945,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,Z2372,Z3207⟩,⟨⟨(R u74 Z508 74),Z5405,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1423 91),(R (R Z7401 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2541,Z3378⟩,⟨⟨(R u74 Z715 74),Z6080,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1590 91),(R (R (R Z7747 u34 34) u98 98) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2740 101),Z3749⟩,⟨⟨Z921,Z6662,Z921,Z921⟩,(R u37 Z1972 37),(R u121 Z2974 121),Z4140⟩⟩,⟨⟨⟨Z190,(R Z4761 u8 8),Z190,Z190⟩,⟨(R u88 Z1244 88),(R (R Z6998 u34 34) u98 98),(R u88 Z1244 88),(R u88 Z1244 88)⟩,Z2415,Z3257⟩,⟨⟨Z582,(R Z5479 u22 22),Z582,Z582⟩,⟨(R Z1498 u85 85),(R Z7463 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2594,Z3508⟩,⟨⟨(R u71 Z764 71),Z6280,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u88 Z1646 88),(R Z7772 u104 104),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u56 Z2808 56),Z3841⟩,⟨⟨(R u91 Z964 91),(R (R Z6769 u34 34) u98 98),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u44 Z2172 44),(R u44 Z3069 44),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4468,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1022 88),(R Z6861 u104 104),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z2276,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z380 71),(R (R Z4863 u8 8) u36 36),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u74 Z1352 74),Z7036,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2445,Z3283⟩,⟨⟨(R Z670 u69 69),(R Z5767 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1538,(R (R Z7530 u34 34) u98 98),Z1538,Z1538⟩,(R u56 Z2652 56),Z3579⟩,⟨⟨Z816,Z6526,Z816,Z816⟩,(R Z1817 u103 103),(R u56 Z2876 56),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4564 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6927,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2341,Z3195⟩,⟨⟨(R u65 Z450 65),Z5131,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),(R (R Z7357 u34 34) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2483 u104 104) u108 108),(R Z3316 u120 120)⟩,⟨⟨(R u74 Z702 74),Z6022,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1558 27),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2698 u120 120),Z3665⟩,⟨⟨(R u65 Z866 65),(R (R Z6562 u34 34) u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1899 101),(R u121 Z2942 121),(R Z4023 u8 8)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4704,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 (R u71 Z1184 71) 88),Z6953,(R u88 (R u71 Z1184 71) 88),(R u88 (R u71 Z1184 71) 88)⟩,Z2377,Z3211⟩,⟨⟨(R u91 Z541 91),(R Z5441 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z7438,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2568,Z3446⟩,⟨⟨Z724,Z6092,Z724,Z724⟩,⟨(R u91 Z1597 91),(R (R Z7757 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2778 u22 22) u38 38),Z3756⟩,⟨⟨Z927,Z6692,Z927,Z927⟩,(R u121 Z2096 121),(R u121 Z2978 121),Z4156⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4800 u8 8) u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z7010 u104 104),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,Z2427,Z3262⟩,⟨⟨Z596,(R Z5507 u22 22),Z596,Z596⟩,⟨Z1503,Z7475,Z1503,Z1503⟩,Z2623,Z3517⟩,⟨⟨(R u71 Z770 71),Z6308,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u88 Z1650 88),Z7789,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2845,Z3860⟩,⟨⟨(R u91 Z977 91),Z6777,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2211,Z3096,(R Z4324 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4360 u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,(R (R Z6829 u34 34) u98 98),Z989,Z989⟩,(R Z2221 u108 108),(R Z3103 u108 108)⟩,⟨⟨(R Z295 u69 69),(R (R Z4807 u8 8) u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7023,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2434 u103 103),Z3271⟩,⟨⟨(R Z616 u108 108),Z5691,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1521 u22 22),Z7483,(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z2632,Z3525⟩,⟨⟨(R Z798 u8 8),(R (R Z6362 u34 34) u98 98),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7811 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2856 u103 103) u120 120),Z3873⟩⟩,⟨⟨⟨Z35,(R Z4516 u36 36),Z35,Z35⟩,⟨Z1030,Z6875,Z1030,Z1030⟩,(R u37 Z2291 37),Z3174⟩,⟨⟨(R u88 (R u71 Z387 71) 88),(R Z4906 u22 22),(R u88 (R u71 Z387 71) 88),(R u88 (R u71 Z387 71) 88)⟩,⟨(R u27 Z1377 27),Z7303,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2450,Z3296⟩,⟨⟨Z679,Z5851,Z679,Z679⟩,⟨Z1543,Z7558,Z1543,Z1543⟩,Z2675,Z3614⟩,⟨⟨Z821,(R (R (R Z6538 u34 34) u98 98) u104 104),Z821,Z821⟩,(R (R (R Z1870 u98 98) u104 104) u108 108),(R u57 Z2929 57),(R (R Z3991 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4588 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1136 88),Z6937,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R Z2353 u38 38),Z3200⟩,⟨⟨(R u74 Z497 74),Z5177,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1398 27),(R Z7362 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 Z2499 57),Z3352⟩,⟨⟨(R u74 Z708 74),(R (R Z6061 u34 34) u98 98),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1566 27),(R (R Z7739 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2712 37),Z3690⟩,⟨⟨(R Z908 u22 22),(R Z6570 u104 104),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u101 Z1941 101),(R u57 Z2948 57),(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z176,(R (R Z4753 u8 8) u22 22),Z176,Z176⟩,⟨(R u88 Z1230 88),Z6986,(R u88 Z1230 88),(R u88 Z1230 88)⟩,Z2382,Z3239⟩,⟨⟨(R u91 Z554 91),(R (R Z5464 u22 22) u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R (R Z7447 u34 34) u98 98),Z1447,Z1447⟩,Z2585,Z3471⟩,⟨⟨(R u71 Z755 71),Z6098,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R Z1631 u24 24),(R (R Z7763 u34 34) u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2800 u120 120),Z3816⟩,⟨⟨Z933,Z6717,Z933,Z933⟩,Z2117,(R u57 (R u27 Z3003 27) 57),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1011 u24 24),(R (R Z6842 u34 34) u98 98),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u44 Z2227 44),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4812 u8 8) u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1307,Z7028,Z1307,Z1307⟩,Z2438,(R u56 Z3275 56)⟩,⟨⟨(R Z642 u5 5),Z5750,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1527,(R (R Z7522 u34 34) u98 98),Z1527,Z1527⟩,Z2644,Z3563⟩,⟨⟨(R Z803 u8 8),(R (R Z6494 u34 34) u98 98),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1786 u36 36),Z7833,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u56 Z2862 56),Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4532,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1034 88),Z6881,(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u101 Z2311 101),Z3181⟩,⟨⟨(R u88 Z396 88),(R Z5090 u22 22),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u91 Z1381 91),Z7317,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 Z2454 44),Z3303⟩,⟨⟨Z686,Z5966,Z686,Z686⟩,⟨Z1547,(R (R Z7692 u34 34) u98 98),Z1547,Z1547⟩,Z2687,Z3620⟩,⟨⟨Z826,(R (R Z6550 u34 34) u98 98),Z826,Z826⟩,(R u37 Z1883 37),(R u121 Z2933 121),(R Z4003 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4668,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1140,Z6942,Z1140,Z1140⟩,Z2368,Z3204⟩,⟨⟨(R u74 Z504 74),(R Z5377 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1404 27),(R Z7375 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2529 121),Z3373⟩,⟨⟨Z712,Z6066,Z712,Z712⟩,⟨(R u91 Z1584 91),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2732 101),Z3742⟩,⟨⟨Z914,Z6594,Z914,Z914⟩,(R u37 Z1961 37),(R u57 Z2953 57),Z4096⟩⟩,⟨⟨⟨Z187,(R (R Z4758 u8 8) u36 36),Z187,Z187⟩,⟨(R u88 Z1238 88),(R (R Z6995 u34 34) u98 98),(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2404,Z3246⟩,⟨⟨Z560,(R (R Z5470 u22 22) u36 36),Z560,Z560⟩,⟨(R Z1494 u85 85),(R (R Z7451 u34 34) u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2591 u98 98),Z3491⟩,⟨⟨Z760,(R (R Z6256 u34 34) u98 98),Z760,Z760⟩,⟨(R u88 Z1641 88),(R (R Z7767 u34 34) u98 98),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2804,Z3829⟩,⟨⟨(R u27 Z941 27),Z6727,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u74 Z2162 74),(R u121 (R u91 Z3038 91) 121),(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4444,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1016 88),(R (R Z6846 u34 34) u98 98),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u44 Z2236 44),(R u121 Z3142 121)⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),(R Z4847 u8 8),(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨Z1344,Z7033,Z1344,Z1344⟩,(R u44 Z2442 44),Z3280⟩,⟨⟨(R Z666 u69 69),(R Z5761 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1534,(R (R Z7527 u34 34) u98 98),Z1534,Z1534⟩,(R u56 Z2648 56),Z3572⟩,⟨⟨Z810,Z6512,Z810,Z810⟩,Z1801,(R u56 Z2870 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4552,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z6922 u34 34) u98 98),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u101 Z2320 101),Z3192⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5100 u22 22),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1385 91),(R (R Z7353 u34 34) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2471,(R Z3312 u120 120)⟩,⟨⟨Z699,Z6006,Z699,Z699⟩,⟨Z1551,(R (R Z7696 u34 34) u98 98),Z1551,Z1551⟩,(R Z2695 u120 120),Z3647⟩,⟨⟨Z830,(R (R Z6558 u34 34) u98 98),Z830,Z830⟩,(R u101 Z1891 101),(R u121 Z2938 121),(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4684,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 (R u71 Z1180 71) 88),(R (R Z6949 u34 34) u98 98),(R u88 (R u71 Z1180 71) 88),(R u88 (R u71 Z1180 71) 88)⟩,Z2374,Z3208⟩,⟨⟨(R u74 Z509 74),Z5409,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1424 91),(R Z7403 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2554,Z3380⟩,⟨⟨(R u74 Z716 74),Z6084,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1591 91),(R (R Z7754 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2748 u85 85),Z3750⟩,⟨⟨Z922,Z6666,Z922,Z922⟩,(R u56 Z2019 56),(R u121 Z2975 121),Z4144⟩⟩,⟨⟨⟨Z192,(R Z4765 u8 8),Z192,Z192⟩,⟨(R u88 Z1248 88),(R (R Z6999 u34 34) u98 98),(R u88 Z1248 88),(R u88 Z1248 88)⟩,Z2418,Z3258⟩,⟨⟨(R u44 Z583 44),(R Z5491 u22 22),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1499 u85 85),(R Z7466 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2600,Z3509⟩,⟨⟨(R u71 Z765 71),Z6282,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u88 Z1647 88),(R Z7773 u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u56 Z2811 56),Z3854⟩,⟨⟨(R u91 Z970 91),(R Z6771 u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u44 Z2175 44),Z3074,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4476 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z6871,Z1025,Z1025⟩,(R u37 Z2278 37),Z3155⟩,⟨⟨(R u71 Z381 71),(R (R Z4865 u8 8) u36 36),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u74 Z1353 74),Z7296,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u44 Z2446 44),(R u56 Z3284 56)⟩,⟨⟨Z671,(R Z5771 u36 36),Z671,Z671⟩,⟨Z1539,Z7534,Z1539,Z1539⟩,(R u56 Z2654 56),Z3598⟩,⟨⟨Z817,(R (R Z6533 u34 34) u98 98),Z817,Z817⟩,(R (R (R Z1865 u98 98) u104 104) u108 108),(R u56 (R Z2881 u24 24) 56),(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4568 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1132 88),Z6928,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2342,Z3196⟩,⟨⟨(R u74 Z488 74),Z5137,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1390 91),(R (R Z7358 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2485 u104 104),Z3326⟩,⟨⟨(R u74 Z703 74),Z6038,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1559 27),(R (R Z7735 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2699 u120 120),Z3666⟩,⟨⟨(R Z878 u85 85),(R (R Z6563 u34 34) u98 98),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z1901 101),(R u121 Z2943 121),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4708,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u71 Z1193 71),Z6954,(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2378,Z3219⟩,⟨⟨(R u91 Z544 91),(R Z5443 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z7440,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2571,Z3447⟩,⟨⟨Z728,Z6093,Z728,Z728⟩,⟨(R u91 Z1598 91),(R (R Z7758 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2784,Z3776⟩,⟨⟨Z929,Z6696,Z929,Z929⟩,(R u121 Z2102 121),(R u121 Z2979 121),Z4160⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4801 u8 8) u22 22),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u88 Z1252 88) u120 120),(R Z7011 u104 104),(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,(R Z2429 u103 103),Z3263⟩,⟨⟨(R u74 Z602 74),Z5591,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1504,Z7476,Z1504,Z1504⟩,Z2624,Z3519⟩,⟨⟨Z773,(R (R Z6309 u34 34) u98 98),Z773,Z773⟩,⟨Z1651,(R Z7803 u104 104),Z1651,Z1651⟩,Z2847,Z3861⟩,⟨⟨(R u91 Z979 91),(R (R Z6783 u34 34) u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2214,(R Z3099 u108 108),(R Z4328 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21852 ok21852)
