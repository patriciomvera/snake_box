import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s39994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608610) (lf 14362935382) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171361) (lf 1135039060915486832) (lf 106115557171361) (lf 106115557171361)) (node (lf 1144046262788374758) (lf 738665108900970504) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 900812293645844612) (lf 14362894422) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350181) (lf 8412426952121298173980) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832804037) (lf 882803942382665736) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 990868890009862156) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1026937276360065108) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 8855211866882985787432) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114554583) (lf 84670381686810) (lf 17114554583) (lf 17114554583)) (node (lf 9445881521099734106302) (lf 6051252716781923729434) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 1080973873275338796) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098341) (lf 1071960072789655603) (lf 8121098341) (lf 8121098341)) (node (lf 3326221) (lf 882795691481890852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3342685) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855906) (lf 123159664394326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1459221260487139332) (lf 9372062998708729348180) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 13577380161132323242032) (lf 8781496930589865377800) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11544002701) (lf 878307490923020316) (lf 11544002701) (lf 11544002701)) (node (lf 103915460010125) (lf 9150368772665060474908) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120868889) (lf 1112473779751305228) (lf 8120868889) (lf 8120868889)) (node (lf 16980599003) (lf 8781713105571002810380) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349897) (lf 1080989267981631588) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466519) (lf 8265006128515753967656) (lf 1466519) (lf 1466519)) (node (lf 1843361) (lf 846775146974248992) (lf 1843361) (lf 1843361)) (node (lf 70926889525313) (lf 990876586591256602) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 105014166282383) (lf 95669054717996) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138589) (lf 1117002670428586030) (lf 106115557138589) (lf 106115557138589)) (node (lf 1941739) (lf 1071977664975962163) (lf 1941739) (lf 1941739)) (node (lf 3490079) (lf 9445723847825856102436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 136355548954736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 9372081019704308629600) (lf 876623) (lf 876623)) (node (lf 2056419) (lf 6936615359831718608908) (lf 2056419) (lf 2056419))) (node (node (lf 1237139) (lf 1035935128222482476) (lf 1237139) (lf 1237139)) (node (lf 16040583343) (lf 9298023790048298139676) (lf 16040583343) (lf 16040583343)) (node (lf 14698569883) (lf 1062947927746248716) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 8117288046444081840142) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 981886983952621714) (lf 125354526933016) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526441) (lf 9298113868637915480104) (lf 12953526441) (lf 12953526441)) (node (lf 7315693637) (lf 135800692277284) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751857) (lf 8781713113267584204826) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 53330676293657) (lf 126455514972206) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 8486457139288823463994) (lf 4362592315) (lf 4362592315)) (node (lf 13429788193594314358828) (lf 7231754255613330292744) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3244337) (lf 1071986461069115440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 101166412513416) (lf 963880281621315608) (lf 101166412513416) (lf 101166412513416)) (node (lf 16107962568) (lf 1112466082901360648) (lf 16107962568) (lf 16107962568)) (node (lf 16712114389) (lf 720652909414711308) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295670941) (lf 109964250579008) (lf 14295670941) (lf 14295670941)) (node (lf 11216124826914795126824) (lf 8855473069064303984668) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510733455517) (lf 882783600276701198) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 1152999578522746894) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682651) (lf 131951865233436) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845856923) (lf 9150620980841263448104) (lf 16845856923) (lf 16845856923)) (node (lf 1099008066820014244) (lf 120954265763888) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195139) (lf 7231970441589584003104) (lf 3195139) (lf 3195139))) (node (node (lf 8265006124671624773784) (lf 126456320278586) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819226783) (lf 9372026958916594040896) (lf 12819226783) (lf 12819226783)) (node (lf 69826572574823) (lf 6051225685288554807304) (lf 69826572574823) (lf 69826572574823)) (node (lf 3277117) (lf 8781713136357328388164) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286727) (lf 3260747) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 16107765872) (lf 95119098552483) (lf 95119098552483)) (node (lf 869299194305118368) (lf 8412724220483030745172) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1144045712696983726) (lf 8707601867903835865096) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 106507) (lf 16107724912) (lf 106507) (lf 106507)) (node (lf 59927477755949) (lf 8264898035527627112476) (lf 59927477755949) (lf 59927477755949)) (node (lf 1761367) (lf 1112518859460280328) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 7231970430594467725324) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7895918115861830975622) (lf 1135023667417153620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 7822203205952626606120) (lf 134702859460773) (lf 134702859460773)) (node (lf 139653010899102) (lf 1112496870435356698) (lf 139653010899102) (lf 139653010899102)) (node (lf 70927023841377) (lf 8117288053041151606810) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 18144022421519) (lf 102265856147496) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 8412724198492798189612) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1621361844068073572) (lf 1112510067393658948) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3260687) (lf 1153011673150652452) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 125359358771296) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 954873085387358340) (lf 9150666042126304673878) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17248952557) (lf 8781532959386884407304) (lf 17248952557) (lf 17248952557))) (node (node (lf 9961593097067773902854) (lf 1080971123422527516) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1062952877763625100) (lf 7084387479601361141788) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1549304248956256280) (lf 806234502648332300) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114816699) (lf 6051225688587089690638) (lf 17114816699) (lf 17114816699))) (node (node (lf 85232590831888008332066826) (lf 1117024662070427760) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1368215) (lf 9298023796645367906344) (lf 1368215) (lf 1368215)) (node (lf 141302345474209) (lf 990890335050367008) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926620958785) (lf 7231970438291049119770) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10671579279) (lf 116559775957036) (lf 10671579279) (lf 10671579279)) (node (lf 139101174472861) (lf 900822192135553076) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925347) (lf 1071986461069115443) (lf 1925347) (lf 1925347)) (node (lf 3277089) (lf 882808885621522480) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 139654620758136) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794243) (lf 9298276031209849946212) (lf 1794243) (lf 1794243)) (node (lf 1859763) (lf 8781289767206029213708) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176664227982) (lf 1117002669220626460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605909) (lf 1112519959240359948) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180253) (lf 738668407435853838) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129505521691) (lf 86871887822876) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 9150548923247225389096) (lf 16711622825) (lf 16711622825)) (node (lf 130307497681093) (lf 1112510065246175268) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224686273) (lf 6936714450018637217824) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10625756967207516225560) (lf 139649654702126) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341807) (lf 9298276008120105762874) (lf 4228341807) (lf 4228341807)) (node (lf 139104127639781) (lf 9445363544462503018504) (lf 139104127639781) (lf 139104127639781)) (node (lf 3375413) (lf 8707746011679214305340) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188963496369373188) (lf 3441023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15772016813) (lf 7896161310237346398232) (lf 15772016813) (lf 15772016813)) (node (lf 14295916691) (lf 806229004821676040) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 8707583855704349605900) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087250788484) (lf 1116999922857476160) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466419) (lf 9372026939125384740892) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 990869991333789710) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 8781496933888400261134) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386186381) (lf 92369580261406) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 9372062974519473537064) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449927779) (lf 130849266098224) (lf 7449927779) (lf 7449927779)) (node (lf 3383707) (lf 9445579730438756728864) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 1008923977697722454) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438324271) (lf 8117261021547782684680) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408193) (lf 9445795936206219739228) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 117661971955796) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620096901280) (lf 8855464092651374805076) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 62129856946225) (lf 882780298319101960) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1206980094170578948) (lf 109964250251288) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926403915789) (lf 9150341751067296202780) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510272597) (lf 1112519958971924488) (lf 6510272597) (lf 6510272597)) (node (lf 136905708437688) (lf 9445579719443640451084) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3825475609) (lf 1117010368419266646) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123072213014) (lf 6862999535715749363752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8657838173) (lf 1071941381091909658) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808577) (lf 738675004505620506) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10551816850933027094542) (lf 117659019165736) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139101174472891) (lf 8855464070661142249516) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621361844068057128) (lf 1112518863486812228) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3162395) (lf 8781496945983028166692) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 11745435815) (lf 138553498501216) (lf 11745435815) (lf 11745435815)) (node (lf 179227241136206) (lf 8855473106447699329120) (lf 179227241136206) (lf 179227241136206)) (node (lf 2056437) (lf 9445723832432693313544) (lf 2056437) (lf 2056437))) (node (node (lf 95668115988614) (lf 1080971123556745246) (lf 95668115988614) (lf 95668115988614)) (node (lf 61027123601455) (lf 8264979100320919928860) (lf 61027123601455) (lf 61027123601455)) (node (lf 12765696388745191374874) (lf 76973800292364) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2072701) (lf 8117261024846317568014) (lf 2072701) (lf 2072701))) (node (node (lf 120407194837147) (lf 1144050657881211000) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543157) (lf 1080973873006903336) (lf 4362543157) (lf 4362543157)) (node (lf 15772459235) (lf 1071944679626792992) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002361) (lf 9445579727140221845530) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7010483411371519295630) (lf 126455380754476) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905906333) (lf 9298023803242437673012) (lf 139100905906333) (lf 139100905906333)) (node (lf 68726792478765) (lf 1153052358504087662) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195173) (lf 1153024867290284080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 3825606697) (lf 8264843990133075312664) (lf 3825606697) (lf 3825606697)) (node (lf 909391) (lf 9298240003512342544486) (lf 909391) (lf 909391)) (node (lf 8121131093) (lf 693631311650439180) (lf 8121131093) (lf 8121131093))) (node (node (lf 12147990675) (lf 1080971125033140276) (lf 12147990675) (lf 12147990675)) (node (lf 35737416622121) (lf 8412724189696705167388) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725718556701) (lf 806229005224329230) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 8707601871202370748430) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537319477261) (lf 102265050841116) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751533025091634) (lf 9150593959243499175976) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134706081079461) (lf 1071955128611618852) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956119745) (lf 8781388857392947822624) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 106113677910169) (lf 123157382692916) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 1135017070146060352) (lf 8523341871) (lf 8523341871)) (node (lf 139104396091565) (lf 639585917098639368) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408183) (lf 8781641074365243818044) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188972293469052932) (lf 13087473688) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15772016803) (lf 9150548914451132366872) (lf 15772016803) (lf 15772016803)) (node (lf 8043744303020015894674) (lf 1112477078017802248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040562678857908) (lf 6936714439023520940044) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838675991) (lf 117661167542358) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 7822176178857304195102) (lf 417811) (lf 417811)) (node (lf 1135030266232520860) (lf 1071955127135223822) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14093889002893577470062) (lf 8781532962685419290638) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 14832378013) (lf 105563719991326) (lf 14832378013) (lf 14832378013)) (node (lf 68723570860085) (lf 7084360466799689891884) (lf 68723570860085) (lf 68723570860085)) (node (lf 135255904018598) (lf 140746078707760) (lf 135255904018598) (lf 135255904018598)) (node (lf 3260681) (lf 9445615759235775758368) (lf 3260681) (lf 3260681))) (node (node (lf 15235063971) (lf 123158187999296) (lf 15235063971) (lf 15235063971)) (node (lf 35737953509409) (lf 1117015866312949856) (lf 35737953509409) (lf 35737953509409)) (node (lf 110620845065368920025317422) (lf 6051252706886319079432) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3195229) (lf 1335431) (lf 1335431)) (node (lf 125905424130181) (lf 131955623329876) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 9298194957620464107604) (lf 1613893) (lf 1613893)) (node (lf 8657969261) (lf 1152996279987863560) (lf 8657969261) (lf 8657969261))) (node (node (lf 95118293049477) (lf 1026927927625547800) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218149) (lf 8412490002516081475612) (lf 15906218149) (lf 15906218149)) (node (lf 6510272537) (lf 1153057303420731400) (lf 6510272537) (lf 6510272537)) (node (lf 8389615675) (lf 9445615748240659480588) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520954929289) (lf 1117015865977405536) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515671) (lf 7822257249148155150376) (lf 1515671) (lf 1515671)) (node (lf 1843421) (lf 1153057304628690970) (lf 1843421) (lf 1843421)) (node (lf 70926889590897) (lf 8781388854094412939290) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 105014166282395) (lf 131952670539816) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399599773) (lf 9372062976718496792620) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255283307) (lf 1153029268759904324) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 8781532974780047196196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 136354743648356) (lf 15503515811) (lf 15503515811)) (node (lf 1468229559387799558) (lf 9298240000213807661152) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 2056439) (lf 5682236762817187397644) (lf 2056439) (lf 2056439))) (node (node (lf 95668115988614) (lf 1026927928699289640) (lf 95668115988614) (lf 95668115988614)) (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832853147) (lf 882803942651101196) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492541) (lf 6051252710184853962766) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 837756402579759250) (lf 105563317338136) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526453) (lf 8265096200508301541416) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 1153057305031344160) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358969585) (lf 9445615755937240875034) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 53328528793625) (lf 139649520484396) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 9298023806540972556346) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429788193594314408036) (lf 5903588682303826657288) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326245) (lf 1153029265336860720) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 7822194189957278826520) (lf 101716168319113) (lf 101716168319113)) (node (lf 16107962568) (lf 9372081028500401651824) (lf 16107962568) (lf 16107962568)) (node (lf 7852564533) (lf 8707556834106585333772) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295474329) (lf 954870335869190202) (lf 14295474329) (lf 14295474329)) (node (lf 62125695672361) (lf 9371954881531346681884) (lf 62125695672361) (lf 62125695672361)) (node (lf 12839492372788973043740) (lf 98415820537870) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224522429) (lf 882783596853985294) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10478164998020239958042) (lf 117658213859356) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107355) (lf 8855464068462118993960) (lf 12685107355) (lf 12685107355)) (node (lf 1099008066820260004) (lf 107764152565808) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506747171569856) (lf 990879885126139936) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 123708011454621) (lf 105565599039546) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114341567) (lf 9371954901322555981888) (lf 17114341567) (lf 17114341567)) (node (lf 1135039063399415980) (lf 8707502788712033533960) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3359035) (lf 9445804925813288452156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001325701) (lf 13087653934) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344124076) (lf 9298185917435860516888) (lf 128655344124076) (lf 128655344124076)) (node (lf 121510330785989) (lf 98415417884680) (lf 121510330785989) (lf 121510330785989)) (node (lf 2040055) (lf 8781388846397831544844) (lf 2040055) (lf 2040055))) (node (node (lf 10671562903) (lf 138551888470140) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 900814494748737576) (lf 1466515) (lf 1466515)) (node (lf 15101288607) (lf 806232304564568090) (lf 15101288607) (lf 15101288607)) (node (lf 17249067259) (lf 9445723835731228196878) (lf 17249067259) (lf 17249067259))) (node (node (lf 12684861581) (lf 125354929586206) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311925) (lf 9297996777246626889772) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040425) (lf 990895284127760444) (lf 6913040425) (lf 6913040425)) (node (lf 3195149) (lf 8781713116566119088160) (lf 3195149) (lf 3195149))) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241696) (lf 1117018065336205412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203907735783) (lf 8117288043145546956808) (lf 140203907735783) (lf 140203907735783)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 15034024032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 1135043458961997944) (lf 141300197728441) (lf 141300197728441)) (node (lf 1080995317913796782) (lf 6936714436824497684488) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7379454317793297612932) (lf 15033983072) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 6346436651858344083484) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443482325) (lf 990890333439754248) (lf 16443482325) (lf 16443482325)) (node (lf 991349) (lf 1062926485121531916) (lf 991349) (lf 991349))) (node (node (lf 10671546503) (lf 1035944475614822484) (lf 10671546503) (lf 10671546503)) (node (lf 12685090997) (lf 9150359772062875484200) (lf 12685090997) (lf 12685090997)) (node (lf 17114554527) (lf 135800021188634) (lf 17114554527) (lf 17114554527)) (node (lf 2105473) (lf 720660605996105754) (lf 2105473) (lf 2105473))) (node (node (lf 18144022454295) (lf 94569274638376) (lf 18144022454295) (lf 18144022454295)) (node (lf 95507501207548606221221916) (lf 1117002670294368300) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7584129065) (lf 1071960077420576828) (lf 7584129065) (lf 7584129065)) (node (lf 3162383) (lf 990882084149395492) (lf 3162383) (lf 3162383)))) (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 126458199326806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 9372081013107238862932) (lf 125908377215173) (lf 125908377215173)) (node (lf 141303419363565) (lf 9445579717244617195528) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 94568470126724) (lf 109964250284060) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304812884133) (lf 6862999529118679597084) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967193) (lf 720652909616037900) (lf 8120967193) (lf 8120967193)) (node (lf 16980598971) (lf 9445795892225754628108) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635278472) (lf 1117018065000661092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564839) (lf 8412580081105698816040) (lf 1564839) (lf 1564839)) (node (lf 17248821409) (lf 1112492472791433248) (lf 17248821409) (lf 17248821409)) (node (lf 70926889394241) (lf 1062934181702926362) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10805829775) (lf 102266124582956) (lf 10805829775) (lf 10805829775)) (node (lf 139101174472885) (lf 9150539919346505515054) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040943843) (lf 1071977669606621276) (lf 16040943843) (lf 16040943843)) (node (lf 3178785) (lf 8781713118765142343716) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3309935) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (node (lf 647179) (lf 8855473108646722584676) (lf 647179) (lf 647179)) (node (lf 2056403) (lf 7231763265011608305676) (lf 2056403) (lf 2056403))) (node (node (lf 1269907) (lf 1080971124496269356) (lf 1269907) (lf 1269907)) (node (lf 16040452239) (lf 1026930676673052700) (lf 16040452239) (lf 16040452239)) (node (lf 16846119067) (lf 1112518859728715788) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 8707583856803861233678) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 126454038577176) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 9371900844932887904296) (lf 12953526425) (lf 12953526425)) (node (lf 7315693605) (lf 846775147242684452) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751841) (lf 9445795899922336022554) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10625612834976808796184) (lf 131953073193006) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 9150539925943575281722) (lf 4362592303) (lf 4362592303)) (node (lf 132507057873125) (lf 8117197971152999383048) (lf 132507057873125) (lf 132507057873125)) (node (lf 3260721) (lf 1153051255569743920) (lf 3260721) (lf 3260721)))) (node (node (node (lf 747680011046158471) (lf 3359103) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 101166412497032) (lf 1008916277895102488) (lf 101166412497032) (lf 101166412497032)) (node (lf 5839167571) (lf 806222407751811080) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 6936696424625011425292) (lf 16712114357) (lf 16712114357))) (node (node (lf 810733705035399300) (lf 954870336271843392) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11216124835161333678124) (lf 9150620974244193681436) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 139103053766813) (lf 1112496869630050318) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 7231970431693979353102) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361549) (lf 136349911810076) (lf 10537361549) (lf 10537361549)) (node (lf 9224227824150620029082) (lf 9150666016837537234984) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 135804450734128) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8117414157129253093408) (lf 3227907) (lf 3227907))) (node (node (lf 1008911880453079192) (lf 131953878499386) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325167) (lf 9298276011418640646208) (lf 17114325167) (lf 17114325167)) (node (lf 62129856897071) (lf 693629112627183624) (lf 62129856897071) (lf 62129856897071)) (node (lf 3309885) (lf 9445795923012080205892) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3293515) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 16644636792) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231151800) (lf 8486511196778003169364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1974385) (lf 8781388844198808289288) (lf 1974385) (lf 1974385))) (node (node (lf 122891) (lf 16644595832) (lf 122891) (lf 122891)) (node (lf 59926672416781) (lf 8412471988117571960860) (lf 59926672416781) (lf 59926672416781)) (node (lf 712787) (lf 1071931485487259656) (lf 712787) (lf 712787)) (node (lf 140754200477940) (lf 8117414146134136815628) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1253401) (lf 1008923977362178134) (lf 1253401) (lf 1253401)) (node (lf 16443220149) (lf 8264925063722461151272) (lf 16443220149) (lf 16443220149)) (node (lf 139653010866334) (lf 1112510064575086618) (lf 139653010866334) (lf 139653010866334)) (node (lf 70927023841345) (lf 8707583863400931000346) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 34636831121423) (lf 105564391079976) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 8855446056262632734764) (lf 106115557187765) (lf 106115557187765)) (node (lf 1621357445350457384) (lf 1062957271447273523) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3293455) (lf 7231970443788607258660) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 3154452519) (lf 126458870415456) (lf 3154452519) (lf 3154452519)) (node (lf 1026930679425286276) (lf 9372081014206750490710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140753663541484) (lf 9445615746041636225032) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9961593105863866925062) (lf 1116999920441557020) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 900822190524940316) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 1112479277309526028) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 693632411162066958) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957989897477251082) (lf 1135039060579942512) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023591) (lf 1008916278968844328) (lf 2023591) (lf 2023591)) (node (lf 17248821409) (lf 1112510064977739808) (lf 17248821409) (lf 17248821409)) (node (lf 70926084087873) (lf 8117414153830718210074) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 12819095707) (lf 117659287601196) (lf 12819095707) (lf 12819095707)) (node (lf 103915996946589) (lf 8264979113515059462196) (lf 103915996946589) (lf 103915996946589)) (node (lf 2056427) (lf 1071986465699643500) (lf 2056427) (lf 2056427)) (node (lf 3293473) (lf 990895278289027120) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1543577607) (lf 3391859) (lf 1543577607) (lf 1543577607)) (node (lf 3288670245) (lf 139654889193596) (lf 3288670245) (lf 3288670245)) (node (lf 1925315) (lf 9372063007504822370404) (lf 1925315) (lf 1925315)) (node (lf 1728691) (lf 9445372553860781031436) (lf 1728691) (lf 1728691))) (node (node (lf 10537345171) (lf 1135014320159031342) (lf 10537345171) (lf 10537345171)) (node (lf 26941189365801) (lf 1135017067730141212) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057749) (lf 1153019920293822476) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 6936714440123032567822) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537051025421) (lf 92369446043676) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 8412724196293774934056) (lf 16711622809) (lf 16711622809)) (node (lf 130307497681061) (lf 1062947929356861476) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224555201) (lf 7231862355198526914592) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10625756967207516209176) (lf 102266661453876) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 963880284305670208) (lf 4228341791) (lf 4228341791)) (node (lf 130307900350637) (lf 5682236760618164142088) (lf 130307900350637) (lf 130307900350637)) (node (lf 3391797) (lf 8781532987974186729532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188972292462395396) (lf 3539327) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12550774947) (lf 8265096191712208519192) (lf 12550774947) (lf 12550774947)) (node (lf 14698602707) (lf 693629117391912968) (lf 14698602707) (lf 14698602707)) (node (lf 16443547861) (lf 8781370831999322030092) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087519223940) (lf 1135014321366990912) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 434227) (lf 9298275991627431346204) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 1112510063769780238) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 9445579720543152078862) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730843) (lf 94568603549726) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 9372080988917983051816) (lf 68723839311931) (lf 68723839311931)) (node (lf 135255904018658) (lf 130853897093168) (lf 135255904018658) (lf 135255904018658)) (node (lf 3178761) (lf 8117450185926272122912) (lf 3178761) (lf 3178761))) (node (node (lf 6644080675) (lf 13423345728) (lf 6644080675) (lf 6644080675)) (node (lf 35738221944865) (lf 1035945575461994582) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826438291503) (lf 8707556831907562078216) (lf 69826438291503) (lf 69826438291503)) (node (lf 3547567) (lf 9445804943405474496604) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 123159530176596) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 9298185950421209350228) (lf 1614019) (lf 1614019)) (node (lf 8657969263) (lf 990866690986606600) (lf 8657969263) (lf 8657969263))) (node (node (lf 1206988890263601156) (lf 954870333587488792) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477723149) (lf 9297915703657241051164) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885333) (lf 1152996279987888136) (lf 8120885333) (lf 8120885333)) (node (lf 140754200477880) (lf 8117450174931155845132) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3825410057) (lf 1026943873429831776) (lf 3825410057) (lf 3825410057)) (node (lf 1515699) (lf 900818892795314216) (lf 1515699) (lf 1515699)) (node (lf 6510321697) (lf 1071955127940530202) (lf 6510321697) (lf 6510321697)) (node (lf 70927023743073) (lf 7231862351899992031258) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10551816850382935736334) (lf 123156577386536) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916399665325) (lf 9150611975841031946284) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925227) (lf 1071964470836232243) (lf 1925227) (lf 1925227)) (node (lf 3195163) (lf 9445579732637779984420) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 139653010145376) (lf 11342766215) (lf 11342766215)) (node (lf 179226167328774) (lf 9150621011627589025888) (lf 179226167328774) (lf 179226167328774)) (node (lf 2007267) (lf 8781713103371979554824) (lf 2007267) (lf 2007267))) (node (node (lf 10604372102) (lf 1116999920575774750) (lf 10604372102) (lf 10604372102)) (node (lf 61026184060943) (lf 8486340029205837201436) (lf 61026184060943) (lf 61026184060943)) (node (lf 1810651) (lf 135799081664524) (lf 1810651) (lf 1810651)) (node (lf 68727732019293) (lf 8707556835206096961550) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 102814874558611) (lf 1144052856904466556) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639449) (lf 1117002670025932840) (lf 3825639449) (lf 3825639449)) (node (lf 15369789603) (lf 1071955128343183392) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002353) (lf 8117450182627737239578) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 1135017069340753972) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68727060930661) (lf 1153057310265835630) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227941) (lf 990899676335603760) (lf 3227941) (lf 3227941)))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 3288670217) (lf 7822176175558769311768) (lf 3288670217) (lf 3288670217)) (node (lf 647183) (lf 9298276032309361573990) (lf 647183) (lf 647183)) (node (lf 8389566565) (lf 6936669403027247153164) (lf 8389566565) (lf 8389566565))) (node (node (lf 14295474323) (lf 1116999922052169780) (lf 14295474323) (lf 14295474323)) (node (lf 62125695688745) (lf 8855446047466539712540) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839492374438441861204) (lf 806232303759261710) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 8781388847497343172622) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129505521677) (lf 105563585773596) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 9298167911833444024360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307497435301) (lf 1153019921904435236) (lf 130307497435301) (lf 130307497435301)) (node (lf 141303419248833) (lf 9445471644047699640352) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 123705863954585) (lf 125356405981236) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 8855446067257749012544) (lf 12953575611) (lf 12953575611)) (node (lf 139104127590573) (lf 6936615357632695353352) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424567) (lf 9445723861019995635772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92919001325703) (lf 13087506460) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772115119) (lf 8412724187497681911832) (lf 15772115119) (lf 15772115119)) (node (lf 1744981) (lf 806234502379896840) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 7231862344203410636812) (lf 991351) (lf 991351))) (node (node (lf 5838725143) (lf 125357748936804) (lf 5838725143) (lf 5838725143)) (node (lf 1482931) (lf 8412670147600688250910) (lf 1482931) (lf 1482931)) (node (lf 1135028616763703452) (lf 1112519959374577678) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634747966) (lf 9445615749340171108366) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103914654638221) (lf 13423067166) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860077) (lf 8264952087519248678956) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108016365720846502) (lf 140749501890608) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293449) (lf 8707854082677108604960) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 125357211287616) (lf 1368227) (lf 1368227)) (node (lf 70922862469153) (lf 1135030264822464608) (lf 70922862469153) (lf 70922862469153)) (node (lf 110621361578709332567638062) (lf 720650710391455752) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 136353669906516) (lf 125906229502117) (lf 125906229502117)) (node (lf 178127595274309) (lf 9150666041026793046100) (lf 178127595274309) (lf 178127595274309)) (node (lf 7584194609) (lf 7231970428395444469768) (lf 7584194609) (lf 7584194609))) (node (node (lf 94568470126724) (lf 1035935126880305176) (lf 94568470126724) (lf 94568470126724)) (node (lf 12684992653) (lf 9150359765465805717532) (lf 12684992653) (lf 12684992653)) (node (lf 8120885273) (lf 806222408020246540) (lf 8120885273) (lf 8120885273)) (node (lf 8523833403) (lf 8707854071681992327180) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805780617) (lf 1135030264486920288) (lf 10805780617) (lf 10805780617)) (node (lf 2023609) (lf 9297996775047603634216) (lf 2023609) (lf 2023609)) (node (lf 17248821469) (lf 1112479278651703328) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590881) (lf 9445471640749164757018) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021037) (lf 8265006131814288850990) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040960235) (lf 1153057307447263300) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 9445615761434799013924) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155205) (lf 3162479) (lf 1155205) (lf 1155205)) (node (lf 11745419399) (lf 131956831289446) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 9372026976508780085344) (lf 13490495625) (lf 13490495625)) (node (lf 2023651) (lf 5903597691702104670220) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1080971124227833896) (lf 1204243) (lf 1204243)) (node (lf 11745419407) (lf 7822284264148849655836) (lf 11745419407) (lf 11745419407)) (node (lf 1794259) (lf 1112496869495832588) (lf 1794259) (lf 1794259)) (node (lf 70926889361469) (lf 720654008926339086) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 981871590655615122) (lf 13423018008) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622761) (lf 8486457129393218813992) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 90163376422948) (lf 1876069) (lf 1876069)) (node (lf 141304358969537) (lf 8707854079378573721626) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 53330676293663) (lf 102266258800686) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298010295745849426076) (lf 954873084648259642) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429734148749317144620) (lf 6051162634893771505672) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440943) (lf 1062970465587003440) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 8264916047727113371672) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1835208) (lf 9372081032898448162936) (lf 1835208) (lf 1835208)) (node (lf 7852433461) (lf 8781343810401557757964) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147957893) (lf 1026927929907249210) (lf 12147957893) (lf 12147957893)) (node (lf 62126769446957) (lf 8855464061865049227292) (lf 62126769446957) (lf 62126769446957)) (node (lf 12839492374438441811996) (lf 135799215882254) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527069) (lf 990869989521489934) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805813403) (lf 123155772080156) (lf 10805813403) (lf 10805813403)) (node (lf 16845873339) (lf 9150611973642008690728) (lf 16845873339) (lf 16845873339)) (node (lf 1062975421309026468) (lf 135802839924784) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 9482770506746634698944) (lf 1062937480237809696) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 123708011454617) (lf 116560715481146) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325103) (lf 9298185939426093072448) (lf 12819325103) (lf 12819325103)) (node (lf 1135037413930598572) (lf 8781289765007005958152) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391803) (lf 8707854102468317904964) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110512261243017) (lf 13087801408) (lf 110512261243017) (lf 110512261243017)) (node (lf 128655344107682) (lf 9298239960631389061144) (lf 128655344107682) (lf 128655344107682)) (node (lf 14832804051) (lf 74774777036808) (lf 14832804051) (lf 14832804051)) (node (lf 2089207) (lf 9445471633052583362572) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 139651400097918) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 7822194198753371848744) (lf 1482805) (lf 1482805)) (node (lf 17114603735) (lf 1112477079225761818) (lf 17114603735) (lf 17114603735)) (node (lf 17249067247) (lf 8781713106670514438158) (lf 17249067247) (lf 17249067247))) (node (node (lf 14832345229) (lf 131951999451166) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311917) (lf 8265006130714777223212) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121098343) (lf 1112510066856788028) (lf 8121098343) (lf 8121098343)) (node (lf 3244301) (lf 9445795903220870905888) (lf 3244301) (lf 3244301))) (node (node (lf 55528894308389) (lf 138551351017536) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421857) (lf 1080990367828803686) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507192058031) (lf 8707583853505326350344) (lf 132507192058031) (lf 132507192058031)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 15302459492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728417) (lf 8265105231896812109908) (lf 141300197728417) (lf 141300197728417)) (node (lf 1144046262788374702) (lf 7231862342004387381256) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 900812294652502150) (lf 15302418532) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416805) (lf 6862945485923151052828) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416773) (lf 1112510063367127048) (lf 16443416773) (lf 16443416773)) (node (lf 1056889) (lf 1071933684510490636) (lf 1056889) (lf 1056889))) (node (node (lf 14429708439) (lf 1080980471888609364) (lf 14429708439) (lf 14429708439)) (node (lf 12416622757) (lf 9297933724652820332584) (lf 12416622757) (lf 12416622757)) (node (lf 139653010899158) (lf 846775146571595802) (lf 139653010899158) (lf 139653010899158)) (node (lf 70927023841401) (lf 6936696432321592819738) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18144022454287) (lf 95668786282536) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919622172) (lf 8265096202707324796972) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8120999977) (lf 1153024870713393212) (lf 8120999977) (lf 8120999977)) (node (lf 3211535) (lf 1062939679261065252) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 131955757547606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111478853765) (lf 9150593984532266614870) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175194349) (lf 8117450172732132589576) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 954870333855924252) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 7084360458003596869660) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549291054145634328) (lf 806232303625043980) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17114816747) (lf 9445804899425009385484) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269787) (lf 1080990367493259366) (lf 1269787) (lf 1269787)) (node (lf 1564823) (lf 8855301938875533361192) (lf 1564823) (lf 1564823)) (node (lf 17248821469) (lf 882803943993278496) (lf 17248821469) (lf 17248821469)) (node (lf 70926621089889) (lf 1071941381091885082) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 87421577519247) (lf 105564659515436) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557073053) (lf 9298276001523035996206) (lf 106115557073053) (lf 106115557073053)) (node (lf 16846282987) (lf 1112519964609069148) (lf 16846282987) (lf 16846282987)) (node (lf 3211553) (lf 9445795905419894161444) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 2751782949) (lf 139654083887216) (lf 2751782949) (lf 2751782949)) (node (lf 876635) (lf 9150621013826612281444) (lf 876635) (lf 876635)) (node (lf 2056371) (lf 8117206980551277395980) (lf 2056371) (lf 2056371))) (node (node (lf 1728659) (lf 878307492130979886) (lf 1728659) (lf 1728659)) (node (lf 131403384938639) (lf 1035937875927810076) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 1071933684510515212) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8781370833098833657870) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143888236557) (lf 131951596797976) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 8265105207707556298792) (lf 16711688377) (lf 16711688377)) (node (lf 6778560549) (lf 882803944261713956) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751809) (lf 9445804907121590779930) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10625756950164884652056) (lf 136351119769646) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 9298113878533520130106) (lf 4362592287) (lf 4362592287)) (node (lf 139104396091627) (lf 8707493781512778776584) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309873) (lf 1153052355081388080) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 11745468579) (lf 1035937875659374616) (lf 11745468579) (lf 11745468579)) (node (lf 14430150867) (lf 1112467182413004808) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 7231844329804901122060) (lf 16980549861) (lf 16980549861))) (node (node (lf 954848893111255172) (lf 1008913531800387648) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11216124835161333678120) (lf 9150666010240467468316) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 139103322218709) (lf 990869989521514510) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131196) (lf 8117414147233648443406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684861595) (lf 138548935098396) (lf 12684861595) (lf 12684861595)) (node (lf 1548349) (lf 9298239969427482083368) (lf 1548349) (lf 1548349)) (node (lf 909415) (lf 129754385449008) (lf 909415) (lf 909415)) (node (lf 3252619) (lf 8707709967489032486944) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453062808) (lf 136351925076026) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325151) (lf 9372062987713613070400) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574767) (lf 6936669400828223897608) (lf 69826572574767) (lf 69826572574767)) (node (lf 3350935) (lf 9445804930211334963268) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518673074317735018500) (lf 3342667) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 125905424130211) (lf 16913072252) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231151776) (lf 9150593983432754987092) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211053) (lf 9445471630853560107016) (lf 7584211053) (lf 7584211053))) (node (node (lf 221195) (lf 16913031292) (lf 221195) (lf 221195)) (node (lf 33538124849165) (lf 8486258964412544385052) (lf 33538124849165) (lf 33538124849165)) (node (lf 712727) (lf 1071955126732570632) (lf 712727) (lf 712727)) (node (lf 1153058410315284664) (lf 8707709956493916209164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910025) (lf 1026938375871692886) (lf 1677910025) (lf 1677910025)) (node (lf 16443154597) (lf 8412499016312405999656) (lf 16443154597) (lf 16443154597)) (node (lf 139652608213150) (lf 1062947928685772826) (lf 139652608213150) (lf 139652608213150)) (node (lf 70927023808625) (lf 8781370839695903424538) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 17044242358287) (lf 13423149096) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187757) (lf 9150593961442522431532) (lf 106115557187757) (lf 106115557187757)) (node (lf 1621361843396968488) (lf 1062957276212330564) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3326223) (lf 8117414159328276348964) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 6912548903) (lf 131956428636256) (lf 6912548903) (lf 6912548903)) (node (lf 8412670170696942895236) (lf 9150612004428334268512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 111830139851395718072385586) (lf 8707854069482969071624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593105864873598986) (lf 1135014318951071772) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189316623) (lf 7822257242551085383708) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241869907) (lf 76969236889612) (lf 6241869907) (lf 6241869907)) (node (lf 16846119099) (lf 6936669404126758780942) (lf 16846119099) (lf 16846119099))) (node (node (lf 85232590957988797898440714) (lf 1144046259834699888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023575) (lf 1026930677478359080) (lf 2023575) (lf 2023575)) (node (lf 6913040483) (lf 1062947929088426016) (lf 6913040483) (lf 6913040483)) (node (lf 116061638510497148659695712) (lf 8707709964190497603610) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 10671546511) (lf 123156845821996) (lf 10671546511) (lf 10671546511)) (node (lf 139100905971885) (lf 9297996781644673400884) (lf 139100905971885) (lf 139100905971885)) (node (lf 1941613) (lf 1112519965682810988) (lf 1941613) (lf 1941613)) (node (lf 3326241) (lf 1062952873400696880) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2617319431) (lf 3506547) (lf 2617319431) (lf 2617319431)) (node (lf 3825541157) (lf 6862891440528599253016) (lf 3825541157) (lf 3825541157)) (node (lf 1925339) (lf 9372081021903331885156) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 5903651734897633214476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957907) (lf 878307492533633076) (lf 12147957907) (lf 12147957907)) (node (lf 35737416622125) (lf 8412670146501176623132) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332555767837) (lf 1153057303689166860) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067049149) (lf 7231862345302922264590) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237069837) (lf 94568469331996) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 8486511172588747358248) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 125909316706469) (lf 1112518861339328548) (lf 125909316706469) (lf 125909316706469)) (node (lf 141303956250849) (lf 8117306070738196004896) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 106113677910173) (lf 105565196386356) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 1008916280579457088) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091621) (lf 5903597689503081414664) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 9445615774628938547260) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061028098481635332) (lf 3277185) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772115117) (lf 9150539907251877609496) (lf 15772115117) (lf 15772115117)) (node (lf 14430134419) (lf 1112473779482869768) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 9445453618654073847820) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087519273092) (lf 1144021520621748288) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 483379) (lf 9372062967922403770396) (lf 483379) (lf 483379)) (node (lf 1135030266232520916) (lf 1062947927880466446) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872510601273245884) (lf 8117450176030667472910) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10805813389) (lf 95668115193886) (lf 10805813389) (lf 10805813389)) (node (lf 33539064504365) (lf 900815594528817196) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108016365720846502) (lf 130849870561328) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211529) (lf 8707745996286051516448) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567473) (lf 1117010368754810966) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826438094895) (lf 8781343808202534502408) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178821) (lf 9445804952201567518828) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 125358553464916) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 8855473099850629562452) (lf 1728707) (lf 1728707)) (node (lf 7584210993) (lf 1062924286098276360) (lf 7584210993) (lf 7584210993))) (node (node (lf 1206988891270258698) (lf 963877532842246168) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12684992677) (lf 9371702679952213475356) (lf 12684992677) (lf 12684992677)) (node (lf 5839167513) (lf 1153019920025387016) (lf 5839167513) (lf 5839167513)) (node (lf 2056315) (lf 8707745985290935238668) (lf 2056315) (lf 2056315))) (node (node (lf 10805780631) (lf 1035951072684589152) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 9297969753449839362088) (lf 1564857) (lf 1564857)) (node (lf 70925010313249) (lf 1112519960179884058) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023743041) (lf 8117306067439661121562) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88521357615255) (lf 125355600674856) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665309) (lf 9150666019036560490540) (lf 103916399665309) (lf 103916399665309)) (node (lf 7449976939) (lf 1071964475467087940) (lf 7449976939) (lf 7449976939)) (node (lf 3277083) (lf 8117450188125295378468) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122437) (lf 3260781) (lf 1122437) (lf 1122437)) (node (lf 15503532199) (lf 126459138850916) (lf 15503532199) (lf 15503532199)) (node (lf 179227241070598) (lf 9298194964217533874272) (lf 179227241070598) (lf 179227241070598)) (node (lf 2007251) (lf 9445795890026731372552) (lf 2007251) (lf 2007251))) (node (node (lf 11678113926) (lf 109964250382376) (lf 11678113926) (lf 11678113926)) (node (lf 11142112670088899641358) (lf 8855274910680699322396) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832853203) (lf 846775145632071692) (lf 14832853203) (lf 14832853203)) (node (lf 68727732019261) (lf 8781343811501069385742) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120409073885339) (lf 85772107743256) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543145) (lf 1135017068535447592) (lf 4362543145) (lf 4362543145)) (node (lf 15772475619) (lf 1112519960582537248) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002337) (lf 8707745992987516633114) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 35736342749213) (lf 136350985551916) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697964) (lf 9298167918430513791028) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68727060930605) (lf 5239505895649074839560) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260709) (lf 1062957271447273520) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 3825541129) (lf 7895963151853741735960) (lf 3825541129) (lf 3825541129)) (node (lf 7449731087) (lf 9298276037806919712880) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 7231817308207136849932) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537345157) (lf 878307492936286266) (lf 10537345157) (lf 10537345157)) (node (lf 62126769446959) (lf 9150593952646429409308) (lf 62126769446959) (lf 62126769446959)) (node (lf 12839366271999406669852) (lf 1112477078420455438) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 9445471634152094990350) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384602653) (lf 13423050780) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819341499) (lf 9371954888128416448552) (lf 12819341499) (lf 12819341499)) (node (lf 134705543946405) (lf 103366105989168) (lf 134705543946405) (lf 134705543946405)) (node (lf 9482770506747171700960) (lf 846764694902800416) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 106113677893785) (lf 131953475846196) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (node (lf 1135039063399416036) (lf 7231763262812585050120) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506487) (lf 8781713131959281877052) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110511187370119) (lf 13087604776) (lf 110511187370119) (lf 110511187370119)) (node (lf 102266259734690) (lf 8486511163792654336024) (lf 102266259734690) (lf 102266259734690)) (node (lf 6241820755) (lf 1112479277041090568) (lf 6241820755) (lf 6241820755)) (node (lf 1040503) (lf 8117306059743079727116) (lf 1040503) (lf 1040503))) (node (node (lf 84023517438318590189256710) (lf 126457260564582) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532083) (lf 9150539910550412492830) (lf 1532083) (lf 1532083)) (node (lf 1135030266232471708) (lf 1153019920428040206) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 14093889002893577470014) (lf 8707854072781503954958) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 121506840682637) (lf 116558836432926) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 9297969755648862617644) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584145509) (lf 140746079264816) (lf 7584145509) (lf 7584145509)) (node (lf 3326217) (lf 8781641058972081029152) (lf 3326217) (lf 3326217))) (node (node (lf 1859747) (lf 126456722931776) (lf 1859747) (lf 1859747)) (node (lf 96716463925156082222497824) (lf 1035953272043389028) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140203907735787) (lf 6936696422425988169736) (lf 140203907735787) (lf 140203907735787)) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 138552693194836) (lf 125906229436549) (lf 125906229436549)) (node (lf 178126521409540) (lf 9298239993616737894484) (lf 178126521409540) (lf 178126521409540)) (node (lf 70926084186161) (lf 8117414143935113560072) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10470137988) (lf 1080971123154092056) (lf 10470137988) (lf 10470137988)) (node (lf 15906349229) (lf 9297933718055750565916) (lf 15906349229) (lf 15906349229)) (node (lf 8120967253) (lf 1112467182681440268) (lf 8120967253) (lf 8120967253)) (node (lf 17114833147) (lf 8781641047976964751372) (lf 17114833147) (lf 17114833147))) (node (node (lf 12416458905) (lf 1144037463741677664) (lf 12416458905) (lf 12416458905)) (node (lf 1564851) (lf 900825489865179176) (lf 1564851) (lf 1564851)) (node (lf 15101304993) (lf 98417028497440) (lf 15101304993) (lf 15101304993)) (node (lf 70926889590849) (lf 846761396367917082) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357582479) (lf 138549740404776) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021021) (lf 1026930677881012270) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726115) (lf 1062970470351863900) (lf 15906726115) (lf 15906726115)) (node (lf 3359007) (lf 8707854084876131860516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 136354877866086) (lf 15503581351) (lf 15503581351)) (node (lf 13490487432) (lf 9298276029010826690656) (lf 13490487432) (lf 13490487432)) (node (lf 2023635) (lf 6051171644292049518604) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 878307491996762156) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 2056411) (lf 990890333708189708) (lf 2056411) (lf 2056411)) (node (lf 68727329366109) (lf 6936696425724523053070) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 981886983952629915) (lf 116558433779736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622745) (lf 8855392010868080934952) (lf 12416622745) (lf 12416622745)) (node (lf 7315693667) (lf 98417296932900) (lf 7315693667) (lf 7315693667)) (node (lf 141304358904001) (lf 8781641055673546145818) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 35736342732825) (lf 105564793733166) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808193998979228) (lf 1135017069743407162) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429788193594314407980) (lf 630578717843881992) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178801) (lf 1071977664975962160) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 101166412513444) (lf 9150359763266782461976) (lf 101166412513444) (lf 101166412513444)) (node (lf 1966280) (lf 135805658841139) (lf 1966280) (lf 1966280)) (node (lf 16980582645) (lf 9445426597056309575692) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295441541) (lf 1080971125435793466) (lf 14295441541) (lf 14295441541)) (node (lf 62126769446953) (lf 9150611967044938924060) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709890978005) (lf 846775145766289422) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664527037) (lf 1062927584633159694) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88521223397517) (lf 125354795368476) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 9298185926231953539112) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099004218327990436) (lf 120952453488688) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 9482770504547611443392) (lf 1071944679626768416) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 864779649745649816) (lf 123157785346106) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325087) (lf 9150666030031676768320) (lf 12819325087) (lf 12819325087)) (node (lf 1135039063399366828) (lf 9445372551661757775880) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3506491) (lf 8781641078763290329156) (lf 3506491) (lf 3506491)))) (node (node (node (lf 756688309476966532) (lf 1638595) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128655344124066) (lf 9298275989428408090648) (lf 128655344124066) (lf 128655344124066)) (node (lf 14295916741) (lf 135798813229064) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 846753699786522636) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 963886881576763476) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 8264916056523206393896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101255839) (lf 84665818284058) (lf 15101255839) (lf 15101255839)) (node (lf 17249067199) (lf 9445795893325266255886) (lf 17249067199) (lf 17249067199))) (node (node (lf 14832607389) (lf 136350046027806) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311901) (lf 9298023798844391161900) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584145449) (lf 1062952878165819452) (lf 7584145449) (lf 7584145449)) (node (lf 3260685) (lf 9445804910420125663264) (lf 3260685) (lf 3260685))) (node (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744829) (lf 1117019164847833190) (lf 141300197744829) (lf 141300197744829)) (node (lf 140203907735727) (lf 8781370829800298774536) (lf 140203907735727) (lf 140203907735727)) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608580) (lf 15436677222) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197695649) (lf 9150548947436481200212) (lf 141300197695649) (lf 141300197695649)) (node (lf 1144046262788341934) (lf 8117306057544056471560) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 900812294652502148) (lf 15436636262) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538393350157) (lf 900812294920142876) (lf 33538393350157) (lf 33538393350157)) (node (lf 1098999269653364932) (lf 1062947927477813256) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 991289) (lf 1152998479011119116) (lf 991289) (lf 991289))) (node (node (lf 14429642887) (lf 1117009268907638868) (lf 14429642887) (lf 14429642887)) (node (lf 12685058213) (lf 9371720700947792756776) (lf 12685058213) (lf 12685058213)) (node (lf 123159933796510) (lf 1112492472388780058) (lf 123159933796510) (lf 123159933796510)) (node (lf 70927023841393) (lf 7231844337501482516506) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 34636831121435) (lf 98967321215016) (lf 34636831121435) (lf 34636831121435)) (node (lf 95509714816837451367415836) (lf 9150539918246993887276) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121098281) (lf 1153057306910392380) (lf 8121098281) (lf 8121098281)) (node (lf 3244303) (lf 1071946878650023972) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 136353804124246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276696404162) (lf 9298167937122211463254) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17248952559) (lf 8707745983091911983112) (lf 17248952559) (lf 17248952559))) (node (node (lf 9961448981879698046982) (lf 1026927927893983260) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304812884109) (lf 9297969746852769595420) (lf 130304812884109) (lf 130304812884109)) (node (lf 1549304248956272664) (lf 1112477078286237708) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 17114816731) (lf 5903651735997144842254) (lf 17114816731) (lf 17114816731))) (node (node (lf 32437673631771) (lf 1117019164512288870) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023615) (lf 9150449844055423057960) (lf 2023615) (lf 2023615)) (node (lf 15101304993) (lf 1112496870838009888) (lf 15101304993) (lf 15101304993)) (node (lf 70926621089857) (lf 1153006175592513562) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 105014032031887) (lf 13423181868) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 7084387492795500675124) (lf 139101174472877) (lf 139101174472877)) (node (lf 1958123) (lf 1153057309057876060) (lf 1958123) (lf 1958123)) (node (lf 3244321) (lf 9445804912619148918820) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 138555109113976) (lf 2751782921) (lf 2751782921)) (node (lf 1486246157188972554) (lf 9150666049822886068324) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 1859795) (lf 8707502790911056789516) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1080971124630487086) (lf 10403111059) (lf 10403111059)) (node (lf 131404458745999) (lf 1080973872201596956) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332555816989) (lf 1071955127001006092) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224768237) (lf 9445453619753585475598) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 33537319477275) (lf 136349643374616) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 8486466136592473571368) (lf 12416524441) (lf 12416524441)) (node (lf 59930162274341) (lf 990890335318802468) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224686305) (lf 738678303040503840) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10625756967207516225564) (lf 138550143057966) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 9298167921729048674362) (lf 8523358271) (lf 8523358271)) (node (lf 132507057873069) (lf 8781280757807751200776) (lf 132507057873069) (lf 132507057873069)) (node (lf 3326257) (lf 8117450201319434911804) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740061028098481635332) (lf 3408255) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550791341) (lf 1117002668952191000) (lf 12550791341) (lf 12550791341)) (node (lf 14698586323) (lf 693629112828510216) (lf 14698586323) (lf 14698586323)) (node (lf 16980549845) (lf 8117288045344570212364) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087519273106) (lf 1080971125838446656) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11216124835161333661736) (lf 9298239962830412316700) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709890928797) (lf 990890333842407438) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345000124) (lf 8707709957593427836942) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345243) (lf 139648446742556) (lf 14832345243) (lf 14832345243)) (node (lf 35738222026805) (lf 9298275998224501112872) (lf 35738222026805) (lf 35738222026805)) (node (lf 843815) (lf 135805524607024) (lf 843815) (lf 843815)) (node (lf 3318163) (lf 8781496943784004911136) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1080980472224153684) (lf 1581121) (lf 1581121)) (node (lf 61030076833839) (lf 7231817306008113594376) (lf 61030076833839) (lf 61030076833839)) (node (lf 3375425) (lf 8781713149551467921500) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 17047289982) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027620231119008) (lf 9298167936022699835476) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70926084202605) (lf 846751500763267080) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 8855193845887406506012) (lf 59927477723173) (lf 59927477723173)) (node (lf 135254360342678) (lf 1071931486091722760) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153058410315284664) (lf 8781496932788888633356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214797321) (lf 1080981571400237142) (lf 2214797321) (lf 2214797321)) (node (lf 9002857885867424759972) (lf 9297942731852075089960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843297) (lf 1112518860668239898) (lf 1843297) (lf 1843297)) (node (lf 70927023808609) (lf 9445453626350655242266) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 34636696870927) (lf 116559507521576) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557187741) (lf 9298167914032467279916) (lf 106115557187741) (lf 106115557187741)) (node (lf 1621361844068073512) (lf 1062957272185798724) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3326231) (lf 8707709969688055742500) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 11342766243) (lf 136354475212896) (lf 11342766243) (lf 11342766243)) (node (lf 1026937276495052932) (lf 9298185957018279116896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023669) (lf 8781641045777941495816) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044522893318) (lf 1026927928028200990) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026184060967) (lf 7896044218846057807900) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241869851) (lf 98415686320140) (lf 6241869851) (lf 6241869851)) (node (lf 9372081034554964132026) (lf 7231817309306648477710) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 85232590957989897410068490) (lf 1135043458626453624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361316282518) (lf 1035937876733116456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 1112518861070893088) (lf 15504023779) (lf 15504023779)) (node (lf 116061638501487749844697152) (lf 8781496940485470027802) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 12819095695) (lf 125355869110316) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971869) (lf 8265006135112823734324) (lf 139100905971869) (lf 139100905971869)) (node (lf 68726792478821) (lf 1153051258992459884) (lf 68726792478821) (lf 68726792478821)) (node (lf 3178789) (lf 1071960072789655600) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 7084252369413516525592) (lf 2751766537) (lf 2751766537)) (node (lf 15705260226) (lf 9150666050922397696102) (lf 15705260226) (lf 15705260226)) (node (lf 8389599349) (lf 6051225687487578062860) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295441555) (lf 954870335466537012) (lf 14295441555) (lf 14295441555)) (node (lf 62125695688749) (lf 9150539909450900865052) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725987057693) (lf 693632411363393550) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 8117306060842591354894) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569883) (lf 95667980976156) (lf 51131384569883) (lf 51131384569883)) (node (lf 1531963) (lf 8855446054063609479208) (lf 1531963) (lf 1531963)) (node (lf 134706081079493) (lf 1071946878650048548) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303956250817) (lf 8707601881097975398432) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 123705863954589) (lf 13423247412) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228243487) (lf 1117002671636545600) (lf 4228243487) (lf 4228243487)) (node (lf 132507057823917) (lf 6051171642093026263048) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359031) (lf 8707854098070271393852) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188972293469052934) (lf 3309953) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12550791331) (lf 8265105198911463276568) (lf 12550791331) (lf 12550791331)) (node (lf 14698569875) (lf 806232303356608520) (lf 14698569875) (lf 14698569875)) (node (lf 16443416757) (lf 738667307924226060) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080579607) (lf 116561655914580) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 9372080982320913285148) (lf 417827) (lf 417827)) (node (lf 1008927827197329564) (lf 1112518859862933518) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2089087) (lf 8707745986390446866446) (lf 2089087) (lf 2089087))) (node (node (lf 12684894365) (lf 102265185058846) (lf 12684894365) (lf 12684894365)) (node (lf 33539064504349) (lf 6862999537914772619308) (lf 33539064504349) (lf 33539064504349)) (node (lf 135255434215590) (lf 135805658841136) (lf 135255434215590) (lf 135255434215590)) (node (lf 3227913) (lf 8781532972581023940640) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 117660629778496) (lf 1351843) (lf 1351843)) (node (lf 70922862567457) (lf 1035951073020133472) (lf 70922862567457) (lf 70922862567457)) (node (lf 110621361578709332567834702) (lf 9445426594857286320136) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 126458065109076) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 9150621005030519259220) (lf 1859779) (lf 1859779)) (node (lf 70926084202545) (lf 1071931485487235080) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 9887652997285959254020) (lf 1008913529116033048) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11611185293) (lf 900814493943431196) (lf 11611185293) (lf 11611185293)) (node (lf 8120967255) (lf 1152996279988445192) (lf 8120967255) (lf 8120967255)) (node (lf 8523849851) (lf 8781532961585907662860) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893321) (lf 1080987068958376032) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 900822191330246696) (lf 1515687) (lf 1515687)) (node (lf 8657838113) (lf 1153019921233346586) (lf 8657838113) (lf 8657838113)) (node (lf 70927023611969) (lf 8707601877799440515098) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88521357615247) (lf 126455112319016) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021045) (lf 9298239971626505338924) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315742819) (lf 1112519962998456388) (lf 7315742819) (lf 7315742819)) (node (lf 3293467) (lf 8707745998485074772004) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 131956697071716) (lf 11745419427) (lf 11745419427)) (node (lf 179227241136134) (lf 9150666047623862812768) (lf 179227241136134) (lf 179227241136134)) (node (lf 2007219) (lf 9445804897225986129928) (lf 2007219) (lf 2007219))) (node (node (lf 11678236815) (lf 1008913530189774888) (lf 11678236815) (lf 11678236815)) (node (lf 11142328850567662002214) (lf 9150422815860589019164) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16846135515) (lf 1112492471449255948) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 9445426598155821203470) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120409073901723) (lf 92369177608216) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543129) (lf 7896161319033439420456) (lf 4362543129) (lf 4362543129)) (node (lf 15504007331) (lf 1153019921635999776) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002305) (lf 8781532969282489057306) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 35736342749209) (lf 138550008840236) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 8265006138411358617658) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68726792429613) (lf 5682227753418909384712) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309861) (lf 1071964470836232240) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 8264898033328603856920) (lf 92919941079177) (lf 92919941079177)) (node (lf 16175079625) (lf 9372063014101892137072) (lf 16175079625) (lf 16175079625)) (node (lf 8389566517) (lf 8117261023746805940236) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147990681) (lf 109964250529850) (lf 12147990681) (lf 12147990681)) (node (lf 35737416605737) (lf 9298167905236374257692) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492374438441861148) (lf 806234502782550030) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653501) (lf 846754799298150414) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569869) (lf 116558702215196) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 8486529186987256873000) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008066820260036) (lf 135802302988336) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506747171700928) (lf 882793492458635296) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 123705863938201) (lf 138550545711156) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575583) (lf 9298167925027583557696) (lf 12953575583) (lf 12953575583)) (node (lf 1080994218402152620) (lf 8117206978352254140424) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3522871) (lf 9445795918614033694780) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261111943) (lf 13087637548) (lf 110512261111943) (lf 110512261111943)) (node (lf 128654538801314) (lf 9150593950447406153752) (lf 128654538801314) (lf 128654538801314)) (node (lf 6241820741) (lf 74770213634056) (lf 6241820741) (lf 6241820741)) (node (lf 974935) (lf 8707601870102859120652) (lf 974935) (lf 974935))) (node (node (lf 10268893331) (lf 136352865214584) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 7084324435803647606824) (lf 1466531) (lf 1466531)) (node (lf 17114603739) (lf 1153057303823384590) (lf 17114603739) (lf 17114603739)) (node (lf 14093884496544902529086) (lf 8781641049076476379150) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 121508719763613) (lf 123155906297886) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977645) (lf 7084387488397454164012) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121016421) (lf 140754065293360) (lf 8121016421) (lf 8121016421)) (node (lf 3178765) (lf 9445723845626832846880) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 131954281152576) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 1080989268317175908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507192090799) (lf 7231844327605877866504) (lf 132507192090799) (lf 132507192090799)) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3293533) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 139652204838996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 178127595151364) (lf 9298276022413756923988) (lf 178127595151364) (lf 178127595151364)) (node (lf 8657969201) (lf 8707709954294892953608) (lf 8657969201) (lf 8657969201))) (node (node (lf 11543879812) (lf 1116999920173121560) (lf 11543879812) (lf 11543879812)) (node (lf 15906218125) (lf 8855220867485170778140) (lf 15906218125) (lf 15906218125)) (node (lf 6510256153) (lf 806229005090111500) (lf 6510256153) (lf 6510256153)) (node (lf 16980599019) (lf 9445723834631716569100) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416393353) (lf 1035953271707844708) (lf 12416393353) (lf 12416393353)) (node (lf 1466535) (lf 7822284270745919422504) (lf 1466535) (lf 1466535)) (node (lf 2105569) (lf 135800423841824) (lf 2105569) (lf 2105569)) (node (lf 70926889525345) (lf 882790193923751962) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (node (lf 106115557138605) (lf 1035937877135769646) (lf 106115557138605) (lf 106115557138605)) (node (lf 16846266603) (lf 1112518865097424988) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 8781641061171104284708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 15503515783) (lf 138553901154406) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 9372063005305799114848) (lf 745551) (lf 745551)) (node (lf 2023603) (lf 639588116121894924) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 1026927928967725100) (lf 5570256915) (lf 5570256915)) (node (lf 12819226767) (lf 9150449837458353291292) (lf 12819226767) (lf 12819226767)) (node (lf 1794203) (lf 1112510063635562508) (lf 1794203) (lf 1794203)) (node (lf 68727329366077) (lf 7231844330904412749838) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 981886983818403986) (lf 123155503644696) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622837) (lf 9150539916047970631720) (lf 16711622837) (lf 16711622837)) (node (lf 7852630117) (lf 90167939825700) (lf 7852630117) (lf 7852630117)) (node (lf 141304358772929) (lf 9445723842328297963546) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 53330676293661) (lf 123156980039726) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 8412670162993851039802) (lf 1564735) (lf 1564735)) (node (lf 13429788191944845590572) (lf 6936606350433440595976) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211569) (lf 1153042459476590640) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 92919873962120) (lf 900825488791437336) (lf 92919873962120) (lf 92919873962120)) (node (lf 1966304) (lf 806221308240166920) (lf 1966304) (lf 1966304)) (node (lf 16712114405) (lf 6051252709085342334988) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295670937) (lf 1116999922454822970) (lf 14295670937) (lf 14295670937)) (node (lf 91882494649641645491191848) (lf 9298185919634883772444) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 139103053766869) (lf 882803942785318926) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 1071934784022118414) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638235) (lf 126454307012636) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325083) (lf 8855473075661373751336) (lf 12819325083) (lf 12819325083)) (node (lf 9003074083391570215076) (lf 120958292295728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162371) (lf 1153009474127396896) (lf 3162371) (lf 3162371))) (node (node (lf 1008894837821505688) (lf 125356808634426) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325179) (lf 9298239982621621616704) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 5903651732698609958920) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 9445723865418042146884) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900803497552822404) (lf 14228676692) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 6862900449926877265948) (lf 1417261) (lf 1417261)) (node (lf 134705007206597) (lf 846775145363636232) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023639) (lf 882782497342357516) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 1008922877850550356) (lf 10671546515) (lf 10671546515)) (node (lf 11363716799950966136882) (lf 8412490009113151242280) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 17114603679) (lf 98416625844250) (lf 17114603679) (lf 17114603679)) (node (lf 17114718399) (lf 9445804900524521013262) (lf 17114718399) (lf 17114718399))) (node (node (lf 8117414157133615939724) (lf 138549069316126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810925) (lf 1035937877001551916) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121016361) (lf 1112518862949941308) (lf 8121016361) (lf 8121016361)) (node (lf 3293453) (lf 846766893926055972) (lf 3293453) (lf 3293453))) (node (node (lf 88253503491431971867082756) (lf 14228717652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 1117024662405972080) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203773452463) (lf 9445453616455050592264) (lf 140203773452463) (lf 140203773452463)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p39994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104c8d851b38efa45540e551b1808610ba8d7c47f08f2467a8d6c045235146ae282867f020a123a8a5d12b0a0e02cc232914aa35307bc11251a78fde1e928d2c4170b52113a8d1c5ab0b5219323c8c79110aa1e8a8a6c2c32299468625990ee8f5b1f943d6519fa33a113a86ac67f21a946762d285a30c99466e1f581c6a33309f400c80b8a32f05ec8ab5195885210ac23e84850a9a19348c9c4bd0b4a113a8c8c51109a540468088830a31f094c035518d803e113a8c5c4bf027946260fa827ca30f189c8c2c6fb0c09460e32e86ea8a3b14748495157807a455a8c0c4170c9945fe2d39178a2fb12cc8a2517b8216019a8bcc29714b945de0f78274a2eb07bc10f4b1596360d9c58a5173868610228b8c52b21e945be08d807ea2db0064899516b802204fa8b4c413087644028b3c29720f5459623984d8a28700f40f79142a2c712fc0a0516188e603a28afc51f08bd457602c80b48fc321043f047818fca1e028adc2fb0216038a8acc0190169455e14b80a2a2ab21043d451538f7e0b8a8a8c5a7223b09f488e8278a29f215c40c514d8b4e18128a5c05f091d452641a9147a08a135a8a2c5a7089d450e14b821ea28312cc37d851b0a1144fe161913d8b4e297289dc6670dc944e60aa84d6a26f030c376513580b202ca899c5a704f944c6061912f897e04ea896c027012544ae33f867b0a1944a633f867b0a09449e0f78022a24b0c7c324856ca24720ac20f512181221ddc3bc885510ae1e443b68129000e01aa88fc02700d51e564208794a23b07bc154511b83de09f288cc1a30a11445e01c8082a22b092c82b5113808a0a54888c1ef0445443e8838092a21b1b0414981570b7a3ff404a510b906e207a203c3ff080e0cba884c2f905ee008a883cffd0b79441612481fea0ab009c1299054a2070b0c05a47c590461f12880c043090210a287fc19d03420cba41bc823106d43f61a38122a1f7113428345f58bea113a87cc34904c143de34b86750e0e179437950f58c4e117a879c0690f071e0c42a876aa1e339840a68f58a1df1474278480d901a111a876c8510edd41ce33c90728d2719e434950eb90ae20c2347c34b0d1d43a60a98f2086a70bb40938352a1cf0bb41a950e586320c540d850e38fce218e43288628d1b19e41a4868ca1c30c9420750df83b2103286ed0d101251fbe42b87eea1b71fe441750d99ffe1dda86bc02f21a6024286ac465091d434e20e90d18f021f943fb50cf865206c2866c7fd10a21e1a3e6c8530f991f6643287d8a19705346ef50c9846a15ba863c6790d19431633c868ea18719942e686e2a1830f5c20750bf8cf20d2434750b78cca42da85ec34121770f64205506d862241b43cf42ff85d60bfa85cc5d10dd142de2e686e4a16b0714859c7792163215c3d250af8cca17342ab86410dc542b633486e6a15714bc2ab48498cf2198c19f868c8ed31da4424862ca15314bc2b747cb90ba1f2a3e7c7690f9e0c42853c23d0bf615c2852c7e707e9428e17a867b0d521932187c2f3061d42861e4909f8d320d461768350a13b1a74380509b8b4229760f7827694b3297424e8a588ddb12e409d46e98dda18c43744a6d8cf2197c53650998cca1bac82fc6410ab12c9e33c9098963f199c3754561964e2c7c24e8b208ab719e482f44118ab618cc2b0440d88220c54206509986921984348509797b230ec3938c3ea12b2f7462a870b18ad424e0b89091890213ba847c19b211b030c09d508b807e0272844c66b0aad421e1a38260a10b048c841c16d20fd420606c907f80760272415c7f50b161d9e3b3882aa0fb0a9483dc03d013d41e6824904d20ef20cc3f8c8510fe141d601d817b013941ce1a28692901f1fbc42b880ea0e300fc215506f86221eec836c8530fa541a633c9068a0d700fc04f506986921a4a833c5410c32311a832c5f50a02113a831c6310c86121a538c6fb0a3e1814226850484c708d42b8425f84be0c5c1314a6d86921a42535ca6b14da29c42488a76a0c30d2c349505f86961a425a4ca6f16922d442488b3e94df29bc5a28493167129be24b849d166d29ae5348a6f092629aa534c497093a29a282ec5210a15416e11e852f0ad9416632f868aa0af00b414190558126414e17090518ef2215c3df504f8c364122826c5410056107a825c0930ecb1dec3b287f1083d41262a085baa08f1df4822c8411039410e2a38031083d4106233864ca07f1994326503d8052093c035503b8b42113a81cc59b089d40de14f85d6a06b046c07150338062107c10290318fea1ede41187b686af12ec326419986ae066409c502f8c4a166c2eb502d80a640ae15980aaa05312fc2274ffb805a3fec049c0890125409e0188249204b013c035468f8cba1a3a811c01320430a7c04f40ab811602aa80fc03104961514101501d810201fc80dc34704b940661a1840ea02f217442547f990aa1fe280ac06b20271ec4808c8570ed9403e30885baa01b1b04582500b86221f2443287cea013014c05550078c4a11725bfc56516fd40163bb900390aa1e0a800c119065d3ffe42a87909ffb20dc411877e9ff7080c3bd87b390a21eca06ac0cb01aa008a7fcc67d046a0cba7fbc3df0d520d8a7fac20d0432008a7f9c67b0bfe15ce11e85729fe33fc4627858316c13fc62ba857916c53fbe2ba8bfe8427112c10482130045) (ReplayFast.packedGroup 6 0x400296dc7f725b31e0404852d38a8a4b4a96bc7f90fd94b562a2841ea5a7107c2b287ed0ff210d2968c77b21da4092967c2ab21354b361ed91fc8b13163c0fc8588a5971fec964d23701214b1e33386e6a58b1fe43b552c380564b063f89288a57f1bec28243638d5a0d8a95ec32f257703fc0818022a573400c05452b78f2a1e2405452b58d6e18742e052b3802e01fa958c5430b154abe8fe9188a55b10a4955c66b0ab14aa623991cca54f1adc30e85bca54b00a4124806aa547409c950d211083d4a7e072866d04360cf4187529d902e135294dd26100f94a66024902aa52f1134300529582b64232949c643091d4a4623b8420a51f0fe43ed87e8a51b18242858563091210e2945c02f251311dc20e5287895e04aa942c47d0c9921ae37b83510fbf1f7c43552838b7a4a0622284d690a7056c429527f8a9a1554326527d8df61d6a93dc8430be149e625787d0a427159421a51d5886a46fe2f890d790861ffa7f7c027012129a608d921290df00bc20e486d809202a2432c28b2259217608a811d065d216e024806890af01240554855891210ca429c0c301c9214625a84b70a9a1932427c2b32011213600380a88be7165415985f29097014c219484180921ddc80180aa90770bd48ea4825811246fa3f5c08921ad1bd62518a688ceb19d437a46f18cea1bc237bc6750ded1bce33a86f2825f0234097412d811a04b2095c08d02551f962bb8fee8253023409440ad811602b217ec2eb05f9029e04580a6815f022c05740a9811602a2048c089012102560448094812f022404b47df8fd61f7a3cdc7eb0f351e3e429878e81eb1f9407a47b98fca1ee23c6c7e50f191f5642b87d4801b215c00647b190ae1ec2258c82509611e66412879890472174425481590ba216a3edc85d0fb51e76432879c9027208c43747e390461f8a408c84110d9202e42088128ec721443b1480990a220423fec8510ff91f4642a87d08ebf21543af480790aa20ea316c84f0c592016426862c8963205425844479012111a401c807088d1f5640284468fa7202c22347d19006111a188c7d506211e3e3e983108ec31f4418840f58f1e03d2006c76100191d8e3b1800c8ebf1d7c006500988a6022c8045277807210aa347c6790d1d49d63a79072a1ef0f4487b50c98cfa432284ec67b2139429e33e90a6a15319f485450bd8e7a42f2830c67920c1416633c9058a0b719f482d42638cfa098a380c67b0e0111c620a84708d2319e4348468b8cf21a2a2b7c67d0add15ce33e85728ad719f42b5456d8cfa15b22b8c67d0ae114e620b8538884f104c213442d882610b2215c413085510be209842ea24b18fc89252738e8242fa84dc299213541c62099070a4e311cc277526f8d0a1642908c7ef0ed91de6049877910ae4842217c04508fe15542175249896e4922936c037224d49ae29980229087208c421526982e2046c0f2525982364962933c02f0522151c82552658d4609ea931c08b0eda1e1403480a9021606040ef526180b601741975259a4b2039292fc53b0b8149762b28588a4b70c443e98853056f1eec15b5259802e01f292bc41f20ee16ea92ac0330139440624a80688eeb104c88040878fca1dd2042c085001e021a929c6650dc94946292845ea49f1b0426b524d809e447a925c10f0a26072a80bc04f23cd08a6188862d202e1f42110c22900260882162c061058a02d20d2c1a5065d492625a864ca48f00bc82552458dd227ea921d10b0b7d49060bf894c8faf0c443f587d6a3071d6c8c1875c8f27215c3c951d180de1ea68e887a8a31316a48c450b180c20aec05c4819a1622062214c413085148fe91e8e631ca60524745523da47a05140a98f2aa47b3d8c0a68f04a477094c03752398eda48de42b8778a46b35e46bd832ea467085412f523187e61adc4fd522f882a113a916d1c713e148ae2098045085548a601391d8a44f3f1c35b8fcca44b12e42274ff785ea3fda40ec81d10821fca911c4b309dd488624f84d8a43f1b042de521d804e094c049905105cd4486013912096d72d9c5a9870f16d5486e134844ea43341441715217857e0cba90ac059242700d403e52118eda01a28eac4f109de1a8c33391d4a41f10344a9436385ea0f741b1520d84e6113a904d20902a2051c0aa8e56a4170b0c05c5209a412055c0a78e4ca413399c0a58f08a293110421f86c12291481e35d89faa40b1b044fd52038a3e43d2900c9fd13e21c3c4fc51ff8a2a135a8fec2f506c547ee16185a704ed47e635c86c11df1123e33f848ea3ef19348ce8417089d47d635c86c11eed47ce33f8415091d47c68b38f18a3df45540e151ed84a60b9a8f5c3eb05c547a63bc88570eda479e0878068a3cb0fb41c251e3852e47860f7827a8f8f1f943e351df860a087a8eec4650c99476e12c811f00f945268a485bca3b3094c81251d78b4e446a425c84b0c59466601d8163018603aa8a9c2c30b4e46623d0c8250f4120c6418885722a5110e2218094a3ab11ec8e9d1a50c9947464208770a39f00bc2a0904aa39b104c21751cb8a2613528e4c517038d471e4fb845713d5471612991c3821e01ba8e0c10f03891dbe0d4913080e321443b7806f80e2000403751bf88ee435a8dec325081146ee17391b98ede21443e0518f8092463a8d7c413235e13b28dbc47f08f246728dac4812363)) (q (ReplayFast.packedGroup 6 0x525e2c3857d17f9525601790dd0839524e22694918cfa19ec300548f889a028c009827aa91b052c04a548b851e39baa44c04101c5521e06080e2a5bf00ac96f548588920c840319108984b15042a18d44981b400c8044a6b94d63014603cc07093212546064c07980e127c6124c0589421bd424d8c04a907402467653d98082039c07282f327b15206214855e965b2cb4a408bf70b0a2ffaa40c5830b0e2fe2596cb3116661604596547f9f6a48a4713547d8eee024aa3dc62708b14ae695c8776a8f30a2c30885bca8ef060428353b9a7721df2a3ac16f080a0782a39c84d02514b06960877aa8e305342578128a8df411c26a546d80a610d2a35c2e30f7e1ef491b9003012600040535469828a0a2c04a5467889a04dc13e545182a607143d287a3246e400ca2880908207040c07c807ea8cb00bc9ff501b80fe0204118901aa8c7411426d5107a20e025aa30c4bf0336141aa2fc29f28bb168413d545b903a1362a2cc47728af107440e84d4a8ab065c0595453823e0c0c0715451800202a2a27c01d04f551362d887d0a897013c2195449829a511e0178090a88b030c1ac813ea887212410f54418046442411b832e8d3f1a7c350844ea87f0b1c0d080b6a87b29b4593842ca7cf00b42a193e6a877149c22f54398d36439aa1bc3d323f950d634b86f2a8673dac35b8f6ca8631ccc1f185fd213950be33486a323fa0c541ed909b061d0fe638583c707f150b62fa8700a85750ac5998b2f0aee2cb2a15d42b0b0a15fc5fa542b97fa15e45fc54298b361762a13c4b3089d509601694238522024aa10c5431ff5507e2b2941d8b16506e3b387fea833014c05454178d6213b2a0ac4712669504e3e8882f0b7943ee87d850507ca1c02a08c59b0ba94e969d2908ca81f11342eb540d82c212e4277540b85564022a04c44d09dd501e01d817b01454a162429284a80b12fca01c1632119500601393ff82a602429fed0ed202d4fee95c876aa7f311cc9fbc14d095e1352847c15b211d16762ee85d70d3e16723b1c7630ef54fd60d180b2a7e70aac05b53f1830a02a29f7c1a70b2a4eea9f6c6d509d94fae87585baa7d3009c9f3c5bb27cb3ff404953e3895e1f529f0d0030f794f7e2a0861b24ad4f7680193bca7b700ac944529f807e4a7a9d9c66d27654c9e2d39326a7ab093c9ea53d981820cba3e9d27b0fa5409e0159026a7af1a8c8fe53d58052150c9ae9013a026080a818d03104054f4e01180d1044d4f4601593cf88ee4f368e593cb903a10729e4c08700d54f1e0d680b2a76b005c0745027a76a409a9e2c00700cd4f0e297864ca73f12f49cf53c1897a12ec2a453bf8062151c21053bd80a6114c05453bb8ffa200a9dcd04523954ede8e5881710363ffc3f88129000610729dac76d0a8e1fbc20f529f8186466494f80a2a767086c18753b1856602b2815c45520554ebe35b851509b54eb60c08128a75713c427786670d3e19329d4c47308390f7e35483df0e014e9e0c0886ca74b0f7409f53a3835244d22a4c5490a9e19329d0d045088d4e7e2d5844ea73b17c4421878aa7371244219539988a64e5e0c2886ca72b12bc8e5c47723954e4e2a3880ea72300d424091b501ca03ac336811f061d4e3e0c0908ca71b1e0404b500f865e047c90a480f8b2a403a252c41d101e12929c5c6650ab14e26259903aa70f1d9404b538582a620929c1c47b26694c4e0f79312a42f0aec90b5381892a07129bfc1ad035e0cba236c46d091d4df615580b4a6f7059c061813ea6f33fbc80b5377896613b27f7c76d246e3fba9bac2110045484e02f8061065d069e2289212834b069c0d25373a66a113a3c8c4af030a04a43c881c4a3d301248f45371895e061495b8128a6df047c930536d803208929b5d19d20514da691c9016a6cf07148aa8788a6cb014c2298185028a4016054900501214d8e2ca85e30b754d8636d848309e54d7e2cd9028a6bb093c812535b867a048a9acc10f10b54d5e017854126ab1d9404853538b4e40a29a8c27704f608c49a7c3db05914d36152803d01454d2e14f80a2a6931e0c03553478506024a9a2c1f50a714cde99b900897d715945f55343868209729a0c0e30cde039299fc1a322694cf602c91028a5314a4278533b86760c3a218c4510aca10c299cc02f05064cca99bc785246e024a99ac59f0b3b16743265333a1ba4b52998c5d9089e1ac425584d8a65f07d42ae532d886a0aac2b18602a6571d9c2c85329864a4272993c2c304f94c96209844ea5a71144969532389860d8409f5321808610aa98fd2990f06019a98ec0c508e14c6e12f898ca633154c91552f7a5ee4932967d2cf20114c5e21a90cd20114c560138283049244b43bf877b0f6e43b43f8911f00de1074004810b08e603b60ff82fb01cf03b400880e6a6270a641115311896e12e48fe530f85064c36124912d261748e488f530984fe024a983c027049e4b54908911ea60b1724227530389821932980d23901254bfe161909aa5fb175436d922f8d924924917864ca553010c95452fba5ee48a297cc283204e4bde91c912ca5eb154c8da52f3a00a4022978c6d50ba94bbe3c2923701294bb6024806aa5d7092492652e98d621752973c0450aa64732972c52f0ad94b8e39886e6a5c302cc02f832ea533115494c52df84a601ac908841ca5bb12bc09650018242) (q (ReplayFast.packedGroup 6 0x7fc7f0865905f60bfc157953b0f9207043e7804b00cd45ee0ae8e95004e01948bd814328ff02443bd90ed28fd45ee02081ef060e087c121822702ba3a547ed8027288a3cd40a684af01221ddc3bd8fff21da56541a7812d0176001c8bd80e2ab2b0ecc1dd8749215d56060ae8e950f8255e6876806528fd55d628c8508a3db058c83f415d82ba3db4aca8f352b023bbc7da91ed1f2e00f4abc8fe125320acc3c587c52aea566e0b180a2aaf347b47cb815d1eda3ed430586271fc60fcc129957705ca560c3e05577855645fa8f6c15d1eda565479a95811dde01247da860b049200a4abb8fe10c4e3f8c1f9803b2af247b43e090ed2b33043c033557984fe0a0405181691f9155de0148fb5049205747b695811dde0124305929905661e2c3c387890f8a43b48aa82e500ce0fcc0e081b71fc655dcabc415dab2a3cd40ae809d007a4c6aacbd2990566564a98dcfb51f2e09240df806526355656ac88fb52b023bbc83a8fdb2b2a4a647f0862721063db42069206ab2b41d47ed803b2b223f24ac08eef2b2a3db40b6809cab2b1e248aa878b0f8a3ed4305818507d6552c28a8fe30c4e3f84159825305c9564e9f082e0ab1700f4ac5559182f241faabcc03b1f6a5604777862701463f841599578854300f4150809eab1f112c304558d87d6492aac5c2a10145562641d813eab0f0d042075581a2ce5602aa6c3ed2a9956161188260ab0743b48e15581a10606fc7cb845b0076143c7da8f6d013a027cac087730ee21f148aa957927e655daac0cf6d0052405aabfc52108b555f63a481e4837f55f4032825f08223e5c0df8e951f6a00a4124860b268e415c3bd82ab21da01ac0238049016a3bba0dfcfb50492420c7b689952afe01bc3b987c52b02262c1f581bf1f9205e44a555819f6a182c1f382e704fe0a040fe80a11f920e844c3557d80ca097cabe8f96aaff043c7b6557d9f6a0924abdc457132555e67da860b04fe55d417082491f2d55de0a1919b02f23f22abacfb50c1609fc15091eb1f9155ce02981a6a40f13147e48fe30dd20fbc903557183de55be225802283131594597405180a2062405453fba7f601a2ab6c11b010955ae3748a0ca52b030c94a84c10dda55a69a0848701c9559e18383bcaacb282c830893aa6bb00a49ae556388a210d28dfc451237e10d2ab0c56b0ae219048c491a5064612fc8fe555f88ae28baaaec52f0ad5556e962806caab31a142c75557a2ba3bbaaaac033013d554e01d809eaaa3013c81292c5034d553e1599053a0a60252aa6c6bb070902b60b781e4814f06140e387a50f461e4c80180ad014e10fc0cac0070251031e06381950275552e0aa919aaa930c1c10f5547aa8e09fc1418a5d1f2d551e0498095005a055c7cb8fc92a8b0a5452e554382ca1dbaaa0c16f080a0ef2a9fc25703da087aa9ec14d025154ee1da83b30d62050c26b9539a08e0252a9bc2a30b425482a9ac5510a961932a99c6c10b2a441aa98c35904f14636261835d231951de2299476aa5f1b8429381770bb613c42a8854b249154b614c91e0a65b014c80187f9265a02aaa95c2a7014154a625781490251549e01995258536027aa91c151012d4fce0c093f2a8ef1fe48018053109602a42449476a60f0124983552183de0d6413d551f889a17142794435809e10d2a8ec51908b5546e1458092aa3314c49cf864caa2f0fcca755515a3ce1db491b87ef01221074938c14324e1544e01893deaa23050c0485379804e054c9bc550f883a207426944078166078c02f8061080d54363f89290aa17054c96cc4d725b22082a84c51f0c521162a37d46f012d541e0a68824aa0b206ca81c7f10835540636b85dca7db12cc28d93eca9ff054ca7ed46f012953a634b86f0a9cf53a4a7354fb8966141aa7cc03f239953de0278068a9eb01343e754f388a210caa78c01d002603a25c2cb8d09422e12a77c1ef044d53b60159358a9d30fbca7454eb8a2e072aa74c3ed1eb5539e7b283f31f5914b62968228a9cb0514a2354e381fa123aa70c325062a048aa6fd2c500dd46368c6813e92b3258c4ab849312b14db6007936c8ef301243bc54dd92c612744ad54db808203a4a6cc01d0449535e9b6807ca76b00d49da807ca9ab00e48e654d388a6212aa68c0710ef5533e14b809ea99b0a3404b54cb8dc21b7c2ab54c982fa039aa59c4e50cce1b8aa4bd4971d9a150476854978a8a150c77740dd81ba033c0114beda4fe2df602291cc96f3525c599857b165d2dde02493fb00d52dd6a598bec96e33e3c7414b6f96de2df45ba836716f12dbe5b78b7706e22dc25b7c36b06f22dba3bcc0270ef1531e7fb8604a98b094c1278d40a9873fdc30454c181f603dc01154bf805601a2a5ec02f012543ce02490f3015552ee66b804918e552e615e82c1065d52de36c84f4a96b092c5ac54b385163e3a936c44924d952c62a0841ea95f188ca1454ad8a764d560179354a957040401154a98cfa19ec304548ba91639f2a53c29305223dfa7c7cf8f1f5a0a347c24f8f850e0a0c7c74bed9ce23a345f4c2811ced299e330869094c71a5ca1a86c5102a219a530ca6117d2298c24b8a6697d3126c24c8bf094c32fa453084a317d952961898690a947014c05354a1850e5252a4fc25304963822738c28b050a0a24738549d889a188c2ea549b8afe2b82a4cc7d910b1) (ReplayFast.packedGroup 6 0x19431595db22ce3e4aaeec27f20f5576e0fb95d984be2662aebd5c90c363f5aaeac4132289467e209847909ba467aae8d5d11d21574e2b28a06aba35724ae7cfd71f62573601392292472546a847c4bf211d5726ae48e91053e41aaae4d5c91fa6572e2099388ab93572cae48fd8ab97009c209859b20523cc40a680910ef643b49148fb0ab93009cae3d55104a63ec2ae2c14d29f9570e2d0827686c704dc1b15031a062107aae0c0c3028156fe239886ea7934f243fb55bda1063a42addc08b00a64fba0e9c059226a00e421d845b03a601faadcc5950c1a16eaadbc43b08b94b469688092ab6b0a2c1418fd726323e4aad9c283012d040e02c913502064572379c3cd0d360d443ef86f2ab6314ac22f55af8d321b1291fd209247d56b67fe8094ab571f6484f55a98cae0bfaad3c669061d43163a283452189569607c81b0ab4305dcad055a38cba1a2a34bc69921cd19d638586970ce9508e34b83c70f92218c33a50d1805e508c86893beaa7b1d8c04950d9895e54f486c8094ab431b64278559f8d3619d27f7c02700923fbc035559d8cc65672aabd5570251567619f8690ab2b0cfc331830ea65b114c99655758fc21df2aabc43f0151553e36b85d8a9eb149c27753b58dc21762903c41529c542ee44180228e771cc48624443868a1cec85d415d9b1a36447da815d1c4e4ed47b694f51fc60fcc2218eef00b244d48ae92070206115c28b86852a8f27c493a8a2e82070f8403f80810206047c118832ea40f057401a8e26a393113482b4443a9ea18acaa78f351f6a4ed47b694f51fc60fcc2d391c91d2a0514221827f05063e5c52e82ab0a2e029a8e4c5a71f6a4ed47b694f51fc60fcc0ae8e270066555404e95272692481c43d94271fb5110eaa78f352a8e4ed47b681450886014c97780a888873ed49da8f6d29ea3f8c1f984430efa45548e4554fa9ea18aca7a8fe302ba389caa79353278a1a14445554fa9ea3f8c9da8f6d08ae4d4c28b8882aa8f53d49da8f6d0302061479a84bf2a8e115c28395750c55551ea7a862b276a3db40c28f3510fa4d4aa7ac6271fc205747138fb529ea0aac1599556a9eb189c7f085650a3e53d44df90a7145553d628f86271fc205747138565276a3db430594f51dde45748538451110e144c7ed84b3089e164c2f8883f0ffa10c424484970a0a1ce451e54f58c4e53d29dad5472b2a17f415586271fc60574713933f1dde148422990090d0a1e1c3fe884b091214142598fdb2a9e1444517868b109241849da5595aa8e189c7f185211f6a56542598fdb2a9e1a1428889bf145e264c168927513e15656aa386271fc60574713933f1dde148422980530d0a55d42838505030202a43c387fd10965654830888b0be956567f1815d1c4e1a14abc95818d1641a442493b58cc24ed2abcca2f0932251aabac6271fc605747138685228a006c20a80151116538c834807caacf0b9c8288094aa9f3f8c83486850a2228baaa3c15d1c4e4cfc77794f5a9ea3f82a9dc6610ab553d622a8fb5205a014ca3fd0cd034d511650593c5a0c241a404253ada0d2418403e5349874a10329a3d3e105c54c6e0a98094a2f700dc1808259043d456e170833505c5362e7e482871d2906fe016934682bb56047da815d1d2a009c3058253037e3f2414382e707da3f8c3138d8a837f06fc98d4d8f82fa13c20dfc1bf05563ed4129815d1d2a009c0f7829504ee169c6c5d5511fc106fe0df95810c163ed40ae8e9504a60b941f382e104fe0a0c7cb8d8b1dde44fc31586d902fa559a6c5c15d1d2a3ed4ac082530c160b841418f9703de09fc17281bf1b1a36446c58fe10c4e169c7f1827b07e60d6c7b681770966509c8d091a5082a1b7e36f864c9b1701240ae8e951f6a094c013879fa6924a6232cc4b32ae90cde183822083ff0cbc90b835504e906fe7da815d1d2a06fc7e48287225a55e43bd41e19fee142a0dfcfdb1f6a06fc0f08249052a3e5a0f0cfb502ba3a54ac0827f0c160b8417383c3055644b43be90450ef643b43bb8fff0efe1edc1b280271b1e362c14a8f9722f6196482b8f35029a12bc0f091331fc2553c1578eef03fe019c0238007275a02e20ffc4af1ffe0cdc8ad878f0f9e1e7c3e4865b03fe002c09481b70321196e17f865b0cae13628adc0bd01de04a282bc165288919661b280271b1e362c00e81e700263fec0ff82fb0662196417f87c922b6019c085905701c612bc0b28f34a2f70a547cb827f06ca009c6c78d8b089a12ac0f0827d003a079c0098ffb03fe0bec198865905fe1f2482b806722b7012ca7a50578216038c074814302de11cc7b681c129f907861f3827f004e0d3c1ac839307323cd40a6812b025a06040038067021606dc0738f6d08e6078428794fc837f057474a8fdb1f6a009c032860b037e11348bd804f22b6415c7cb95211e6a0534a3f515b82ba3a548bd95811f6a009c30582ab14ba09dcaa38f97003a079c009877f0ef60a0c3db90ed05ce07fc03393c522b545ee7da824304923e5c183804122e906fe0ae8e951fb656047da860b22f63e5c0df82490506415c17393c5288a3cd40a68a96a78b009c9a3877b21da1ddc7ff8249028605940b78f351eda12bca9d834f025604b40db93c4aa770fc401393470ef643b43bf87b707ce0f0c155828304920d946c78d8b04ea09e40f385a70406)))) (q (q (ReplayFast.packedGroup 6 0xbc417780530ebe1fb43bb9449028a3684698852709663cc20ccc4b909e21b846d484ef18ba0ba41488d4f2a4216a41ac93ab08d204fa006cbb3198a0034645843b1fa61d8c21d92770072066404a8091005a35a46a7828b0aa636a20cccc5d05d2050c0a6815702a634446c08d310186066408d945324c201fa7e9c00d191600e421d842924ee104c5d98cc518ba022c17882e905de1ddc23e80530ebe00b46a78fcda73e49fa3b1c7751b4100365d98cc5001a3684013804901160bc41778fcd1a621d8ca004fcd97663314013804901160bc41778763176633140068da1004e02440a681571a2236046c2c0c31b0900365d98cc5004e012404582f105de114c3af800d0ed6479c698852702e2498a7d8c4b329e93da602095489e6321bc93894469dd718a42ec4bb3870e554a5d4c03f01451f860b39136870f0e1c6b447af887649da1c3c27f05de0bac5d4829b053e0a5c6c08da91a9e2ecc64585430f5e00c46c991691b421b041c3824b04011ebe5d4829f1b520a5c6a7827f0a86022c17882ef05d608143d787b580a61d7a1c3c7b50fc20bb41758387028649525d9c0490052092480a8bb2975309fc0458cc51752322c0248eeb0efe44b2775c02704fe1edc5d98d4f05323cc46d44bb385de0bac8824ba9998a09fc7758d4f053236a414a8d810116014c7988ba9005e364a5d4c03718ba0ba417682eb087610a493b821b0eea11f46d0927f0d822ea43518bb29e630bc417787632a353bae04582f105de00b4029953c9d23186c2dd4e23809e52fa6c3c285272505ae25c816b09e506660af81989b0b066c25f815f027525ce2d0835504f110fe153809e839f073c7118fd71f9a10ec93b8039085219ac20989731b0e3614abf845b0a323f4c8b7843f00ba42a44aa8a0702fe159423e936b1fb110fe21f89731d223f5c7e681cf1c4610ec22d85191fa6143cabf8f6908ba36146c3803902063bac93b84290cd6104c03f8081021651440c28f31097e113c2e185310ab2083406e443f9fae3f340e78e230876116c28c8fd322de25cc748850f007210a4239843f29fa56d47d8516f839e388c7eb8fcd087649dc01c84290cd625cc748814302a605347b48f310236030c04280e3042e4cea7ebd51122de111421f81cf1c46031c7b489731d2200bca0c8f31028a4d942578eeb1fa6457428c82ab08be182c04893570efe3f5c42186251fb215942f85419aa2245bc21f81cf1c46578c9d187ed1dd6400ca0c5511839e388c0638f6912e63a440178181226a3bac9b28f312bc612fc3fb908d0f0254428b7c1cf1c4645bc79895e30fda400c9d193bd1dd5578e4b98e9110de11cc23b8fd32b7b059c25c851909dd45be0638f6912e63a44017814522de107c437854108ee3f5c7e980910eee3ffc3fc8129000e069c7ec95778c4a51fe28c845ea2df25cc74880c71ed200bc0a292da818f073c71180c7267e3baa7c9c03522dd031e0638fb09097148422f40c792e63a4499c8f93109648dc3f7886f018e578a425c973205a3f6402984530f0a1fec80480a910960aac0c0848921361484283905d2aee4542816c05308a651fc81652598696431a500c5652245031e0e78e23006e25cc7488d871b0a00bca23841f2a36024c0a1853b1fae09fc84d81ef0b4209ec11182270bb650bc1ed825904ae12e4063832e93ff00d492c497392e6073c711843b1f9a41d45008fd3103611dc3f8841b0a8215144ff4a0192e6073c711843b1f9a49540a195bd1e62420c83a8f69272a3f4a4ffcfd720fa3e4a4b9d57f1ed256f479881cf1c4600cc6c38d8524aa4f140818a0b1dd606144b9845b09fa2804249849b13fe036449d55bd82c656f2ae7c29f2aa956f60e792551c4529be8808432839f29bc7b495bd14de3da429095cf039e3f34015845f0c4a3ec4acc8fd8abcf0194af2c43d08b5578e23b8fd2abc3033401155dba5861deaae3c519107529be53781cf1f9a00acae3559984a65542537d5991d22073c7e68fd914de18947eb8fb12baf0a2c8e755d1889e460620a918094df3f64ae88fd70b36073c7e695991d2200ac53787f7083e14ec2eb827f2b9129be0e78fcd005629baac1d5830ef557460e78fcd2b323a440158fb1051657269b4912cab33073c7e6802b20ea3f4ca6fd28927931fdc537c087202d10de12993c92099073e7d895d100ca575c12995db14de3bac16281cf20e253e48bc94df04c2421c18c90d5086e290451384572af110de21b959908ae251424d8a24886f10dc4a0c4a31281566649f849b1441537e4cc89951336115c21b8992a2f319843454437809e15dc24b84a329be10da0e7d5d120d6094caeb803f00ca073c2149059246626644c7899b08ae12744c941cf8a7657445378eeb20d609fc01f809d0286576c12995d72b923f5c6c38d8508e6108c335845b0a1e467c7e990250eda1efc17082ab016a02dc02381cf1ed256644c682151f2540968a790eb09aa11142dd4a6f8092576c12995d72ba200fcae48fd70826019422995e1204a1dcc3b587c50ece1fe48bc84331f26097c2448543133226344ca859108ae108c53755e1aba2422c0a180490006420c83a81631ed23f4c9b88f30ab3300a4acc55dfa65a1daaabbc4bf1fed45e68bc957705c145e613f80a30b4e45148bc91e305821ab409a91fcabb7094caeb95d12b92) (q (ReplayFast.packedGroup 6 0x43bab79c7f92ae55bc62ca860f0b715bbe2ca860d0b714fee02493faaddb0c1cb7356eb803a004c07556e9888a134ab73d67d1ed15b962599476a5834b0404b56e38a8e591c821565b8c1e596ab70c547248d5b7e896923910b55b7629d904aadb70aac99b56d98cf219ec3ae56d7a7ba1ddab6ac63b0aad412601793e520915b4e2ca860d20f15b46017847702ae434a9c9c15727255b3e0a68feead9b11dca4a56cba46e1fbc79856c982a647fe35b91fead8f00bc27684f108e6050c8695609860e5822537c04f14dd4dde28c9376ad8b0514a5654db8a76536a076c00901d9454e7fb9152a9a30924a6881bea203578c0279100a70312449c056c38516491ab60c14503895afe0a581451ec952de0be94b6ad7b16543069048a96300bca5856bb8f02546ab5cc41703e2008a62ec61d18b92b6e2c28adaad6f08f42b856b5828a4d5ab59c5ab04ed5ac619c832ead5f151481856ad8a76491ab55c2f505ee44cab54d45b20855a9e23b945b27b55a960628486ad4759ec3f656a18b2a1f4ab4fd10b0b815a76059801701c60ce40ee569b860a039ab4cc5651f79504e144808d095e504ab4bc67f0cf6142ab4ac2890d821702b49c2c328915a461448e8ea9870b0c0f794c3227d5a3e360814f09ad5a3613f85bcad173fdc8a856898e6e42721dbc3bd04ce0edaa9ec037024254f2b43c23104b95a161ea840aad07107c83b85bead031b04b09567f869e04b2b3ec01d291159ee2ca84510fa159e62ca84510fa959de25793d0aceb1d4c20656738512504e3609412ace3090cb1054c3852a530c89956698c3a1454b3452978df64a5c95f5463a8c61fcab37cd690c9959b63f793daacd705ec277566987e61adc39756678fee021c8e1566583e214e2b31c1810391129608784a4a9b711cca6d5661828e072ab2fc181025559761a78384acb716542de5111807a0a5c888528385121b040aa9282acaf595c112565982f613cab2bc01d01d55956075801d044d594e3f7841f2ca314eca42564f83de0a541808226a39347247e9564d8b2a1844b20527b88a249eab25c3eb028e585c24f81c2ac5b047cb16527b8aca15043088595083e495c89187f5059649eab24c0031ffe54a2539c07b14e54f3623b84af02924f32b23c7f5106e1702b22c3d7074a1022b21c6470aad129623b84a4ac8300c42a3828524ad58fe17982f7044958f60019528ac77164c2de5639823e485ab1bc2f305ee18dc3248557044958d601a811701820392b19c25904ae0cbab18c165027d2c2e16b82cd161558be07c832eac5b0c14a4451eb851247aab10c1ef2c4158ae1ee83b6ac530004b13c7f9034d589601180c1242d588e08b80c10211588614a8f68ac3f05f4277561d852a44fab0dc5a905d14ede23b84af02924edab0cc1432335476e01b8059035a476a8efc03704b2477aa42c2952909532618394c8a3b7476c1975617828e466ab0ac6fb2299487e144921eac1f12bcb0756138396206426d5611903e20dc95a54138b2a1844a09516ba2d61702b07c14909a958360f78359052a09d2a47c8370b7d45aeb0582e682d30a6c1ac8169291e45ac051560ba1d61efab04c0c302ca5222ae0c4bf2b81581e2a382850b7558169d5844eac070f5c204560187e60b9aaffc151038d4dee25c937aabfb14541f781c6abf7016401b9108abf3016421e5375843a4dd291ec2f305ee089a904c08f241248f2afbca35146e57d62bd8a38abe757040bf53c780be4f1aaf8c4af029a135aaf7c44d0bb1547e2ee951f0bb557b60a181510ede48f2af5cf6702ae3dd2af4c465090d434e8698096abc71144a2555bb85f20bd409f55b59e9a0534780559f8b421752abac47329f9552604b9575070554fe0f794eeaa7b096403e55338aca558aa96c17d09e5548e25c9056aa43030c0b28041060e03aaa88c4c3260553be13d92cd04ed52fe1138da90bb5529e0d487e085df1684177548d889a176aa42c041060e53baa36c041044d514e822847709b5514634284a8a893068c05b51bf8aca46faa1cc66d061d4b8631886410ab943fe87f92e0a6fb011c9be542f8cfe041419754238bae157433285d8a65f168413d8d93265d506608b9214a06300c481853e788a256ea94ac15b25294ee63849422a7270a4ca99537182924dc23c8c1490f2149e60469278a1b3053486c534585224f9a94fd29f29f14b4e01892d2a67700ac8f345f38c2217ca886c08922194b560139522a4e30a4ca4652638516529a602c10b180945be01a9452a26f0c7ca42510580624b5280ac02925a929c63138a7092e70a744b94675806e54fa1e3c3c70ce93f66229946c9faf0f34acf4fd3852a54826d4c397285d36861e694389b271684a964d81807e10a26b4c5a9268903f607e90d49a9f197c3464d318c9a0c241134d11949227f438e8a4a82c312e40b084f0998b1df4a234c5d87e60b8a5d9c339081d1ed637085da8ec718442f8475f8f02511a1c3c15305e34ee4a3242ef86b2513c09c42e98cda155a0ccc2f105da4b72006cbb3198a022c17882ef001a364c0178199288e1ed43bb4199976633140068d93005e0e1c04582f105de050c029875f0eee024c1748d110ec6066c698946502a236846c0851903311d8e1748d1101862ecc66281430dda462c6d0815706b23602174cbb3198a00346c9802f0116) (ReplayFast.packedGroup 6 0x12f422686fb0c4652bc2eb86010d9e4f0ac15d3db2e6300ac02497310fed45f6209917ca36f46dcc0756c985164c6c3bf877d106e411495384452d915d4e28f947aa3e712ccba945f78a3212cc9e3915d0bfa17dc28291f3284d363e28c84b30dc2363ac14c62508bd609e9e09324b04b0a7caa95823804e025a29bc2390a6e15bac10c1852779607e04a877f0efa20dc822981da50216faa6ac6c1052602543bf877d106e411426b9795088a11cca6a85beac4b07bcb12581b8e9e431ac0cc68b0d2618cc18b856cb02f605c14382831f15605e7d4828d1f01449e061962d2e5e6054831803724c2449c06f8117065e58cc0f68225004619ac8c0512781865cbcc0a906326824604893572f8c5e5cbac0ac64b0c6e121a683c14d1a0d2f962a987ae8e2760543898bd50e2a30fa389c7130e562f92c0ac7270e4a1c345ec40fb80820c1c11340f981f203ec05958138e0a27eac08d7071465443e35b910eb01f104ca13580d816a0f84059580b8d360d4227bc4f7089d60260a68090b00f052c1438096b00b01240c2937100064fea4c2c99913160b544c258038f2604a2c00c2f505f2065c0ad8138afff18dc32582f305f2121c0755035806a40d2bfec7f91fb15fee17b82f300820892bfcc24f049631e2bfbc1732a555fa618f831d2fd15fd62a28d3cafe70aac15997e4afe30c7c18982612fd55fbe2e7945cafdb0bd46c957eb85ee0bcc2a98224ae071684b8156ab85565aaabf4c5a105925c0abf3c2f705ea4c9abf2c2f705ea44cc6d548698f9a21a26bcc07900e6008a682c2f502a605146bc937b1a095f8e098817eafc309fca2e57c5808a0a8cbe257df853a517617b82f528b95f7617a8157029634a49bd8cf8afb70fac43d4bb786260c8417982f9176d5f661f588bcafaf0a5cbeac31f063a0bdc17a827504f6169c16457d385ea0bcc4e6c9cd13b20dc44fd57d1a7c247aaa2fc2f705ea517abe7c44509b15f36209803f22115f2e876903caf930bd417c91631a195f1e25f95baaf8b0bdc1798553044d5f0e1559132af830164bc657bf95820dc45544bc786260c840914bb78246038a5d5c2f505e62edc5d58bc706ce2ed25d5c2f505e60dac1bc8baa976f0bd41798baf176e0dc45eb57bd81ca0cf407557bb8d0a1cbab18c53b08e610b21aec0c306ba58c2bcac1552f295ee623995208a6b14d42b657b7a08e136abdad2572d7a0004bd9d627105d5ec6061817eaf5f051479954f1a9e21ffabd6c0c501d55eae1a18122af5348e4a235771aee21deabd3c4bf0352141aa0bc42f008a473429d854d0b724924a0b57a58b424c92bd1c34f02815e862a28565049e5072bcfc1a92b815e660149798af3b030cb1851ff895e05248ff579b809e4fbe22893eeaf33093caa8538da71a20e2bb1c6b92ec55e5e82692d72a655bc635b96f0aac71594306824f0a865076a0e9562aab7013c127955b034d436e0d390db0b755e5636084daa53b49e494e57938ece163abc8c4970b1d5e3e0b1908aaf1b104c01c9108af17422c01a807f01b23602416c14b29991ee62c587b91059533601694ccaf13418461957878ae228eabc2c685186d5e0e3428bfcaf03126c4a1577fa4f2205aa6ac53b29a95df601c843b02055dee00481a6aef3190c372577796e62bf40fd8b888993132420d483f907a20fc3f787fd083e00040d3463b8c761572bbacca1193e0cbaa11c4170896508abb9c5650d0a184c6274a018a8a2802bb8c7f108415dbe2b289b0ae73054cb9c576d82a656d2a0cc1451e7936b66d58dad065d403ea0c900eaed734b4697832ea9e3210c2f74ad98aba19b433594f08dbf1b3436f4ad7957a2b5c3858ad8ae8b5d1476081511dc9595623d80c501c9432e183965497ff432c0a981451bd12de65bc8bff17f615fc598565580825952bb4c66b090e191c2ae5767aece052c0ab8f3aaecf3cb40a68fcead7f5afc79681511e155d96baf9494aec70fbc1c25761883a5d7e2399746aebb12fc09f575b875603a2bacd6e50eed5d5e02992d29e635b9428c87770fda3cc2426c185109a54a2baad75502a2055c7b957559eca054c7e75655883e107429d84732ca95d4e28c96caa7bb4f743f657518d0a28e2ba7d44104760cbaa56c5dd2bde52b4278574d86b20502b9dc5a12e755bde0c096f6ae974994a775635806a58d407582f9065d5d2621e8460ae8f12cc0b894f4ae8b054c0ab8ebcae870d3cae05741889a13cab72c5192dc95cd63fc9734ae7f07cc13e573d8d76136aa56c14329595cee1ac85d90dba4cba911c51924455ce60a28f3aae6f3dcc0a68f0aae6b1254a695733897e415ab98c08723cd5cbe31e8486a197432c6fc551f8dc2547ab96d6270fd94dbe01a808126de0212b95c3d90c0942360b2908ca0cf1a14833572985e60bdc10f5727835202ca3f0c7e12e4b06049de572388e64ddab90d0090bc63f62b8fc15102a63872b8ec5a726595c6e28c84f0ae3310f422e57178d620e22b8ac0e92d630bccb585713a1da4ceab88c4b92b8d5c3e1218220ae1b578cb85c7f90eed5c268598090ae0f1bbc90087110e2e28bab82c02f24ad5c0e17a82f704f9495e2ca85410c1a495ab2dc6b92cb55a0e2a39682ae031adcb2d53e5a7ca1702b7fc4472dfb411426c56fb8c861b8ab7cc39704f5591eb23841eadef0aaca5156f58d62))) (q (ReplayFast.packedGroup 6 0x142c25e9860a88b1a6436190e7a932439aa11c5ff20b54f4e179833b065d2eb61bf8373174d0da61b4837b06ee2eb29d5c3170652048a968c5a108264e7c22784bf25a24e9614f982ca5a339f465b85a10826113c65a93c10f5e4e7c9689347258e46c29a3c62922bd4b466df85a10baa176c30586250c520a647479297039e1594a998685253f5e4c3ff529784a6092c70151218e22616286fc0452fe1301e2099422839b0734b2242ef853a0bba602cc05180d3f560b1929e8be711542f94fcf868a606a7e4c0c3274934160a88d049f5b0114bf54f65879a602a796c1512fb93b9ebe0977c9d1b016cb11446d8cc257a2080c10108d9387e25995c69afb0234890483b854654ba405c04127a51d7622693aa8ddb1a9422744a98ece1dca253cd7d315a3b9c7468fcf1f5a1bb470f883b1f92094c6be851300de1dcc3b587710ece1fe48aa880b2a663f5425384890eba12a423994f90a7616442c6860b0c3e158c0e7851f252d1d763408685039e147c31386fb0eba142c1f39662894f1bb470f8fad04a63b9c037876b0ff254cc7ea877110163a347e78513094e1a1490181ce9dcf35f43768e1f021e62b2746c83b1f92120425985192cd635f66be8e8c9aff097c4c14d7d9afa1bb470f80271f5a094c9684d7d9f1e09fc3768e1f004e3eb46be8ee7227e56647ea4d7d9f1e3eb43768e1f04a609fc01392ed0ed6400cc5a46ed90763f242098d7f1afa00e421d87af085219ac376827f2aaa3a347c7854d03de3cb47ea91450b4e119c13d86ad0c991bb63768e8d10763f2421d845d0c16620c7d68d7f1afa5df477390df1faa0accc1e851f1eca073c1f99347109d437e41d8fc924aa10ec3d7845d3106189c86f81cf20b21a145e7983d29cd1bb641d8fc9007210ec21484731afe35f420994451eca1bb47968fd5228a169cc0784ab1f9e56f628994fca88b51147968fd4a88b20ec7e4843b22e25112796cd7f10763f246be977d1dce40b47d6483baece3a34baf8f6510765afca23877d22aa1dec87687770ff23cb43f5802f26ca405c7738e1f22ba44d40c0938108620b0c7ea483baebe5d9c7468d7f2b7a050cbaa84b926f620ecbaf97671d1a56f4baa8fad0a4a073c20694e7315156f6bb38e8d0fd611cc23b95bd1f9d5d9ebaf8f6520ea3f3cbb38e1f24aa050cc5c8ee7315e62ee0c29648b17349540a18f65226a0604b2498afa3da3cb2b24c51308ee12bc8e594572c92205abb3d0751f9e5d7c7b291ed20fe3cb40a19676aebf5d9c7e798af2ece3f3cbaf97671f9e62e4773886f2dca1fb2c59c0c3274a449abb3d8b30fee1e042629766b1674a2cc595445839e1a14a225767aece62cac5cc41927ea1484c5bd5f908b562ce8418e8cac5b42cca23555b8052556aab2c10f2ac94e468f49400a6eb400cc1046ed8072050c20998b32d7e5d549c886ed236a12049bd962d01d60f749309374b16b402442782ab227a3f52c59c0c32d7d62c602986fb262f181430082ab0ac64c5ac57d0751d1962b68418f64aecf5d9ca2358ab87e662a630f91c6b14f115493c877727fe00040019370835706ac1af95c0aecf5d548479766b14b423c79458a38b361894a4881ef1b260a64a1485d70cca1a8cba5918120516286062927ea02700a480992ecb13f191c2ac589d850a080ac4dd07124662632a86c0311b0e151ca868832acdb4a64b368784b1330a5caaa589784fe5252c4ac77b21da48a2c49c3f3039d51e62ca9478b12312aca7e588f901e30361598c0cb11b18541599114a5e70acc97956018c3e5802bdbc47702a6519428997b6a21f0a443078595221d622e82c917923615cb6029972d251562261a78d928f071e0c91d5887a206169c16180190036113c05b836322654ec622a93b0b10b00bc9b254eb87e6043ca7558838876116a8f7d1ef0f1162062738d80b0ff17ec82d587d8ed661ee3fc9532b0f31ebc21d955d140d13262a0859521d61fbc3ea84c92ddd031e35b86c1018d4ace00892b2a3c30a548f0587785260a1c7e1587585ba260a2d9c9b3136e16cc4d741dd823605bc0ee5873b0e63f8c30f8fb4b0e7186c30c8fb8b0e3212407154cd82ae5332c37c02d0125435eab990d730db18342b2859508a217c2c35d0890cd6191c2435869871e09eac33c61b20a54b0601792c0b0cb125c5f75863a9c61412c30c5fd24c70f8c3804f8fa4c63e3ac2fc01900260202606cc0d105d6176141828b1f39616ec2a815ca12b0f541f081e298b33444c2e909518b2616ac2ec70d0e2a1c1c5f14c598e4e1c4462c585b8e1a1c145ef4c598e3a3162c2cc7050e1e2f5ac2bc3412d095dc60179771012d6156148828b1f014b6e01792db0841614e0ae8e7f050a39cac28d84d02ba613e2a18e72b09b15042a28e76ab27564c0555295806a4a52b89d7130f0d612e3bd87f125155a7605980b7001e08ec42e969d21fd612625c816709dd2ea614d8ba886bb130c1ae45298daa14a2c23c53b29f16116a7c8ba90ba613cac21c03924ee10a43359838b0830604a0255f3abe6462a28ec4b30a394d2e01d934a82db00ec0b6934aac3f1464b0f583f8c9a11f4238583d887655fac1dc5a1307316a42ac583783525e7c13380b6a43f1654308921eb06b18448f55833828641fac18c3b10dd160be0d48508b05b027c00994eea4fb148c93e53c38976) (q (ReplayFast.packedGroup 6 0x41d473e52bf88a6534cc588489089a4afaae3d4311f52146425995c71cfa5746240966aab8f50c47d490918a3212cc01390170eda48dc0488143212150c60278519096600ac83a9430aa2b5b943b55431aa2a39f28a5c02b009e452c7aa8519096654528a5c5190966068ca3f94490cb2452ca1893769e6312cc798552f8b420a646c981ef0bae17642a8854b2e961a8c8c0864d2a571304227551f8fda52c48218e7d31323dfa2fbcd571aaa44d49d1845f03023c74a8f96490bee3eac3f69075096639f4a58886f094e11cc2e29376aa3f050c0a292551cf917de4038fff0c164e8c78e915d055644d40c096491f5617dc7d78451034e159400385f1088a04a2a8cd0831ea91d96015876522594c5e0298453262d541634590590cba1752a6ad40102a646caa1fc22f00454e360be951ea6e711dc2889456a5c3151cbb352cb8c4a116290ac02f02ae4e1a8f3c231059141be83782b4a32b00bc9c696bc89d31bf41f08508840f13a41d486e88403168413c40678052019a002c207000a08028a3c6ad29dd425682f8f8304a6381a82fc24b049e384a7e6d0811b013efe209843c9f7318c482f4f89a29e43acc0e4f5fadfa20d2793c4772a0a136a770d0431c321fcc22291469c3300c4b414c438c8e18cc2434b5b8afa2d6a5abcb5718862d642bb8b5e988716142bf8c4296af161c2bd858116ad35de6ba8f4f0a8a3db26bac5410a863d2a40dc1792a551f9e84187e720ea3dda3f3c03b20421f9a21bc02b086d1f9e8418f7b0fce3dc440d8dff007647b404e95911e1e050c0e78d73895e1b04b53481ba106495483a91ed2b22050c7bb8f0f039e12bc23b95cf1ef61b0426c881b0fe24efc8b38f528fcf420c69b8d390b923ddc3f38dff0876555418887af310636048f6959108ba09fc7bd853b0a1e11cc78781cf0c161b04257969f09a51f9e84185c91eee104c69b8d391ae201943f382531ae653e423e8485273e19342d481f5234a12fc1fb81cf0dce53bc14b829f04be3dec360899c9ae7420c2e48f770826108c6ba8d730976113c8b3983a9aeb14ec129854f0aaa3dec7a9861b050a558c7be85a727aa4d740f38d749ae714ec12984131a6e34e457c8f7b0c3635cc22784bd17da19347a98533050a4d746bac76d0ee643ac3e285c105c21b0415581cf053609da6b9cd371a72546257cc41315f11f9e20990831a6e34e46c0907108fa12143f38af9a7824dca3f3d0830b9241c46c0847d090a104c69b8d391f9a420c7bd8d7104a601947bb8f5304be15641428af90c821b8c3f38b349ae3012c6b98d7721063d7c6b88fbf1aea3ee42898ee11c320c443d7843b2aaa3f0c29d8d8108ba564413f84730c16073cbca86c12d3d3b8602590831ebe35c47df8d751f72144c01d810f013e47b484595911e4e050c0e784af212a3e24014829f1f861b0426b881b21da216c77098872fb942568b3804a9f8b05243c88185000607143d493588b3b11f4242859c9aeb35c47df804b21063d7c6ba814302c63c9c7e28e1931765e4cb244fc59ae23efc0258d7502c63c9c257814321064f447af4d75a0fe012a6b8d07500952ea69e0940e8fcf1b04bb843f782f22ea2025c04b1f723a1c6b98d7707ee3efc25985190fce35c470c805922ba6034a3f93c70bee18ac2e2937709e25b1c23d848301b2435413f9335242a14142ed963325c261822e2c6c90b8a1b6cae84d7180963ee41fb8fbf0fce14642598e87005e5b2c3b6901710a63d7a3f3cee11d0e0fdc7df84b300963cc47dc43f79d0e012c7dc984b1d0e0fdc02594471f710fde0a98f5f029a423c793404b8b923efc743804b1ebe423c793814d0fce3f0cc1e8e1910a63b847f787a1049e15947c48fc507ee4b9a429c52103464f1c05b845f2a5e57a424747e7b07a3864c458521211e3c9c257814d011235cc6bb85ad2f363f144298f89049e3fbc77087e71ae1214ec1e8e19004e14848478f27029a35cc6bb83f71ae23b847f7845310a6090ca25966309123014b6f4d718a42068ca1f9095058a21721fbcd771ae60fdcc1e8e190a42104c211847d090a467422784bd0c9a07c429c85630f423b843f3d5c708bd1e8601392cb1fb10fde02184132329064e2cd9324809717247438d731aee012c7e181930623010c209843b0f5e10a433593c108fa4dca0c9ce870b923efc9bc8e1880973efc6ba8d7129aa3864a00877d208a45543bd90ed004e054c289810f26b2479c8e1924b038a01340258255078a1f3c18887e70f420fdc0c986c12be153562d68fbf02a6010c209843b29aa3e2414885130852610c2399891089d587e3028601047a15baa6ac43b1f7e054c02184131ae635dc28981030f5e10a4770866b0a9a11f432694d5097a073c227835d0b26169479398a71f89172625991b50902104cb0f9377264a199434f85c90dc9606e0cb9134b0171e04c0457f1808615242155715ab22621a429c801010e1fec91b8043085210ec70c804f004e01a4c04810b10a63c9a84ac1e3016602dc00b800f0476017c84a9714ae9b0604ba657eb8a321162beed55b1f895e4e0c091351dc15dc614d81ceaecf0a44bb8575f8b4254fab5fc5f90a714a7625781492539598ec3b9621039d5916976876d202b1fbc80a562382c6455aaf4c64309766184284552faa5e141aae3c1a328924f1c86a914b2a5f) (ReplayFast.packedGroup 6 0x19b4a1c821d27660c3c5fa86a101ae25d406f8429150e42ac97294af081a046c1ff430f81ae25d419e830f158650e2187c97501ae2a3419e8c13061e18cc2b74c1392ea035c5968a8d01be2df43508cb7064e547c0f080df067a304cab585370619304e3aa840d02365d22350c97501ae0cf4ad386a11586446c4b14ac3842e42a454646a19826035c0668975196e0f5c19395e901be1d242068ac3216e173435084ef0dd12b0e19e811b04c22b0c7df80db067a569c33480df05e659ac34f90ac81630164058566b89de116c924943f2d71304e0ed8ac98e9610324abcac912ad0ffe06b80df12ea32dc19e812307fe304aa6ec06502454bc64b289670e0a258a88ec2cb12951946328865515d5446e4b0858112b9304e4ab884929b92b2624e8962950f2a1c5644c0992ba258c2c2894a97eb076cb3a4ac397ea2b0a4baccb707ae07840a1918b067a037c0f095e912ea076c20687530e9660cc0a1923f2e82447497893b30bb125d60a18cb707ae57a40f080df067a25d48c5966b247e13d4a04911a899b302426684cf1825302660484d1185d55960f8864c861b0c3406680db05e639f4b5c84490896481cab2566b828625d419e925502454b460a192d11dad4a4e6f48dc302963872948c5b102ae053c7284a078d0a3cfa4bac1e12a3e57a465b83d707fe4a4442481432316037c2858a0712ea59acb6f929321595b7e50e96a3893a291ab35d66b06ea276c24e89e4acd7133c0e78f2b0e36049c4f24a07909227745178a330a1212f48568a3106ea281aaf7c49d143d25d64ba94cf893a25f2948c14301be502419e84f52237446cad34cb7abd2078406f833d08125ac40ed81d103aa18bc18780db231607bca67827d2522502465b55e983c2037c19e83d50812076c0e881d501b60f54b58862f23160c3c2049685299e4a4465b84f50e9250eaaf0c3d504765ac2562c1d11589571e57187190e0a2ba2683c1ed044532de65b949b1a0e35eaa4dc1570296342a65bc32b064e32fcbba814f196d489ec2f827495df2bbc91384a695df1aec35c8fda95c72b9c575870d15dd1e469b280030f212a365719415151a15ec54754158b0e526a571ca9115ca15f45714ff18bb257bca0a4ac587ae3fc2543ca870afe2b12ab5c0751895559623886af0c99547e33d83d92d613136387871b189950fe03a80b700c550c61ea867d047a5ac27f8d75d0361312e0ed8122988f2df421e4bf78e0a2d525faca870b0a2b22503c705039d1f963f28bf917ea15ec5fb47e58fca281a622cc4b18921c246164b5b847250c25abcb571fe2311c5ad8c44a86308fc73e537380c202d2770c155051e1b0477052d189a2133c5094c0b89a2133c60541e1867a0f4c0f08408a52319e433f8958a2970a4c360981e9f5f3ebc6538cbf02aa32da7d7cfaf1af605446954faf82a6055c69141e183b6074484781e1252650da0f0d08f03c13eaeb4b96b09eff033406d80df1cfa42ec43f92071eab12444404f1d9dae256c26589569daf259450e84cd1461362e6c5828905163a2273ec0db2bc1383e119943e8bef1adca8c45b18b62383c2fb8f551dae3ea48418e7d1efe17dc7aa90831cfa3b5c7d4908f1e3a541cb6f8faa9eff3dfc8a58faa9eff17dc7aa908f1e3a420c73e814d095e3b5c7d485b11c1e00ac9ed93730fda073c3fc920325213b5e2fb8f550a3a3eac8418e7d0b62383c013908f1e3a12bc04698090eee14843fc9533009e3ebcb358ed71efd215642a94609daf14440e745b18bee3d54c1e8fa90a424cfc76b85b109664b4408d81712e8e5bf487781df0906067c37290d50d3a14122d8d4311cfa17dc7aa983d1f5200bc7d58477083a1fcc3fb87f1208a1e042fb8f55307a3ea423b94311cfa00bc290933f1dae02248478f1d095e053422996fd1006136404b85b1094d54663428c02a86317dca8c52958932534a6abc11b252917de2fb8fa91aae3eac8b495c71c1d17de6ab8fab0bee50c470745f79aae3eacaf48d571f56547c76b85192ece1fec2fb551f9aae3eaca8f8f311cf9547e6ab90751f554b46a3f920300a618a47d784a7034e1fe4a8f4d57a5a2559421d8fa91aae4e1473e4d57a5a2559421d8fa91aae3b5c92a91ed028662ec78e55659aae3b5c707810f08a6601478e939123da39f29c8c02727214b466ab8ed72ad65424968845b2aca383ab41d2552aaa050c13f969f09b555ae253845b0a3e073c35b84c52ad54b46b419782a52354cc7d7520dacf620ba7bfc4c5240660a40e7988b094e1ba434286b71879355e7bf8e7d241a355c1c38fa89aaf355c77393791c1d483625584af1e3a5c9c0d4979f0036483405b4f7fa2ce621c7bf8faf25a23ea40189553306e0a7c78e84a7011a12bc2a396a325214b46c438faf22ce3dfc04784c51aae3b9c9688e0f2ac6129ac16d67b102d607628f862aafbb126426a5221895e4884af857938a221adcaf85659a8162972929c4b3082605ec8da8481308a13bcb2c851b0d3e494abc1d0071f5d5d9e91b96cb29ca12e478e56fdb0523ebcb41933f1dad5b7e73e8f311dad55960e785211eaa1a14ab25683ad06573c73e5683adbe5a0c7d456df8aca177c3d7843b0a9e557422e8629039e1a2cbc1568380a64b4c0d38f7f0ff620043f7878d29624b3c253566ba2e214ac7d7845f27de598e31484a6abd3))))) (q (q (q (ReplayFast.packedGroup 6 0x7e421683070272082c1d181d5061e110c0ed84ce888739a473285471cbd0c3e105813900f20c1c0fc80db085a0e7c1d0809b03aa110c1ff83a3067a0bcc0d984cf061e0ff43a887532d62048c9b782350fc90c3e19e807907460e2c1d0839f041607e409c830701b610b41ff809b03aa110c17980cd061e13d47398e551d2a3a6473f8149050a1adc54e44f592aa052472c85471c9d110e6618cab0a8e32ea0eac07907460e841ff81d503b6036c1cf809b03f210b418380cd02720e2c19e812308862b148c584f51cca393423b8acd15e6049c5df44f5942a11dc72a8e4302920614540430fa3165e7456281a508920c3a265d7392e6d04e619e813903b6048c0fc807907460e841cf83ff099604e40ed84f504160e2c06d80cd060e110c562918b12aa054cbb682912e6d132e4db894d09a226a2058c3d707aa02c2221c059203602d21ffc1f9140a07e4ace8a0b00f20e8c1cf81f9134e132c03c84f50416110c1ff83fd1fd1110e0fc8079073e269c03c83a3141a16dc38283ff07b2283a09cd59d00f20e7c221807907420e8c2678138899716dc5064139ab3a07e427a820b00f20e841d18a0312aa283409c83d707fe16dc4bd8a3887ff13d41058079073e0e2c6cf85b2827b036c1ff4139873e0e841c583650cc616dc265813d02721134a2744cb811e0e841c58f3b028a132c1838f730e3626842028fc28cc728e44ef89790e36193c34c835329321a820fcc079073e0e2c19e81f90cf2198c86383fd0b67036c1ff96b0899b08ecb5843ff819a08ea0fcc079073e0cf41ff81f91896110a0fcc3ff00f20e7c1d083a300f625d41ff81f909ea082c03c839f07463eec22184570b650ffe0fc83ff12c6133427a820b00f20e7c1d080db060e026c7c18fbb05223a024bdc49d1429258e03c839f07160cf40ed8c4b00f6115c20783d504ea14dc5ab44cd80f20e841d184ce83ab13340ea423b92f607cc11d827483f313d41058079073e0e841d181f903b6036c183809b0886133c4d0494f8e361c245cc41f987fe13d41058079073e0e841c583a306ca0cf4091840f01b60334183807b077e0f5c1ec83d5013604e44b181f91342133c4d18457137644744a749bb89a228642c08a149347267416589c6934361744d0496392c625d62678457136626d42c3898292c7110c22b896287ff13d41058079073e0e2c19e84050246036c066807b00ea25d41ff897b2a3d268674d82851ce90ffe1cf83a1060e10141c583a306ca133c1ff497daf3a0d74981497b83e655bc13d43ff81360ffc74d8e751d020a1422143ff87fe3d647a68283088726b44da849d13510ffe38187af12f60ffc0a2844312fa0a441418fba92fb26dc4d189b50c9e56ba4bdcf831f3a575c7ca497580f20ff439f875316ae1abe03c830b019a036c1c583a305e619f4b58823912da55bc357918116b525b6224802283f3291c4cd8a39099616dc0fc8f1692d3258c4d083c91345258e4d089b3136e26d44dc85e50c9e1c1c53144f58a3213d24abc3d504f1228e0ed935a89eb01e41d083a301be13d229ac2571a0d0c3601980a2841701e41d1839f0416547c29a82f3067a523418683d7285e1412186c07907460e7c105951f061a14d619e807907460e7c10585dd0ea62124183862508ae09742ed85352855218620783d512e51e6ebd78f6a861f0184187474f9b7a093c73744cfa5a23c72265c96313ca049c4be444390b21f642218da1149257bc519444393ca1e6c4ed43ff929625740fc894c841701e41d1839f0bba0cf4191820b07fe18a4207430f86460cac18743ff86460f2c2ee81d1080a176c226859f285a14221e5c44b0bb50c3ea2080b4861b5234284420b83b61d4c20741d595be2b342658ad080f30cf403c83230812076c0ea822f04663dfa0eac33d00f20754191840903a2102c39b81db03db082c28541e1893a222a0eac30f067a01e4191840903aa07440ed840b03c2037c27a83cb2b2a110c3a7918b07fe133c0f692d110c107b60f6832b04760c32430c86106ea3cac093896d12d20b4c4bd48619312278c16989ba899f0cf403c8323081207b40ea81db01be13d419581e10b620dd418695e1047e181c96889e913c626ec2f28fbc87ff0cf403c8323081207840e881d503b6037c27a830f13ce0ffc76b84ce87ff0cf403c8323079656540f6840b0e9e0ffc4ce44cf899e049c4bf43ff819a036c03c832b111a290c01182d32bc2271a1e5c3ff079607844f2833d00f20c8c20481db03c21e6e24e89dc87970ffc19e8079064610240ed830f08161c0c0e888a309a219541ba86a110c21e6c4ab435387960d4a4abc1b302b2049ca67897691470cf403c83230812076c51896a307fd133e8c58f2087ff037c50e833d00f20c8c20481d503b6037c27a8a13061e0cf403c8323081207540e881e101be133c1ff8af51786049c1ba918b1e550ffe18784cf067a01e4191840b0e0610240e881e101be193c1ff857f11460dd42d8825302363872451c0df11b22d6c5e046a186ea56ba1ffcaf116320f2c09383750d32439cad7430fab3a01e419e8323081207540ed80df12ae256a105c48f0976142203cd59d01ae03344ba830f067a0974843807900e601ec10588a300450c3e06b897518121a8465b83d7064e57a4a8f81e1061e50fc19e94390422037c186430f867a) (q (ReplayFast.packedGroup 6 0x8547e6808480975f9c30586250c4e11042db8cd9009632bc6b285e101261dec3f8877720061dfc41b80532962170c6ac85bb0a761eba2f0cd65062618dc8638645005e356421d87750d0a17822dbc4410c4e1894bf3860b0e7e16dc121879b06260c7c12e824305ee0bd48998663052a0aac8298f2d1a0a34823cdc2f705ea332c64d8ca507e60b9c3de864fa266400ca0545b78c165f9c312862708821cfc32782f705e61e6c01b821f044a14ec45182f705ea44cc14a82ab0b6e34dc0e797d1201116de2db8d2120124f8462e48a385ee0bd467a9133052a0aac2db8cdc8f37182cbf386250c4e110432786370c9215643d7879b10c232a23cdc60b2fce189431384410c6e19242ac87af06260c7439f840f0f360bdc17a97c322291e6e31b86490ab2332cc288ca504960fcc591473f8c9e192431b879b04861cfc2ac87af1146092c65448a3849621868e78d448fb7092c6a9479b8c8a18dc18e831305e60be401a811b01c6050c0b8816f0dc6102c3cd8ccb03a232d23cdc2f705ea5f0c829464f998233b46d797f3222a352c3278d2d0e7e090c17087bd2006520a39fc0372c6e10ecab6464fafe60fcca358181030a5f22220c6270c4a5f9c305873f088233043278ced2fe64152220c313063e09843ed844118be3254b5591150b6e31cc63f82950cc5110617b82f508821e6c64d444180920bdc17a82532f86564c170844127d61efa42cd60b05c11f6e3ed88318a76150c2a08c730d5e32023f2c53b0a86150466b86af19bd1f6e29d85432ff60bdc17a8ca90f375f0c82a473f86260c7c13086252fce182c66c8d65195e31e4024912d0efe1ddc3bd883720061fc48268d590b864d142dd8d3d0a761abe022963e8b870bdc17a84410b851a864cd89970aee2652331d7e72fa9194692a988308766202327c625190d17ae129824b18e5179601e963e8bc31b8c6af86b71805170ebe180aa8b6f1ae41f688310b8116d64eb836713cd07461f697d281b7153c57c4079828a3cfa03ac07907f6074403a839f0716036c066823b1f5516ce02e80808a6b10ec2ae44f587164782267c02f21ba108204dc079060e026a058c0b1081d13364c9857f1455110e2e19838827360ec13c409b80f20e2c19e809b073e19b4207983b12ad01d604d833d03b601d409c8217085b103c1e4c32304b904e619e81db00ea04e409e8079073e0e2c4518457244d04e604d866d00f20e7c1d1833d060e04e462583c907fb10ec20843c98bb210ec298855c827301e418380db01be026c33681390a5e520419e807503b6218403c43578e0a267a09cc13916f10c3eba093b4861b1c1c576413d87aa103a03ac30d06ae0f2409e84d100ea1cfc03c870303b6037c09c839f07160d9418785b507fa10b42218b190b0e2f0a221c4430c9e30842668da1182e1f6ca18886721ee2e8a221d445079a30842c38b42885b05240a68e6110363d6a1fec2d9059e2d0c58c8b0928621bcc2f08b3a861f2bec2c38b86861b076c19e8123067a01e41fe82f31ff20d5c1e4813d09a2037c50b807907420e7c04d80cd01b60cf4216821707fa0bcc1ab83c9027a01d439f87530e06076c06f866d07160e8c1b2830d2d620c3c707430d861a13442218a1f177613361e685e11b421f7ca1a444382920534653413d80ea1cfc03c83fd0e06037c1c583a306ca0cf4179813d178a308c2218b411ff230642f086f2888701e41d180df027a04e460f858700e904f603a807902720e2c1d1813d1792110c2c38b1a888701e41d1838b027a0cf42168bbc827b1cfc03c83fd02720e8c2218c5b027a5ac433f8493185504f603c839f071604f2221c0750e7e1d4c03c83fd0e06076c1b286f3027201e41d185e50bc213342218ba52862314a266c07907460cf451f82f328623fe4587407587920d5c3a980df027201e41d1807518aa134460d407587920d5c3a9807901be0e8c19e8075099a134459e842d17cd13363a98b65085a300203ac07903b6037c3a983c906ae1cfc1fe833d024615fc26684d117ce01d460a44cd8e7e1d4c03c83fd03b6110a1e4c73f0ea601e41fe870302720e841c58365067a133c1e48ae91152133454f86f30bd62b8433e8b5b2d61133603c83a10ea60cf409c83c915ca50c4a0a8a8f085a2b1a1e4c33d00f20e841cf813907922a6c2c38a83085a2a5a1e4c3c9067a01e41b283a307160e8409c80df0e061d4c26784cd09ea2a4c2168aca899b1a642da86c30ca2193c56743c9867a01e41b2838b074204e43a984cf10b21f64266824309ea1a642c383c9154250c454644f58e7e1d4c03c83fd03b604e41d083a308862baa266c8590fb20cf403c836507160e8409c87530e7e133c266833d00f20e842168954899f2ad455b8587150a10b455544cd9eca2a521e4c3c906a1110e03c83a3067a161c2bf8c0118a2048c03ac0750d5d10b603d8c4a86af0d5c03c83fd03b60e7c1d0838b067a048c06d80cd060e146c186823b2d6235246b18283197d0d5e03c80cd01b61cfc3a980df02720e7c1c583a306ca0cf44b48877136a26a41ab84930cfe26aa187d207061d04e603c80cd01b619e41cf838b027221221ffc79b1d250d5e1ea95e128810c3e20984171fe2157a105c6a706ad07e674386b71d05026e06f809a83ab00dc29a413987fa133204dc0db00f20e7c1d0809b07fe) (ReplayFast.packedGroup 6 0x36ac31f80770c16192418f856d0aca138c643915d110e0aacafd91151a95138e013959883a3016401a88872211073604c81cd09c61b9431f80770096074469995cd2f6a31bcbe08d2483a302640e684e30dca18fc03b804b0a561e6c99f81d08f3718fc03b860b267e0c7c18982610b2a0224ae6856508a220c42dd882f100e59ec2f784ab0dde4462372c04b224a18fc03b8637063e0c4c3258321198e329429597b50aca32e40e98c5f04c21a44247825316c21abe5a384971699138e02591250c7e01dc2718cc7063e0c4cbda856519725f0462f826104a6265a271c04b0c7e01dc28f84e30366116c2ca804b224a18fc03b860b268a575c31b831f0626192c19095cd0aca221c37297c104c231cc348848f02461abc2118a6a8dcb3204afd886089c7575c6ca97c103a3573464641cd809618aa04cd5912aa641fc03b863f0626459c18e864b0642026400d81cd016e09a422781d10812102c295873d091e142a0e8c4e3063e01dc31f879b0626096c0e897d30dca262a0e8c4e3063e01dc31f879b0626096c3f285eb03a1138e322863709c61baa3f2c04b00ee1e6c6c18c7f1146129a0e6c04b00ee18fc8b3831f0f360c4c12d81cd0c9218dc2ac85eb0fca262c2f582f505e626544c4898710620d9c6c188a3aac6350a3f2cc871b565e646a5409981320c7c3cd831304b644242f588748f37192431b97c100b255540199109052e157c442879b184a352a3cdcc250a8a05722e1c5c311d223ac382c70511d918fe03b804b0f3618fc65787e52f82517c39f47e580ee012c3cd863f195e517c63c804b00ee1e6c31f8caf22ce34f46b295631ad51f6e8b38d3c8f3735ac3228637063e0c7418982f50b2a35943148d9328ba5f7c89287011ae2431c12e8d3d0b9e17446aa840b2856115c5d587e50f361f6a3f2cc4d188918fe03b804b0c1619243228637063e0c7418982f50fca228cbe0863f0b7635943148d9328ba44943808d71218e09742ae85d12856115c3428c448c7f5f046ac802f063e0c74189863f05e620cc41c87f10f02108404b8473028658d2451cc790fca012c305831f062609844518d3d2ff235ac2bb941c914735ac4518d650b7661ec41748a3804e3eb48258d588fcb01dc0258637063e0c4c17a85e51aca18a48928d71218e1e6c13087db1b2634f23edd7f90aee1a145b0479baf825fb4bfa8d588bcb14ec18f83130a86150469e8d590f5e098435740778096182c18f831d05ee0bd417c82c900ee35ac66c84550bca35942ca879b18f201243f287db195e44b4013877f0eee1dec421900321da02a40c0827d089a050467f93971a3a148428486ef0bde15e497647e580ee182c2f28d65009635ac2ca879b18f24fa465787db98f2359418f832120f2356403197cc8f37012c03b8d6b0bca35942ca8cd90c161cfc3d7853b0b765bcc41745e580965fa2109c5cf2e5101de03b831f063a012c164860b0c8a18dc18983210bca1e6c3ed88a30fca255c6d686290e02431c1098db092af40b43ed47e58c16012c03b85e50f361f6c451831f063a0b243f285651381253641788a9900e61b23f2c5ad063e0c7416482f705ea22a44a680372e5209f42c987e4929b00cc92a9637087610a406c8084915316b432486370ab2354412585431619228e18f831d05920bdc17a82b32faa5c0c13e97e50b261f9422097d71b2a59046a847e5998e4d146a88037052a58dc6c1843b221a1dd46d147db8f3601dc18f831d00960b24678970319da1f94bda8cdf2f1a011cbd9880e8f370c7c18e804b05921e6c3ed970319d91f6e3cd831f063a012c164860b06260c843ed825300921784b818dac8fb71e6c2f2831f063a012c16486450c6e0c4c6468c87056618a438090c7192a084e1098457137e271438789c88f3701dc025860b0f361f6c4518c8d1062317c2ca85bb105e20e480187812056000404948a384a601242f095cd198d1f6e6788c630fca326c8968ffd101d1e6e03b97d70096182c2f5879b0fb6150c6a894bb0bc11f6e2d686370c9215642f589948f3733c4631956319ad179618f804b0c9215b22bbc5651ad501de189831f04ba0bd46c9807684272e7c5b68ba10b9e15dc5ce407780960c4c18f826104ba0c7416485e500ee084a2f2c313063e09742f282152fa91796305804b04860c4c18f82610f5e179439fcd6b1ab25ed46b245e58f5e1e6c2f297b50e7d1e6e3d7831f063a0c4c1908dad1b2a1504502421385ee0bd417c97d5042609f22f2c5e519bd1cfe2f28cec8deb0bcc17c90348dcb350c1248c7e8bcb014c2f0c4530566564a0e8c2f505e62c5417a82f306d60de4588404b8096517c0e845c387da0fcc69045b78a8626520e8c6270b6e012c2e18649063e15bc1898637218e09840e885e5099b17ac35041d186260c7c1308637218e19242b78645063a192c19085570ab20a8420586e503a2094c2f0899b08ae108c2669085091e1bd20e8cc9503a231fa2f0d06b04a6626a2e1c5b718f2192418f856f062618dc31390c704c2012c19097e700c65f342ab85e50d42093c69e45b78096192431b83130b6e189431384411aca431c6b885571ab21504ba845b78c920c7c025856f0c6e189431395550882155cc4c829b06260c7c12e8637218e191418e840b0dca1a8412587db03a2350a220d5550c9218dc3d7843b0ab2))) (q (ReplayFast.packedGroup 6 0x3c244e297531e1d271621d80390852119c21f8e4d1e0633e467d87af0a76194478592b5107212f43c0927f30de3c02328c43f1c9a3c0c67d86511dce4bec6ef46519e063a9c328902d1e19194675386250b3619446ef8be51e024cb421f8e4d1e061ddc0df46519d4e10fc7268f0304a6009c4424561a0fa3c0221fcf030ca210ec6ef8253007e027c21f8f0d0c2a54cc2b287ff0ece459c14f858b1e02150c785443f807e027c04e85611e1618942cd843f1e0a457c7818f0f2692541430f868507da2f722b0c03f013a027c3288f0319f633e42d6861b0ac253e42708f09138a480c22b8f0f22f21a1435b8511306230f24e2cf030c3616b4209845f22be3c3c8bc86850d6e315434f94b28ac300fc04f8f030ca210ec6ef8253246615848af8f0f108b41643428b628ac300fc04f8651087648cc211809d1e06377c129841308ae189c787934920b21a142b08b4916a2419438b8b688ca300fc8388d810a7611cc4e2860b0ca2377c027809d08b6027c0a1850f09ce173c7848f0b204a1fec0d38f0d0c4e271a328c9db138a182c6c0847320e214ec01f8cfb19f2040caaa8ea70b9e3c2cc4c8f01108a3c34313865131063c3c784850f0d6e5a0a422cf03056661b441e884521d61ec43e395270b82001416f83791e09276e4ed8f02938b3c0c4e289db84a6092c4ebcddf31323c024e2d5b71389272618a82c8938b41c478189c50c36185478590071e19271e6ef8f0304a63c3c8bc8685166648cc5c149c5970248cc59849c18d824f6c23b946293774cb4a3e479f80921e7a4d5c6112b2d268e8138f0292f75c743bb44e189ce138427591ae92f300b4980935c92eb14ec4b4c5950c1a436a4b1c2912259255e23f919e92974cac3fa48ed8c1a4d12451c0492079221602795df00d52186017814d095e515a423c6c125b121061278f4e9063154ca4248159296258416e89528fcb0104b1242fd85d60f1480582fc8f370d14863473f860e0104b2b473187c24af2372c3e12c5d0bf632b837905f91b0e33092588c9f00e47079116820f041ca55464b873a4f5a324c473308d18fe07280e9060e05fa310c59508aa20322f5d32d0eed17963608f2688830a44a7e42f78df6460a109c145030a25220e8ca3d2f02288a0e6c63706261a4432482131a7a0c7c2b781cd00960744657907d1aca155c2f295f683a3110463c863706261a4432482131a7a0c7c2b7804b05ee57ec0e8888b0ba715ec44442f7839a356401785771a3a0bd417c8cd926ca014c67f82f72eba1e140a192c88aef14842b6c04b08bd11061098d3d05ea11046c98d648883084c69e8041039a16b40328213088234f229ad1f30ed9110618f831304c258da0e6c2131a7a110486f8313063e09840e6827f1aca179463c804505ea0a5c14a8caf0a6a57548a882c3226d14d66b585950c1a4fa2220c2131a7a104c02586490c6e0c7c18995fb0f5e10ecbea82150f35084e2e984410f0a084c6ac97c119b2014c17b983d1a39084e10985350b5a17ac13f84190e7d14d6109831f0c9215b42e981f70c6e3594bf497c11ab215742a28577146911062e985eb04fe48dc29a8cd92f82356401884411aca517c3104441a46e17ac13f85ad088114d691b82130bd609fc18f831d014a0b24b818441b0de32bc10985d30bd609fc220873e85ef114c17a82f90152608431f42138ba6084cbe08cd90c9632bc01685eb04fe0bdc17a80930c9e1dda109c04b042614d422e463f99fe06048b145358b36174c0fb804b0c9218dc18f83130a6a09742b7863f0ba9084e6ac82130c9707dc02586490c6e0c7c189945f0c96157c12e86e48c97174c02595b68c43024c65745d3863e07dc189825b0bd6012c32486370c960c84bfc87310ab215742e985cb0826188485484230d22123c5a4851f1ae21a145b0857709ee1802310c6370c9215642d6831f0626096c02582f505e61f6c5bc91250bbe2c4c58b8b31166a2ccc32b869906e21c6431086c3102a211a3edc63729491e6e2b7869116f11cc618f81f70626096c02586490c6e0c7c18986e58d2219162b78b568c7f012c31b831316ae180439890c68bd7192418f856f0c6e0c4c0fb831f04ba1924a2e855900961a445ab4213995e3594b708291051e084a2e1d5910b611336020821e8097012c13f945d099a012c13f86490c6e0c7c18985c31aca0a4469e81cd04c200dc91e97d52f82155a2e1c4cd009609fc18f831305ee0bd414582830dca352a266c04b04fe0c7c18982f705ea13342e185eb0c7e191465486e5afaa09ec0e6844b2bf60982322c04b051209fc18f83132aaa09840e695911a8518fe3ed8cae8bd7012c13f831f0626352c66081cd2aaa09822e1d7e100951336025827f28ba012c2668d6519820a04ac884a6899b012c1478285042716c4ac88cae839b192431b82f705e6087c11080450aad026604c82910526350a04ccca9051e32d203bc8412259012e18980990c5218dc863804b224a18fc18f82f500ee364ca2e825d0b9e00d4266407786260c7404c8629039a103c31b90c70c8a012c380863f00ee192410997c100b25fb42ae910928ba5f7c44285d10b8636642a28d5284270c4c04c86290c6e431c02591250c7e0c7c13082130bd61b9435041cd80ee073404c46e5afde0262109c2132c7d07363148852813302640e68cc10096) (q (ReplayFast.packedGroup 6 0x2a4e2258cd519a61b1c77548cd90f6233471d82971447005404f48cd919a334c66a8a8d1d7a3aec51183ed1d8d2a3654182a30795288e66a8cd30d8e0a641e548d5854603ea466c4131d7e3b0caeb8eba917b0a5c75c48a1a4ca1932382c667090d1b1e36386cf230103de75e8ec7151a1aec7608ebb081a0fb407b8705070222840bd8ebd1d8e0e0413f86b91d86104c75f8e3b005e025c3bd87f1117a0a6475c48bd8826441475f470581ee09fc75e8ec71d760fb42068a8d0d723b0c2098ebf08960084466870511aa0dd414f8e3b005e025c3bf87c5053209f475c9595055623a438c8a228e0b3af47638ebb07da103446680f704fe2a3435d8ec10d723b0c2098ebf0892105c20a834f053e38ec0179549028613cc241884921461c1207bcebd1d8e3aec1f6840d151a1aec76086b91d860f2c45e80f7280e38ea382c70511d12a367638ebd1d7610341f688ea95071b2c36e9180950307cc15d95c294c70924014879e947f1a7c89d4a3d86460c541304a3584fe5b72511c3ed05020b8a50fc59b0c4a541250ec4b32b4123b62ca88ec942f0a2c407882f1072400c3c0902b0002546a50ac5952689280614285b093570a1412489aa93cf5d2c2ec49e582c64d2a1a9c69906a5272611889c904c11b6e022927f1a610ece009827f1cd20ecc253828120f63d3a2a8d8030f090ece00995911cd1004e009828b050e129c1418f4f290a03de1458013050e129c1418f4f06b634b4697827f01ee3db4022927f076637ec013959924523de43b5913f0b4e400cb2c8ec2876734b4697843b2efa10a476184672baa40b47bc40f78aa200bc29d828b00260a1c25382831e9e0d6c0f78d2d1a5e09fc07b84730cd610848c0864d0fee14c404391e114ba0d54020962104860ecc8ef924d1bf50ece1188d2d1a5e1cc4bb58261020e3a3207bc27f0516004c14384a705063d3c07b9521014103de36d814303de04942658041060e532407580f706aa09d41ea83b281ef588407b8d2d1a5e030487e46db805e14eca23877b0fe2108423985ab08ee3dca2d5c17d2445154620c80130c6a590a060d621018258ca1adc5ab06b64782012c0c5008205f4183847b01d5004e13f945d0b42004c1438283004a1b6c6c985530aa23d84693835b2a6a46044eb49e380b249b24ebc4bb089d1b6e36d8f4a93474f04aea46dba8ba346c2b0c5a1304d009613f945d0b42004c14380251b2615442b08fd306c2348ca9a91812a5515866c985a10a764d540a180a1029a1b6c2b086d71dd51b6e7b18d231c3d158629d9355014205346c985a114ba0f6c2a5855103de050c20c945d06b60104b10830704621584a658d2b13ae54d48c0963322f6031439894c1020e016c0844561877a04f61a0813c804b004c29d827f05060a1c9aa81430b423d2401286650cda19ac77583bd07760f4c207834301cd009629d802f083e1fd43b393550832168499783592b6a4ed430586290c4a3d4c7a8868524b9004e13f85a10bb6268c141827f050e158436d86d71ea61b7436586b11e9a346ca2e85a112fa0284ada84af002609ec1a789c5095e000c012802f25ba3d2c7ff91cd102e4592009cd1b002607d4326851125b200bc7a5847d239925f61ac827b03ea25f24edc4af138b144496c49a384fe0a0c1438561290a1b6e2d08f490bb607bca3685a10bae364c351862921591b262269361270515862d0945d0bb61ed436486db1e92348c8c081ef2e9612e481d40a1814209fc78189c51bbe1584785828b2aaa39322b0c9a31e0207bc050827f138a377c78185611c9a0a1c782917b213633ec67c89db1d4e485c0d6913493b7028413f89a31e0210fc78385611c9a3c0c1438f0513b61e1496749db805e48dc3f794470286432a4d1cf0301420a0c72682851e160a044d14237846e0b224e2c9c51e0e3c0c03280a104fe33ec67c85611c9a575c14182871e163c0478289d79b260d6c0f7909b290a3da4183853b2a6a08c49aa80c5210e050ca44456181423c0c4eb8f0505120a042b08f0a93af3c0c05089d71e020a1440d8f0a93af577405049c59e0602844e28f0b05160a2472683f71e09271678180a104fe10fc7808283050239344d1c81b1e0910fe2d08d9303de154c02294be814310fc78380a11e1615044e28ddf0eca39348b389a31e0127164e28ea701423c2c21f8f0722ba0b0cbda8f0c938b0284785843f1e0e15049238e4d138a00c401589d6938b3c0c21f8f0701423c2c2a092471c9a186c92b841f1e1a1fd43fb8837010e17044e2918f1bbd27160508f0b2a4e3c1435c86c11e1e3c244ddc62724a1028621f8f0701423a9c4ed8f0d0c4a166c4dd89c51c9926ee01789ba938b27144ed8f0d053e40ba4edc0a11d4e40b478140a1938a10fc7838f03014239344ed82991e02092c2a2910520621d943f680091bbe1fe48ae82c3034e3c324edc5a1138a3c0c2eb85db0c16189478689db2136364c0f782ab1b52089c82a80371bbd276e21f8f07005e3c0c780864b84962802050c5a1053e408c2ed80a104f6192c1aa974a938b2714726982513b51946129802b0ca1276e4e28e4d087e459c20849c7809210da4e2c43f2d5a3c1a328d2a125d910fe21f8e4d0ca23c2c7818cfb19f257346ef977d0f5e3a9c29d89c5311e3c324e2c43f1c9a19447858f032b9a377c21d95d522fa) (ReplayFast.packedGroup 6 0x4ec1cc814082bf057c0cd918a962f13b407084f0962b039cb5280e2962718a4ad84b1180924b7a587cac321521802586c4bd2a692c260e782871ae12c0ec3a89b295eb3a7c72e81491cd92bce20b926a8b97172cc2184108c0b1bfc30241c18382280a275c3b109d52bc66c0907108e614ecb4f84d895db0b042d3827d04ee0d541544aeb88a24752275c4eb258d2ba61f3860b05ba2612570c1ef052a45ea52cc65f0aad232e52c849f09462e1a464c8cb0e3a232256fc4bf305d200ea818802959f119c2434acd87ae0f5405b40ef81de0f143e7492789d62c7a42fc34108111f7632f8fce8f33189c2a08f708d2f12cc27841598d2e05643cc87dc86672b2c19946ed8dda50b23e6d21301710cce19995a88d8b1b1442f87cd2b51226e49389150946226a565d5ab0f912b1e19c839f08152b1687296029587180411e8604956b4e7c8e94aab8a6e15bc20b802295431454b9e4a9f88f6120c8fb4a9d9fb6150c7ca4a9ba5320acc22a939c952f0fac0a89566952700e421444c7895e053c147969f09ad0c3e18784c7142b1484af246cd88ee543a263c30f1096010c0a1830f0d9a37a40ab8de5098e18a46f18def3116144434288311bc2097c141824b16062d442e784570855131e30580430826050c18786cd1bd2055c6f28c6d18d202246f58a93142a37841838a9b085246c407580e708ae14ec2aa854d152e0314080855b0b821934417869f098e30f46138493181d2a6e29094850846116a50ac30f0a4237ac3058143061e1b346f48a9b0d6e37bc3138a151bd92a6e54d847d090a11cc0168143061e1b346f481571bca37ac549860b0826022454e85430b8220bc41a84c7208a2e242698c2f074e12ac34f86e303ca1cccc314a9d9bd6182c29d93e4953700b40a1830f0d9a37a46f58a930c16010c21491b108ae14ec54b93e4898f14442638def2cf6189c6f64a978d6e37bc3138ded2aba159460546cd8d9a14746f346cdae8e50ec6f1860b0d9a37840168473152e37ac3148def0a8a092c342894b9296108254bc4731bc2378c1418547099d21462a096468d9b1b346f28de3050e31a4636852710765d946f3483ba36a424c21788508d9b31b4634883b1bd6378c30d82950d991b86017951a8d9b31b4634883b1bd62a4c01286e10d621b3436f86c903e2379c07d802f0a76591a370c30721de0ef422684012c42561452e430f98da31a40a180a117fe05446f28a97060e2a6c6f586e105460ef41dd83d3061e18a4207834106865b9a187c6e1061d2a6eb288a9b1bce5b0c6f14a979536379c6f085451536379c017841f0fee1e0454b4a9b8902488a364d1b5004a49fa25bc4b70d3e13ca187d3b50d920c3a54bc1bf1bc52a5618396eb11a91b2e36586dd25ce154c23e956511a928d63588a3495270a2c6f14a35860e0a54aa04a2386b654d2503cc3718721c745e9491f946228bc38e89f091b7101493e48cd940e282a461c571214e08fc05a48c18aca53c4a9948bf852a44f241dc6e11076113487748bd88f222be9249604914f1b8436c862a9143484491d46c7987e310438e8bd88cdb092c173455faeb6039227ac6d7053a52ba153c5652aba313a07bc4131d7e13d429d8ebb01ee38ec009924681ef03dc14d80f7054e112c010801530d2028a07bcebd002a3aec07b8e3b0abe027a07bc0f71d860a2427a853b0826491c75f455f917a3aec07b8ec3054e104c75f802120861fd441b8d871d8a19b42af84088cdb0f4c1ea91328abf13d420980f7082e07dc2af866d0cd60a9c00a801f068603a227ac2a7002a006c45084f51d72229c3638ebb081245cc1a088b9049201f46e648a79d76104c75f80f71d8613d475c90430fea20dc45082a70892008400a801f19aa334c1428d87117e3b141d2839f071a44cc453813f11b60af40508127115e439437280e289eb230414a84f49183005401082a711821b1c20448c186720d0411246c7854e112c01086c69143104c75f80f70a823b0a363c3d307aa09f227ac2a70896008400a84f5044d03de2098ebf118638ec017844b082e335466980f7083e1fdc3c086c71142175c2ea92fd04fe2a0c46648a18d8e112c20b8021082a335466988c10bb2199445048c188263afc4618e3b005e03dc20f87f70f024c22363c0f7118638ec20b86251d763b142b580130aca23042e7891e81ef104c75f853b14461b1c31483cb01ee0a8c51a46c7854e33546698a830d8d288e29d82a70896335466985d70baa0e9c363c6c708192336ba2809691870a7c51142a788263afc4668eb900622a4c1538ebb118638ec14f955525463732461cebb1526104c75f88cd1d7200c4009904a854f2a547618a93119a3ae443d84131d7e105c75d82852dc62a5c71d82a71242230c2af829b0cda3af41bc88d0854f2a5c71d8ec3152a233475c84131d7e3aec14296e30d62410c3fa88371b0e3b143138411054e03da54bcec3119a3ae420992671d7d2a56761861b1d750a9e54988cd1d72335466982a71d860a1414d88be854f2a0c15383ca9527104c75f88cd146b151475c48cd919a2a4c14b8e3b08263afc0178a34952721ec466853b08263afc5498e3b005e107c3fb87811d76004c0494a93952655546e64a9395263b0c2098ebf002a028c0a18179280e058c75e8ec11ae60282549ca931d8e3aec1f6881b1d79)))) (q (q (ReplayFast.packedGroup 6 0x197c2ae457f91c223dc38e88f8859f0b3c49589290e3a239a1e5c3cb0e2a1c8449943cb925a1c2c49542cf859e23ac38c88e8859f1c9c390892e82d703dc4458719111904f60a68f2881ef104c3f3813d1d3205ac71588991ee20b3c7f18d9b1b3203dc2258d710afe2a0c2ec862509c63f9209ecd7102d61f9c09e8dc900560b3c7518ccd199603dc22584152b323a94312902f161e1764603869d2a6904f60b582cf113211246b886530f3e0f2c71a8f7b245204f43b696cb246e51947f4479f81ee2c2443b43cb82d64ce402582cf01ee10543cf83cb12022a0c27186251b651e7e99c802f0a76107c3fb808723b232645118e0c8ca705ac6b8802f01ee112c32985d70bb214ec20f87f70f02021ca5e91d91612326464a8a828ca705ac6b882cf01ee38d445c825309c61e7c7f6913f1df90c261218f68859f05ac3f388990826194c74c8e6d1b9200ac167853b2792107a167c7e70ca635c40b58dc908263a648138e7b199a332c07b8021002a089c1678289039e0c2443842cf81ee00843f388991cda03ec167487186b64602329cd71051603dc43b457f96120b3e6b880f7113215fc0e7416b859e05aa2bfc40d2fb10b3e20b887d08ae226c444888b0b0e15ec43a90c9110d04f607b889910fa21dc22b888905b60b3c16c887b10f204f443a416b82d6226c267c4151116128c24b887129c622020b5c021002a006c00f90ba81ef133c3f3857f1d3e2264736816b08ee21fc07b8dc9033700aca6f40f7899e1f9c2bf8e9f113239b40b5847701ee1124209865310e62bd40cd8fc90302449c73d8031083a1fb480193bd167a392a329c14302ca3974b2498bb030244d4725457f81ee05f43f384cf01ee105c20a8ccd19961b7c224971a899f03dc267857f08e6112400a801f2f3a05941c980ea8aff625c0b544cf899e05ac48180f6899f09fc0b594bd0ef61fc4adf857f028a09fc0b580f706ca2a3426788a507620eac1d283991212233c47188d90ca60cc417f83c115952a360b5802f04fe52f43bd90ed002a007c07b855f021653dc2bf81450892105c20a8b41151a32647188c9516612a3600a801f01ee157c546857f04fe05aca5e877d22aa1054a71913503024e044404b4182d615fc0a28824967b06a40cd4b318dbe54b2546ca8d02d603dc14e82951dfa499c76a4a8d8afe09fc0b594bd0eee400c01780f726ca4ef40c0819b12070a7414a8f4324ce3c6a0cdc449033515fe44c827f02d652f43bd87f10afe52c47bd457f853a03da0b5c0f702d6104c3f38e9904fe025420980f712063bcc13f829d08261f9c74c877b21da35c49148e2b0efe1f14c39915d11120aac853889b05c2221c2bf888a920703dc0b58a8c910b4334c10416b88261f9c74c8d9b11323dc46cc8153028a22147ef8f392302240c241816a951b104c02984530fce3a6444c8f7101ee112400f82951f3600b49b290052e9a3ce2442c4130fce3a6444c8f710896050c0a2918d1e71213e257967a8f331ddc27ed0030ff25c8216ac02721e503de0e787e7113235c4206879901ee22642068d71039e09fcbed889908263dc4a5e877b21da1ddc801860b08ba117c43d82dd05aa4934a4a8875201237fc8348ec7226a01ec44584fd168503de6b881cf0fce226420680f70f335f6c73640f79112226420681cf082603dcbed8f7081ef226420681cf04fe00bca5e877f0eee1dec3e290030fe2107c43d83eb01ee09fc20b801b016a0aac17091030ae615e444340f79132104c07b884f1efa18943cc8f7a8fcf22643f38015013a027c9a4887a8f3f00ac22588850f3e3fb23f3ca8d0fce073a546c0152a491f9e6b883eb0fcd22e620984111ae2097c5988a8d11712cc6129824b1c192a362a085451f49248e129879e9133148444c490d893e12845a84903882e104c20a8d991b361b7a480cc991c6a2a3470648999132104caf248998a422cc42098b412106226244dc01500364eb244ccb3d1662006c44c88ff27ea392c44d98291d461504480841b20b21fb448387f9092e534a44dc4171d4a15ac48148999662117c20b8015003645e408d889900fa18948648ea50aca226a44cc4170826105475190890a82244c49184a3092e2264a71890c8aaf19942ab4b3d966211cc5ad847716d22cf45b04b6988ee05c45b0d0831d3d2d6e59884131683420c74c4b318a42104c5a08b310286023c224801b27ea3bcc6b8902d28ee3f943bb982902de362c04a4b41966205bc5a049038aca240a5a3c47710c12d062908b310286005400d811b00fa41a40178021002a006c00f8b09012e1dec3f8886f03c3078485d4b318892005400f8b31039e2d0487785270236038c1d192689687124c25088949683104c00a8415003e046cab44b3d889253d2598c8730892104c00f814b02ae2d045988b430276060459e8fdf00a6114c6b8802f050e4ae40494b3d803e11240a58157168604fcadd841321de149c35184ef08e6199c8c08b3d1b352d0e2258449082e104c79c8d191e7e345c01790ef0a4e13bc239848310de48bc3fb8f432d7635c25a0c15702961124209801b28aa3ce479f852709de11cc59ed4a11ae12cc6224801f1df233dc75b85272b112c8e127964480b7016c2474b1b8632438255cd7bf06ce0de455c4a9582fa2a5223fc4b3082611fc23c8ab4963318d4bbc419b803e) (q (ReplayFast.packedGroup 6 0x49c07b801510f6222438a888e824f0f54093801b00f61d1c2e943d5803601ec3a1888a824f006c03d87350e8e049c443401f8d3a1974971401b88be006c07b807b0e82121a00dc015003e21ec00d8882803f01ec32e801e81df0ec485c401f803e220a010c2890765007e00a887b00f61cac38b88891262223a00dc729111500561ea807b01de21fc33380150042006c00f892f09ca42ec20a840b062a22e220ac021003e005400d843f00f5102e1ea807b01de21fc33380f708160c4c1a2889911161c3c44743d5923a01ea116c31b064e10220f0c3430dc9049e20b857f0ad503be077807b082e008400a84150036007c09380f703c219ec34e83d907aa42ec2258889045a1c94326865d1115112e03d869d0cf6105c20a804b0c9a197426743d587aa239444443d580f6078427d888107b2049c34e867b01de105c20a822d0c9a1974249888a845b01ec18981cd05b2102c1d3887683c3049c07b807b111e08b4444870d03c108b6093822d11ca220a116c0f700f61c3c0f0d0c51115049e03d8021002a006c00f874b0e8a0782077c07b0042005400d801f10ea03bc116888f024e22241ea843f8e961d1421f43d580f603dc38690bf1115049e03d822d111e1d2493980f7111621f43878457110503be43a807b0896105c01080ef21921d24467887881df21d42bf83d5068201ec22580210e6e236203dc12700f6005400d865300fa13cc903865501de1d3423186611eaa22dc2bc89128cc301ec00a801b0ca601f4077953b10fd03be077888a8cab13cc0938887082e189c2b540ef81de01ec3298021003e005400d90bb00fa481c24b88808ca73efc43e41db83b640622fcc02f270d118e32f80150036118a2bfc44b002a006c00f8ac315561802231c55b00f90f061e0928f08c5146e2538f8f17d22dc203dc07b09e7117c077c88d0a3e03ba03dc88d01de147c03d44d186f256a2224c3190652098203dc0ef00f613cc268844889e7146c593857f112a13cc449457f8afe13cc24c88fe8aff242c24f88fc8a3715fc28d890b094624422bfc897113e125c44a4449889210542b9c48f020a142203dc07b08b514b6032843c8a37126c24c891889e71254248889689cf19341ad85b089a31ce4243c021002a006c00f843e88c71a641e0836b06a110fe26790ba80f701ec7df44139cce1b0473143f5889a43ea1e5c1b32bd90f1620a89d68717146c50e409b80ea026a105c67b04150dce15d937286a70d0c625433586f62eb217ec02f083d0bb614c843e85d70dcc85042078e96081a167c43b152508b61ec968881df1ac407741fb88a662c20dac29d2e7505ae0a498ba82b314cc56c413b82aa57f2093c88d01df03dc07781270042005400d801f11161c6c85d412790fa115c09380f70e322222093c0ef02d624a2077d073024e03bc44d88e0824f03dc07788c881e70f4c19c838b081503be07b80ef0e162232077c0f707ce03bc2bf80ef01ee23141f38457059d03be077889b11f103be07b8723115a03bc0798903122e6184318868d027503ce0778127115a03cc0ac81b508ae15cc47d84fb30c218c434a86a924b21a3445a88ef11e6224447888d711ea0cd4116865501e219dc23182ed078214b20dac15901ee1c8420b83cb12423fcc49290691149056607b87210cbe49640ac83cb120a227427d892c81df22b407b80ef036a13fc1e5845711f506d607b8723036903be45680f70e4603bc0dac903122e41a409dc13b122605660ac8652827722dc2fc8579122903ce20984150cc204ec279848681df239445680f70e42105c20a83cb118e22c427d83c3121e19dc07981b51242353c32f88bb24b2428c19a822b05a2227446e81b705da0dac07790a4836b03dc39090691176212419a822b11a207ec17e41598b9e23a209dc413082a139c455412781ee1c7400a801f02860df436188c511d604ec0da80e3113e4d040728933037a237c1e0891b082610540938159098a121a0dac14301ee1b0c46288eb02760f9c167837d0e3a13fc45981b509a20f1406f80fd11a60d4c48882eb066256a446f867701e61f243e586a90f9e1e743f4986103220fd415687e689a306d41be8143002a007c07589071266134446f83c1024e0562361c143002a007c49586c3109203aa495c143002a007cc38435386fa234c19895a90f921f641a9891b89fe22ca44dc89b1f7d245e48b892b0e56246a48bc7210e46245a499c417082a3fdc18590a28277112400f84ff027523ae475871d0e2224ca498c67b0d3a012c8c0492f8826105424348e9882e104c52c48e588ae21f2464c2cf11d21c6c472845711c122b646480f69157198424344f381ee112400a801f115a13cc38e88ab0d8661c2496c495121d24762258021119d0f5622583d52e5520363d6880c9213616cc2945f9882e17e22b9c4170bf615ca481c90312661c5c48d49038e461c2c48e48c5918a24bc394891a92030eb4b7c48f7a11e3c7a475c9310e1624ba473c3e52139238e4718fa907e63d82471c3ed07de3d5a46cc40b119f0e441d3827a8ca7353c32948c98e3a222a462c71d0e46246245cc44b00425a1420583d304f917e62fc856a914b15d42bc88ba913319ec34e918090f3615c85e958e90e70a742ed4871b02e3a2473f82811ce51f9e46488c48f3f159474b4653882e104c01080152886) (ReplayFast.packedGroup 6 0x1924bca490588ee106a481c4bf2f4923fe0aa958c91fb12e444748fb896644a444485a502f62a7ca0448f98b4e222247ad4051e2123ce2068bcd11e323146b883ef0b6123be18b88a491d71c2c52248e9851e1b040aa8f8891cb12ac82b48e19e2605a47c548df911e220c82048dd87ee129a46cc6c1007e360421584730a76490cbca48d787ee16c2469c6c122712346a499128919f0facb3048c982aa2a82463c5a1206d23161f59892917b0b0c13b48bb83020614a028f3c917302349f148b781be089245ac18105564a3200ac015232522ce00a9304896f005425b48b1802a2ad2457c015115d1bb600a86ec915b005451f48ab802a4aea327c0150c9d1cc600a8730914b0054ba74107802a041a44fc0151af1227600a8e0e91370054a604899802a39f244bc0152071225600a935e89ef005427b47e5802a1f92449c0152bf5037600a80dc912300549c4488f802a4512446c01526a5222e00a91088d3f005434f4889802a509a443c0152881202e00a880a910700549cf4881802a4daa43fc015266121f600a902890f7005481d45f5802a17d243cc01520c921de00a8ff4889f005422740d5802a0352011c015004521d60a680a090bf0d5415f82788d970a8c36585da90230aacac947e98dba25f23f3d32d0fd91f3e00a805903de0a6484d91df0fc91f0e2a2828d0bf115f688296af0fda15f4bfe479da8b6106a2b7c12d0add1d2e2a189688e8b164c2dd41fb8b4e07ea3a1c3e1219e0b2239dd14704f51cde95b9286846f09ec1f082368cdf150c125866e8e3b092c958464b802a5554259921b22b91386018864a885f0054217842b08521534270895711791b1614d98868d8716844f346a98df62c3a34ac3ed05cd1a36013802b1cc919de0ab924e8cdf1704002837905cd198625780a08caf088c11081f10cde193232ac15b2315194e40887c28c8b168413e45d3846a42a22c2d2ad24ed15fe00994bc898f19ac8ee44638d82131a20ac70b0e22291a1e0c5950c222a6a1c9c10f23a2492a122c05308a64dc40019364847f00549a983de840b195c362412d802a08e411f8022823b28dc2c28a4081e32cb48548b78817f092c705405180a203c405f8e11052a0a7470a829b0e9e09fc8e740bf802a03c414e80511c2a0a54700829b0e9e23b470b85a7023a40a414d82950e9e3804016829d1c2a09fc70b8de326ca37cc09680970efa41143bb87f90efe20dcaea84ab0b4e150c1268c7b18ee0d9405f8fd90afa603c2e090952f2635c41e086f30c4e101437d8be0825b00546f185a7029a509c84a40bf88a6150c0168245049a022404b877f0eee20dc3db8fff0ff21f44096812b1fb216642cb800b017e02f40c7857d040a1d842e086571045047670b8dd1058657542d3829b052a1d3c14e8c7d039a440c16280b7002e003c00c805f04fa519c1c98aed07360e341cc832f01c603ac08e84811be6425424392030a0613e42898ad71ae101460e6829b053a0a5413f80511d0632cc2bf8e3f08c6174c3d782cf0cd64aac32384148ba70054741857f1c7e39bc2a18e7f2f6a441474287f50fda169c41b87f91fb2158c2be85c10ba607e49128e808ba7189c37d86008aff32cc8ae8ee7058639fcbda8e8488c70054028829b1ca20a7474182951cde150c13f84631cc206142bf8e7f2f6a441474287f50fda169c41b90030ff2528c7ec82ab0ac615f430185c10c4e07e4a138e808aff014c0468e830f5e0b3c21d8fb90cd6120474084af27de3a14ba98d7103f245e4371951888c70a5414e824308c513460a284f2899f12acaea4415802a12fc55a418b802a146422791a522521d72028c415052a0a74121818b053609fc2319733099e1ebc167843b090214ec239848709a23c440508eab19fa34041268245284a014c3bb896920060142268c4d109e63b2476d802d095e144ca3744f3a5de6082268cf471d763d64016805312d2025c7ae877d208a5d4cbc98d70899f133c016854309a213cc04b877b0fe21ddc80194b11db260847ab44f389a205149238f5689a3491c78f44cfa39e3e02243c487028a43a2243d0f10141118e01a816f13fe29a408d801700ba021407183fd08760e7cace81e50a4e115c6218644882b0a5414e824304fe3e14016841508c64ccc7da4463853a0a546b381cd05361ebc167843b255607d4576936e882b0a7414a824303163b740298f85005a09fc7e092d31f6a1ebc01c82cf08764aac231918906aa0e6420a8083019e2bca20acd67039a005c20a424180ba0902231d6db1db9062e13f915d05760b0c231818b0a7615142a187af1f69118e6a08f851f0e3b9c225d7b51f01062e8ae82ab00b260340e6818b087e359c807443f929a56e20c5c1cd1ade403a028c45300a24ef4804818b24b510568b79260848f09343c740f1849e0a54129827f053601943a784151a7e34ec12a8247004e024c3bb877b20061fe4876843f1d9254cca6993bd2012216c07883cf24b510feb4995331f0d105e23f9222882b093c12980650e9e009cae48f46872709f41c9827686630cc4268440b851e28021eac3eb23650f261e48fbb0c2a3f9a1e4c61b0c1a3ef2093c319237903de1a0885f042a0f2203dc02f266d006e9df90772c0d005643e801508ae006a00ac12701ee005403d887b11120f54393888b0cba2264189873a87ab))) (q (ReplayFast.packedGroup 6 0x169ca63915096e72514512849b092a29045938a1896df00b4ad94b6ba6a24c4a09ec13d1f8e052c799413d82ae04f25b4d2d72ae52c8eb6b8094961b05a42d84b0b850a0a2c739473f82fa1cfa576c61b05cd2ba62ca801a8cdf186c3374add86420c7c031888a9547186c551466f851219ba56dc5431d9d2b2e125854331391d5ea1187569537011454d4ab984d2113a33bc1572a7219da553c635313d2a962b28b5e9547150ca5a4a97821e1de22d9d0a90ba616ca076c10b01d9296e013950a93870614b0b49858516092ca1048af890611ec457490f947e4e6c26c48cb809e05541f58b7925491bae3758b1f0aaa4732389d21929790db635d890e8233232c08c42d38e260db416987290e2e315a169c36d0e262f843878bdc85a326141688ae905a50b464fb82d1138518162d082990bb10b1e163860494930a1c5d54a4585122bb239bc1490e6d281e0478b228e77223439d418b8966062a460c4511181121e04784868f9f224c3e749cd959657aa237c2f508dd1c9622687248d975f1436544c78cfe131a1f0c3e123b50a9e2ef82a68c7f010431f45c5809617124e5d6b72ac126f61438a9686670dc4199464f80ba193a310c08b0c4125b634095c6827345dc09c42d385a626f2487c15725b119d631986410dcd11c618d832b04c10c66585890f1641095e4b6847084130164059980d006e0c6419680f91156082494d409b806e0ca418b82570cea026c94d446f8d5a11bc32648eb8672088208ccb8514b501d608c80750cea400238fc61f2f090c0625d8b0c843b2124834822084230c04108821d17851c6638f87188e574804b8398110e522922393d05908291c96356953e8e2327dc4758a4286ff0dfc38887270e2a2922388ca410e22291238cc7250e562f8a363ca070d8e30f43938bd68d8f1c8438f871917a90dae55c8aa3154e0dac55244159a221054c0989f886af26741ab899a8b6b2dac5fb8b508b0f00bc86945838d8e448461e870b17a91606b838d1086ff27dc4fc870d13f904765b4811d0b0e160c51c4379939a16d41b5837913950dee0f78299044d0db63899097186e1c445e943698b020da42c38ada86d32b942c18adc866b0da45b7833517620db45dc437796e60dec5da837717ad0dee1bf837b175d2dce5b98b8f06f22dea1b4c3e706d22dba611c0c3008262cc075479d88ee1e72610c6851ae12d565aa8b20983f00ecacd4c1ba7b648449524b5596a61c2c5aa4c1980124a925cdc6bb17350fbe3bd90ed25d904ee35d813b07de0604bd1838493070a0c125829d1305305e94291b0982b423c1874c13ab064ffa607c14d095e35f2605d0031ffe555a604c4af279d301e01893cc980312bc5c047a38f4a1e8c3c9900328e52fd6003900497d300d454f4be7a69225825ecc24b24dd2f3632f869084030aac1004bc997923e0c1438f8c97930a3414185b0822b0104183816f022a521a5e2c157029a3ab231dc62f0c752f0e455832e91b715142fc46238c461b5c46d4bc1913a09725dfc4af029a51ba5dec8bd058645348818ff722d91cde22980530e6d22f62cd9103053a22f25ddc14d24412eb69149239300d03ee1518aef003a03ea5d5c1572a992e96c2581be97470fcc28a81c6974300b49b24b9fb0124ffc0504b9d849e5b3a39bc1850e6d2e6e28895f097334a540e146a38b36154c97388311b260a642eb85db0d46188c9634b878a2255d25c0c1532b792dc65b8877e96832d041258dba81e3097407847358d3a1cd437346538c3e0fb435d85110d0a1a54329872e96f31ea4925439384a605541f58392885b0d042164b718f8a58025b6c24f1f091a5630f869495234a5c2d84a8b808203a4bd889188b032a3c545858115212da64cc89950b02266a5b0c68516b7282c5a1d55f14812d06129874e967b0c4c18f82612e512cc62a9902e965b423c7a04b23861e05349494af585260a2c2d848a5829a0c3a3e6c8a50f992bbe183816f29112bb635c91e495b354dc7e34ad786ba4a14a9046cba5ce121423e93350aa61b2a565c15302a23f42561c16f11aa0c1c08d967c956b055c0a698a4955752142534aa18286511a54fc0c300451ed61b9832e8d93040453544b7890212dc36444b5896a54d21aac1ef1155042615187b481830c1c02081ef0b4e0a548f08ae12a8a19d41aa94b90e624984060889b020e042254dc1ef06b65214c508022952712bc7284a8db1124b7229fc6bd0a7e16e2541c25107e20b9a52ec5a72985296635d84a6947f12bcb4741d58532426c6c981d5269d004600894d8922f167c48b4a378d0e1a0c1144a239ad24a1250ec5a1143922f600c88bc943b0a74a984a018a1a1134304424d849a1a1c2c849ffa11e3c4a4f3c53b05f915462a893bc93af361479a495788ee3b6a4a6d153229924cea3881810a1524c64728f10925f1b04be7910c916b423c788452982e214a23ebc05320061fe405588b52779050624687d6817f094c05f40c981920502496c4af15e124ae2599129236d24a60158b22924b0aac14b91112286586c52e42f791060bda39dc88f0b4e1cea100c34f040124868ab8e008e9b1d34a15491d8956113a48dd1311e4506660cc8cce920b15044824919ad364f6248bc4bd089d245636081ce92272bbc7ef4911881a23c44f5490f85962e6a19bc2a3066d242e2d38fd2920f) (q (ReplayFast.packedGroup 6 0x11540458e111c2a15146c54c3f8a4e05c408d926903be0f9c0c0874b05660a0c30a946a8e971d2c726444ba8fe468461f862a880b14742028e05005e39c2202c51d0a4e177c934844b080a18aca1d4849a05a38022f1c84922f2039a21cc5e30871312e7c08c4b1f2d39c67008c4b1c113936bab8fb488973e3c816844a9c3f40b47a3474b80a60a443a54e0f8526025a6c1d07500a934460bd8d03096634426aac0290092092498f4d2b87d606140a391ef276123ce23c8de2915f12cc28c95d08b6f093c2db444b88963e12442d79918fa105a23cc8852ae50ba6024847880ab01546c14057897e21ea02ac6f500aa015c1748db51c7e043c129987d00dd1afe28b945088f35c4c94c42e9a05a547422a80570bbe10f46de85652ae612048da88010a3217249bb947f2aba1e3451587491a5627d215ac89b024504160d988f280af015c4488e3f1c8e327464d84b30a3217848d282b52f6a35540be88af0b55015e448947f0096177c31581050c16015a111c1ef22ea0ba41114057a05a015cab98e830a821fec2ca90eb0fde16e420d86b12e45041629284b3225210ec91582cf08f249fc37c81050a090a9e34282a680ab015444886be900b40b46de46bf8d7e20146efcd5f14c6558c7414d5fa05a39ba402cdbd1b76091c6e246bf9c7a391cab18db48d6b36ec7398e772e624132254c029095117beb72876b26b1015602a8e3f1c7a17bc4488e468bdf45a4b268e428bc311fc167424784961854142824700021782123c24b056618541428d5e80ab45a402b8891205a3a0c6588cad00aa39ba02bd02d1cfd01562a280310aca11442ca860d107e015cc3692d3224617bc3dd83d10456015412345698a321a5a258c28f0a8e165422a808b00a6410c70c87f50fda1afc35a883720061fe43e894d31fb2122c2b49363100a02bc0c284b08f074a64087878280e301c43c34db38c2649726d8d25d283655ca456c519244622b434b49ab9bee3db44d58f4a95d318445744d119a22488a082d0d5020a19626d7cdf11bf62ba46f948e791ce141a6d6ce7f14c639ca37ac6f51b5a3b048168f589b5b420c37a8d839c8a40b474046f58dea41d471d883ba05a398237ad0830a4e1bd441d902d193632746da95992f3200ac6d6483b839a38fc6598dbd2ae65e644008e6f0f1a20ec8048e7f05565e5c84d8e828deb05c437a8d829b5b38f441d8e429b0f15046c34d5f8bc20b840048d5f0f7d361e2ca8d87209936860b8818ba44611ec0c54d8b8b2a410c6c3c7f50fda20dc3e896ef09565bd24a5c24b0a8a252a2e2c4b328fe17148d048e791ce1412254c6850951360e0b8811b006a59540c5482b8a8a092c4158420856b3a545fa8e4280af20fcc3684510c1a15942ca85ef07a24b4c0298057056920fe2a0883e8953093c2a1806d095216426bec51909661964282819f21aa123c67d8b1926ed35e69c28fbc9ae70604ba14d6b9e46058c48d4c518b6231446b84d65a086106c23b8e749abf1ec45654d59806e07bc15d8ae10e61308e0b28c229aab38fc1448e409aa739c4a454d5180a63bc225bc17d096d352e51986f313b91cee0f782970e7535160c296c09a87204c3974d3f852e41aa44cc1ef113134f633588b09133226410f4c15829a305260ccd75132905ce0b9958a840730641014d3b895e5a8269bc155229134c60f78373052a593c0ff4d2b837621b2033c04700cd348e12995d89a433a2c1408e748cab47ac70e415b832e19540ad835f2d3934760a2830e9a37364c84d887b07b64c42076c249254a03b40374d1983de309cb10437b8532364c84d931306f62a041ed93d29a2f0a3cb714d1188f6341e24188b09a0b16c457a81511eb52ec65d8927c9a03010484d837b060a1f9267fc825029a3c92252c02b094933f60a190cb247d33ee0bb8fb099f306149b3939699ef28fc46b4cf5ae6616c266ec47325cd33660aa814f0141335e82b85b09267011484d8553053207bc4e48222888f12bc0448595088e1e54b3c883d0ff615949f784310bde001c24486ef1265320691b87932c7a4ffa355c6ab1901333e32092ae997707d413b491591721fea42ec6b71229101e42e8406996f1a147364cb58526315a657c69f124e4264a7c4677852619da655c2432dd9167697385530b3932a6023890e99031ab42274c23860e308a3e3c611243e0acc41c87c723d531fe3608c7b8a8e4efcb5487f5088a523a1e9c3d307ae570263cc4bf2be531de125854322d5316e0698022925f055c14380950efe1df441b9045125d315e88684450ced24be0ab96952c6224ba629c0372c6601f2628c6b90d763eea3afc4770a22136c3af882089db0a1c14584a6819b11942764011819a0042626d1f91dc9312e14592f30125311683b969498834d0456780e4987f1d1cabe4c2b850e486404a4c278b420a749a84c25a0c256025fbc8132f752fd615990d697c74184424906920b2535a36dc35b0db618bc37146db83de0a54bea835b0dc618d431986da97c3150c95a4bd58d6e1ae47724bd3a97222fa5e1c4ab111d2ee6374835d0dc52ed625d848e976310142d84baf88020fec1974bab829a43640018bf4970b148c5c24529896614a25c7c4772dfd243e36084af11721f443fd8817121d2e1620280ac8bf315042fc4b7b805e2142056c11b01591f5e22987d696f3) (ReplayFast.packedGroup 6 0x6046b591570c1a309c9d5908701ae450a324c40105aa248c3c1864911af5e647c14649821e1154c0288d70a26043c22a815518fe060447a86491ad510063c18cfd008a043c22a82d5014a0154c02851300ca03cc74184011ca133f616a8dde924702943c6c4c51b050b56079802705aa33f43c689231ead1e3604780a5015a4bd404780a5015a009c07989231eb654ccaa887fb048648dcb108a3885ab03cc22a82d50f1a36c47ab478d811e029405680650bbe24cc04780a5015a009c07989230f1a3d6a16ac02708aa043c9c8935905aa4fec3b682b3030a48dc7d98f21097e5e947dd8963147247247c14e0587e6361a45ac8b508b936c61598077802601da6c3c10f0a2653526afc17d0315348e047815307fd33f6013987d26b133e604a8cb79ffa56e2436c02d2ae65c2c9ff478d804e1154045979b2a661594aa884ab10021e84121878d02865884436938f2411130626084c32a6a503a474d3db0fda400c3e884ab095e02849d394028c931b040aa851300524d643b6914f11d2192426d4caba4fe48aa196c32d0636048a200c60d184e4eac0f78401153d31fe9b3886c98ef052467c4c27928a24ec22b893e97e7151cb784beb8a3e073a057cfff032a02ba2f2c5410bc92f8ebbf8a3e977b22e43c293f0973b557c5f84b8faae61fec3f794b096d7115404585950d822e3a561c5a1274903ce84180f28be7487c3608f5e87f30acc2ca86110be616f48ad82e307f2438c1e34901aa6a0884480948c951b1684441887d0b051d8e2ca8762942b305404a421b821632aa079c0f30366029410d8a1481e702940d9908301e528de0478cfc81db00a407646db90621b6a415c0311055252e018894a9133019469146eb850a31da339c0450dd5195e016910e8c6f010444c415bb002056a147c28f18fd18c601b8be28bc741842f1458385325d7a270c6251779112e31b86308277055409d442f8ce628da108c2f304210f86b1f8656872f224c1f04247808a10ba104c3210411087e30a84e081e740b405682470436112cb9680370bbe14848478f1f095e4f9c7028fb50b262c4c42588831ae22f8c0f782991b26426cc30851126a25d7c10f839701e6160a225c1cd048e086c0568ac31519101608d8171080a112a561c02f006e177c0f78da12ae61fec3f794b1083e3eec29d82990b422daa546c1cd1b423eca123d02d048d200ea42952e848f086c1238a14899311dc2a08802848f086c056805508aa022c73f84772ae61fec3c987ef0992106c20e8e830a76000c8478ac31ca24a44546421b815a086c1234a93a39216c251ccaf52259086e2ef983d1266086a514cf2330123eea10dd08f0a3a60f4290804515ba40b444180450bbe086c915842908b214ec2a6955d098e182c514421b9106011422a85df2ae62004043878d1472009c42b955110b64ef4155824302160604b1096971396288c211927f018a12ec074850904363fdc8bb4a2394462df251cce151c26378c223c60d088d28a65f58db10aca61924a0ca39128228a244dc69f0dc518c631786350c6212145f645c5a2f241645be44019136018a1e0ca6b020203a2123c0ad0bbe091c5f28932848f0154847983d0802091c2b293e707822a4a200d02d1d05091e5fa8dbc81b73dcc50b8f58815b091c056840101b6361c2e24b6980265b32364cf6b26723d622e2cf4d2e5a3d2a06dc401015a036c36497990b8922d6c0e845a8d93036c6f88ea71e8d036e364988d059e1ebc3358d1f039a60ec1e2844f01b612ac3a5d3e71eb51b263d7853b0876116c22e851f0c1636c43428f52880302b402a8e5f0802399423b803116d1100672f84012f3236e22f3c565253d100621d87af08b6117429d851f0c1632dc6d840ada05a179c12381cd015a1004364874b211e22d4a8393071bc522d67088b9d1e3d20166c28de28e973ecc9838e128d933e0c7c08589904a053445a44019cde39fc4948dbc815b14844028bf31abe1d2c4258629023600d484780ad045e05bc2c4422f8bc61b2407240ad823600d484785df2e5e16240b780ad03be10041fd819f065e4a6c1178c268b134a442c4474b8e962fca6afd7571f652fce7c1972d1f01201673797571cfd109e22c8bf30d3e430c3718667084d179ec1e8ed7100a357c2f39799311a00b4c1e97a5097e378cc048849ade61dda2f3d83d1092009c491908f0bce3c426afcd5f2f326234c1e88ed1c29357ec1e852108aa212401389231f0a423c30684471e2120166af9799307a201276bc24700aa3b5cbcc988d1c253b5e7c18e071d4f009c4914e8d91da3eea5b4cb690839162601695730aca1fec3ff92370ece533404b8589039d3a1e88596f08a9f153c24291b09cfb1a14aaf4a658aca2fac5fe849b14c939c652095a3148528aec0c8a2a9c9b435c71645e788aa022c257814d30121e843bb90030fa2179c42b4e1f89b24e6c26b4201af9620ca057d0031ffe02bc100812a9c0b115404593bb2ae5362e3608c4b977601a22c4c6130d0a1622531cf4b14c63d5a123c4c50dea091c6258e1f1b0f5d5c8168f56989745a42e28027124630febcc8f468b8b40b46f94247898a1bd40b8851d048e22442e28a63260e23b47da45c5804e11540458c4b1b0e248c7c24247848e05c4202c527096644a42e242478a3a05c42028c3f1b164ce41238e269b17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40b4147907501560a3c09f80771c2a49547dd84b182d6058c791413f851e023c052878d051e02ac03b813f08ee384c92a81790b62459c6ae8d61015612c47c1413f851e04fcaaa925504fe05e42d885bd09fa459c7c144fd851e02acaaa827f0b6213f42dec5950a261b04bca881f106e596c2de8d710c16457a09fc28f0076165403b84551c26144c94e8de30147058c06184bf014604fc136844e89fb35846ae84b0851f0a3c0e684fd0286062a27ec28f014a131402a80ab2eb2511a147c6490156106422a80a50c9e0154741851308ee165494e8e51097e13f4737828f02aa335a27ec455014a01542ca929d1ca212fc61185b10d825e5440f8817106e165465981cd035607bc5f4926109fa5a348ef428f851e335a327c0f30c7e3eec327815119ea121a327d3570155192603b8dbd18fa18fc70986490802378a324d885015518fe9c280aa8c43549c25345bf922e16844e58583878a609cb3740aba05a02aa205d1b50f5e3932100c04323920a54b10948506b62cf422484710a9a49fc87e9285018a18fa055c0ab0402573c03b89e511e508060558201081641d47d9440b80ee102c70984e78f5e0b3c21d847d21025e2c042805b0ba629b4532440b811e02946c14201815601dc22a8513040238447da92550b2a058c0bc8f1f17c616c2100c40b040211e6aaa87af059e10ec10a90810109102e262820124aa1ebc167843b02c605e484080e101a616c4042864f1f72426412e9343062a47f41bc42018a2601dc22a8e150b2a5e3c6f19279102e33da055c0ab0402102c03b84e71c264bd423c44e7839a45a46b1831088f3073403b8e131c0223cc0b38884840302ac0e68077040232cc73f83111b79080605585df014a080421cc5a1053207bc9a88f691519080622a82011f0200b49ff87770b42400c7ff884d10fa3c7a100c20112060ba60e68311048a340a100c07710da3802055c077014a02ac02a820105d2102e6ad8fb3080211e478f42e980ee0ba470a91691f750ba60e680f305d2102c8b487af059e358c243853b0a9a33e4942835b15e9102e03b88f285d3472457a85b102a2212404a4201839a08047c08fb3005a0a949b28f1e854b059c0c5420185d21dd47468f828157144c0e6807708aa02ac7418cb31cfe36f42ca87af059e11cc23e929d1ca212fc69e40ab80ee02ac10082a50816112c0e68595314e378c68187af059e18342a6847d221a139a100c513015608047da91c915ea16c498d8799196908060e680770896080470a8d670f5e0b3c2a6847d11061932100c5950c1a472488685b08157144c03b820105d202ac15242e9887638544768e008403080417442a59f6a0a9478f42e985d2102e1228f2285d31654c5388ed1e210a962ca98a68403144c10080ab9f6a014c7c094250eee1fe480186571ae200b40a98455200a060425f851f211a02ac28385b1091210e465a420182a60734021842b085214ec335847d097e22c482b8d6702d3452c2d84077854a01dc100816901e60294174808f0dea4f6c3f687f72006021c024845501560aac84d903d1e8d0ba615280f300ee080417488911eb10ba607982a500ee398405280ad02d21314412848702ae2a4a152c16900924cec3b687ef246e00ac22a810f27f606140c0982b05d20804052840b00aa2794152440b8ef2511c17e886f04fe050c0a8853b08e616c49c691311e410806100840b00ef05a40798455014a0accb3680770de9102e100816901e6115404580a51eb61654205808f11d21bd2205c16901e6080405280ad1cc20b547988f5888034dec0b3971085ab131441296cd090e4724682420182d2012499d876d0fde48dc0158455021e4fec0c28181010e60ac17480f304025014152c16905d260ac0158455021e4fec0c281cd1a223c82100c02b014a0154a23912d028609fc682891b2196410c498862082d30a94079816904020b54732881b08024d340b189170b05100607981690402298a152c0f302d208047ab92990f0a43ac16a8e65014a1bd40328f6d1356487c1508f60840340b4152816901e60804bcc907d1e8d080607981691eb608047a38595054a029416a86f5009211540459623054216c40508cd9121d08060b482a50a86029416a86f50b2a01241fb85b108161b0410085be854b05a416a80f3107505a622a810f0802307c0b492990f1245543248783269a0a9447a810f300a23fc46b47838c9205a494c878922aa043c6aa8c1f08020b544918f9511fe206c7c5464982d24a643c587c5183e10043e386490f8e05a494c878b0f8a0acc60f8401021e1154c0282a12c461e0a3e3c169021e355460f840105aa11547cb89231f2a1f1cc0288e082d305a460fc401021e0b5405280551b5a39fc94c87870f1243b48aa806f11fe090cb108e8891eb206c60f817b1f8e34ac79948d79036307c794464985660a848cb86488f073ca4c1a8f348c933f6cc1a8fc682d3100408782d508aa248c7d9851318ee3c7c0b485b102aa610463f44018f06100403285df014a24cc200864905aa248c46b810f08aa60142898049103616c40aa8c7f030223d481e877122aa492c4788629039a27942d088c71a06609a324c783021e115416a80a500aa6014728890308031004324878319fa41d48ab816308f23c8267ec10f08aa6014289806501e60a842d8815518fe) (q (ReplayFast.packedGroup 6 0x40cc1b8857d2dc517967dd804926761db43f790430c9e3e0a258c0db014618fc32b85e5096249522f2c51324aa050c0bc85e50b61195e051982b01b618fc70a982b0a2605ac6f1816312423b84586463f9d023a0c289847702d6394448287f3208a5e542d8890b1d0205ac7288513097e3a0c7378ee119ad028e06d807701463ef47408fb30c7e4954167843b3106480c44194b318424f14601817918a118fe05180db1d0201dc7de864f08a6384c7c19095111a00a45bb81851e41028e03b863f0146195c7db8fb52aaa49549018d7126921adc0bc864f0dd223c47c084110a862f6a32bd55524aa1ebc167843b02f211f406c978b010a016c5368a611106147c493934911e231445e845b7a2164eba051c63f014601dc7db8e111f6a193c7c0841104be16da254c6190951028e01f851300ee195c70b810f1f8a028c7924657a4065644478840d18a24912327c2a10e75192634f86728c7f036c7418e7f00ee3a1428992031ae2622c30c8b608b4b16942d19285239917be9b393bc8b7b1adc3428c030d3e430a27ec89b18a9102e36086b717d5036e06d84fd1f76102c7988fb48817036c27e8fbb22d2036c27e8fbb0816385227ec0db00ee3f04122888d1e45132624085aa8817009c2f7413f9bd64e4479d40db81b63cc40179365027e102c9c28f21239e242c57a440ba4ce4e147c1413f80ee35e206dc13f081613240e680db1ab61344c2a80c115e9036e20580db1e3d132609f80db08163c7c47c845584760914712440b827e036c2058455059e1ebc0e69169099215341228d6307f113261228ba11f05115668182cf08e61ebc33581cd22d211f47908487233a144c22784ab097a53f493f82911e21102e09f917d0816051412282371c2511060a2810f004e5c246a2440b81b6378c9c88f20856713dc587413f81b601dc7db813f059e1ebc0e6807708fa0acc6b7888324fd0ace09f9169059e11cc03b8f25090e3ef47c38513095e110209fc13f09020acc14985ab0b610ace03b8a9709a237b209fc0771e4a385c09f8fbc854b3cf4717823b828a08de01391e9012104fe08785130f2103ce85a809481b7036c09f82370476356c07980c30a2647242d88af50cee4c6c255877f0eee1df43f1900322aa04ec6b8851f0df65c94284423b839a1ebc167843b22d2112c23e823b0a9a14ec0e680c30a26054c8a585b12c12059456b855b0cfa2a1c0398876846f04fc06d81cd046e0acc1528fb285673e0428981530822150c8a585b102ca257211bc1cd059e45a4242847d046e08ee6b18880846f0b3c24287af0a7610ec01a80c30a26054c8a585b102ca45bc2c28bc10d2214bc543413f81b601dc09f8fb7039a1ebc8b4853b0a9a35bc7de8ad70a26054c0b4413f81b601dc09f8f99284a1ddc80182370fc23f7211bcf990a26054c208854312ba452c0b28fca827f01dc3d782cf22d214ec2398f871f7a0a44289815322962e0447285b081e710047d940db911a01dc70b81cd054a4e447de40ad82a610a422c8473275e5e545f540aba08e4c6a03dc9632472228a03bc0ab014a04fc37a808f015a177c21c80ab014a04fc37a807701e6036c11b82b3002601ec5fa8f6c846f03cc05580a5027e1bd403b80db1eb62e3c7ab40db846e1ebc8b4853b01b508de6f98dfb0566285c29d840a827f08dc01d9021046e04fc05580f3047611dc22a92552a4e050c0b19167014212bc2648ae916d63d22264c0ab01e604fc10f8f4e88ab08ec23b8237027e02ac03b80f31bf618446d791570542050c0b18df50cc22daa11dc237027e02ac03b80f308aa022c11d92552a4e058c05084af09923db4b398f608993139c11b423b856611540458c6f18e237ec6fb83f71bea487c4179003100e1d8c2b1823b0593213c050423b87ee00ec0b180c31faa4c8c8159285008e2bcc6b442378156029405685df087202ac05280ad027e03cc22a808b047608dc05084af2a0e39a42ca84c8846f07bc02091c9153e011c11b8e691cc6303490f423b81e602ac09f80a5015a01dc11d80a1059236e47328ca7194a1ebc167854d07f3220c94242c9802605349798094847703cc055813f014a02b40f7804100ee472454f8047046e39a46dc8e651cc61ebc0108974846f1314009902b0f0a1e2c91b90eb0f8a210c04a815707f25d5209fc0ab00ee03cc6f98035027e08dc8108f5a846f02ac079813f00ee37cc92a8163014212bc0bc85b102861154045859516d63d5c21d8ca92f1504fe07980ab1cc2029405680771be6177c21c8f5b027e028425780f3015602942ef84390e9504fe0f791c917d22bd42d880472da23d5c4ba87ae815704fcc12902d015506562d0829d06b2287411b82ee815f4e848e540ab827e02ac0528649059201540ca823b039a04fc05580f308aa0a746af85a11e42121c0c294e50eee113c25580ae847700d420c80c302ca45bc0b280c3039a0a74a91835920ae28741778d6304761b946204195814a0b2402a84fd015604fc2d88151288e1ddc7ff900308aa16844488f21089e06149f884ab03290b2605584770a2604fc22a84fd059218fc7288149030a12bcb078817053a02ba164c0ab08ee144c09f82c902d6394227ec057027d0b262d8815528ca4b6c3be853b208a136c46486b11ae218a4acf428f8a3e10320d5c0c303560b2419488ee827f) (ReplayFast.packedGroup 6 0x76e01a836500ee33246638ea11cb60594257845300a61cdc9de8ea50aa22ef41a786f30f0a147c05d85931466453c8c482790df2076c942855e83b7396c9ca8e96836306c40a481531cb506c6a0c8e9c814f5ccc1168071001601dc05281b129c25694053851301b73a7471782f7152d029e03b81db014e3d0472d80db1bd9076e10983d683635ccc1168071001601dc08b81b101b20b3c1f2866d014e144c7f38e9d05ee473c7ee40a7830a050c08589770bde147c1f3838f074a081c0ed80a712de25ac4bf83bf07b21a641758455130119b679e8e5b270a3cda2f7c97712e2147c1f98ea51e8a1e447f543e5822e06c40a1810b045a01c4005807703020f9428984ff9d3a0bdc59143e5830217ba0d8d733045a01c400580770362084c79e851307ad084e0c282131292052474e43d79e823cf472d81532d92256c28f8f4483635ccc116836500e2002c03b80a503620efc1f283d707ba13fc28b85131d3a3cf40a289670de6254227fc4ff07e6352c28f8ea51e8a09147f544ff93b227f434d886a88ab1f7c37b43d382a603ca1bccfe71d3a43447ee42f79fce0a2c74e422d80e205f42d5856908f61b64259851911ce12c499490d48233473c79b40718016029403882f706f207b4206851f0df6189c11683d322e6102418b8339068a1d5408c8883163d04668cc8a8b16ea0aa408c437991fa13fa17bc00b00e20bdc9018455111a1e2444186e9118a043c032907f1272035ca7091fd06f2129c0e785170c3a48b217bc0710016029435a888d03da0bdc929866d118a1d2c26789f124a619b437489fb31161e1c34289f88e9710ec48841ed881a049c56286fb0a3e07b217bc6b50e9601c400582f70f051e2e2058a588f1305ec4564783918a41d4267878313e11e1e71a840b1c611e0e8e387638c36187c71a42f78076189c28f82f702f62edc47d474b80e2002c92a817b24061ba4462840d13f61d2c22d89f10a2e144c4898fe90a8227cc39d83fc8e9701c4901891108ae169c27b93168d6b01c422a92030819115647c8071001619b446284548cdb189c28f82f689ff10345629140899f145c2898e3088ab2234220c17f247e254a1d1c453300908de360815503fb11dc63d413f95ea0a246df4071ab22002c03884c50a2608dc0fe815324060e8c446813f030a1104640866d1c690e8eb649733272209146f741fd801608dc0fe80710a26480cc4584551b8a3a8c08782530d0a187c1d18a0a88ab002c11b81fd00e2480c44684550092133c1f984ff24961eac40986852cd113fe08784c5029208042548e4e899f043c2898fc51cb911566db8dc9030a05921d1cc272756421cabd899883fb08dc03881fd098a5ccc9c284552722379a0fec00b046e01c42d384ff0a26131421e8a030a3e133c1f986b70c3a27ac5068a0907460e441d390af139e47844d38a0503fa1ad2375d6eb04f513fe74a982b1b89133e6e4982b1d3108ee4ad845712c108de0388513001608dc16784730476054c44684cf048a13fa336c7a5174513fe16784731a1a343caea80c109563c5c14194fc899f0a2c2678b80847708dc1678473087601c4005888d047639640c28149095e114c3d18ba32ea63a8a11dc5132ea608ecb079375102d08ee64f8ca11cba186c06083f30d6e1bac727423780e2002c11d973309fe091411b44ff82a62094b6484ff0c4e091479c44ff82a6169c14585eb01290d762d391e105ea030211dc07100165ccc289836500ee08ec72a8e95030a059430d87371d321bcc31386fb0a3e30ea11dc16b193e39646508541120a169c06087f50fda393c41b932d050a4ad43138e5c846f4e1479a4165829247fc40c8ba280e3002c0b28237111a01c41ae8e2d04763cea1aec28b152e13446f440719b86395c087825300e24e6211bc4c9046d059611b800b22d205941ae8e9b1b3e367479d84cb30421e1491b80c113423e74016809686bb002c11b8165059e10ec8b4835d2ea645e43a588cc86bb10ec8b48e57197e32f4c10878b0f8a5d4c74f83f30c3a03044d0866d1ce90596167847d0f5e19ac21d916901860594be3916f0d220d740b280c308b611742878627218644bc44090c109fe369a11bc00b0ec61dd43c187871c5a3a6c26582368f0f1e1c3c486e1005e1dec87694ed26ca37a23c4cdc3005653b4813876d2ca639d23c1c7831c5a3a6c7ed933900923e74bdc92de8f071e0c3c3ce9301b638923c1d5d71b8600aca7690270eda39d43f793a92a411dd621e951c8ec71d8c47c8e9b1fb600bc9b297331e751d8e00588f92e661dd41458763001623e4b9995d70eeb3a4c72b8cbf197a60843c287ef2086030473a476389a23cca3a5c28b09a11bd60878fc48dbf453c36089071f1119de0c284af1386114c3d146738c361baa330d8210f0e1e243fe91551732585a32cc9a5135a2b244db42258186010c56b83072c1215340f8889f0449195e3d481c28c7f28fc40c89c28bcb00d408f834900f913fe20a84ff123d07ee31381fa8afb145c91644b18a3212cc8d5865886e30facb4040db85162a5a005c00b20ea036c005807711f23a12051c17d004a1b7c2b4400b81b601dc051800b1f7a3a148f6816b1e49002e05180db0c7e12c42f28e1324aa55540a191ed2b223c840c291670b623eec2a0827f1f06410c44787ed09563ffc09581290016))) (q (ReplayFast.packedGroup 6 0xbc4858b9e84272bd490a85b0840f3d647338f730026473a0e1d5c5014106ae7ac8df90afe012409641858d6e39b20b5c4af001606140a6816b1bee3dc401389c482d75a9c23b8dff0a2221840b541859cca36e473684770d1a1444a8784af02d7225405041478d6e18642dc413b90ca04b6129930a81e341d403b800b11f239ac0788dfd00923d741299515223d03c603b800b11f234cc69a80f10bc23dba078c077001623e47988e6a815b52543bc97350eed029e342861f1481015e6fb8dfb2bae37ca005c0770016015c078816b015a029c09d881b030a04b428986f51036153c03b8c8d192216fa096c81b00ee3ef47e881470259061679e8ded1e5e0e4c792413b80ae03c405680a7030a06ac122813a835701dc79e93911bd9061603b8e5b1b8e081c74e40ad82d6010c0059021035605ac005854f01e2015c03b81b10f5e10ec5f282cf08e611f4a8481c3030a084c05682e9190212bc3d28b8117460a0c7d3421380ee332466383108387344c68a8af8835745a40b5c0f100ae002c10980a70386206c0d5807702d638a47ee8207821e0e8a0b5c20702d6061403b8e2f1fa2043ca76814707d6195a109c00b2b9e070a103c0771e4a05ac7de41f38b4224720e1c05701e201dc05381c31e6e3a5c1228fdc838701dc0d881c3005e20949b28f3c838701dc72d816b1d3906e60e1817e81e3002cc14800b0372480c0f986250b3603c415985d483e7002cc14800b03e60a7481741f3801618942cd82b283b7166c0e5c4f9089d070e312859b205e0ec42ea41b9aaee002a0d5c0771e7a3cdcc158dec827701dc15241198cca14bc2ae41178a0229aa079c9a3205d03c633a84f72c3d036e2cd86250baa1d6c3aa8345179902b66d18da50621029e448800a80af015c005407186260c7c3ed80f0801701dc0058071014e02b406d8117023204ec0d5851301e63d0437a8e3281e705542898077051218fc6f6982b11fe03cc79b41ab87d601dc7178f3d1176043c0a381c30f4e0596876923a8277002c03880a7015a036c08b811900ee49540a1812d0a2604ec33b8f408277144caaa827f0c7e04ec21d9883303a117209dc0771e6e08dc8f8412d87d601dc79e88bb0cc1046603b8fd11e5e129c0c281650a2601dc22980530e6e2ef43798beb0b2628cc4bb8503089d045e8f680ac81e71b7c3d240dba0ea02b60538071001602b408b80f3025a48fc0bf80db0356144c1f5895b051e1102079c117014e01c400580f30231045e00580ad014e01c403b812d027606ac1f581171fce361c7194117801601c405380ad025a04ec0d583eb00ee13b408b8513152e38ba08bc9cd012a1df48aa877f0fc6072caff810f0302045c71741ab80ee3f449c88e208277002c05680a700e201dc7508e9d1b8e3a3c28986c1021e60ac47f83eb0512055432c96131d2e1e9415484731f1214ec5be412d801602b4053807101e613b409681512eb20252096c4ed00ee2a5c71040f3801602b4053807100ee3a846e38e8f021e0fac144947f0c16094c8dd923a815b029c038800b00ee02b4079811909da04b409d8fe71e82144c0c28c810f4a270a09dc00b00ee01c405380ad01e60464276812d247e02543be91550276144c103413b80ee270c79e86c122965edc29d87af1e6d04b67e88f2f0a2612bc5a38b8103b63f2a08cc0771d423a7472d8e8f0a2618fa079c0ad014e01c4005807722d203cc276812d02a204642798f40823305441f5813b023206e4591411982a202543be915500ee270c08c413b812a1df48aa80770386061408c412d89da01dc25391cf1f9503ce8b484b300ee3a8472d8e8f1d2e06140a38289089e164c82793df105e00040018c0a815b029c038800b00ee03cc25f8167006a030c09684ed139a02b47f38dab094e144c98d83eb0efe1df43f191550276466c7f681810a3e5704283834f06c20e141c186b105f603a4232805b17d207cc0f7826b03ea3e8c1bb84c726865dda056c077025a13b401a80950efe1df441b87e3208a02b41f581ab03022c8a0d5c0c3006a12fc03b95c122560bd41a78a45070a0e0c36082fb1fd603a41b0851f08e6141c232805b17d207bc0fa8f9f250a0de2056c0771fa2144c9c28fcb0f5e10ec056887d0a76182c3a2412d9d423a7474785130d820a240aa81ab025a136a0d5c15507d6207c41087e30f5a0e146b9954a822f1b04b2e8c7881e7029c038800b00ee042c08b84c50a2603cc75084a72eaa13b41ea931a81e7030c28984c5021606ac27689cd26365b24079877d0302455489781cb01b20fac1678fcb17d611dc50941ab8a263a3c0aa8371025b11cc23b82cf1d2d045e08580a700e2002c03b80a5006a030c08b811f02ce368c74e8da505ee3f444e683eb012a1df48aa81c3030206acae0835f065e07cc44e812d0481059e0b397c70315029eac880a683b711cc16740a7814e01c411697330016076c06d8213048a144c03b8f411bda5b240878f450a3e24fa109c51300ee3a8472d8dc7030a043c0b28213127d036e03b80da83b75ccc1168071001601dc103851300ee002c038822d2e66081c0d881db05d609147a096c9104a3d1479b851f31050bae03b8ea11cb606144bb81650427147c75242079d3a0bdc2688f3c83b7029c038822d2e6601dc0d8800b014a06043a184ff03b609147a0828b1645) (q (ReplayFast.packedGroup 6 0x2c05282070092084c12f823f1ee63d6c7a7884108a60ecc01492a516ee1dcc3b581810f8a400c3fc932d201210d4a69860b0c4e0aac2b1848905ce3dec50084f70a22539c14d8afc847f029402b80710276575410982070092002c2d380f108a608fc12282530c3609342a18285254a564c809876d0ed60aac0f390eb265a09dc95a96950c4e5dc2126c207048a186c129800b01e201c409d85a7014a015caea8213047e097c1268f530d6e41ac845899901de2672126c6271131091600580f100e204ec2d38207014a015caea8213047e097c7a3824f1e8e150c84595910b6232bc3608b5d240635c482c868516cd08fe2298049212a3d347ac80290a860a1430d91d92026564c3b6877303ce0aac87587b10f8a09dc337829b1ec5084e2d3803f15ba0a5c8bf81ef23c6455c15e86ad026a1c941ca9143044e1124238854d0aaa49fc031846f08ce11ac12b4207801601c402b95d5095604ec0788df91bf637cc22980530c36193c6f88543211656440a182131be9081662a81b5aabe300a09dc071001604ec7348dfb1eb605ae00992fa8277002c09d816b00f6070c7a3800b00e204ec0e1804900ae575425580f10356114c1008a390b621ddc3be81570d8206d20e1c02710ca094c1f741abab9a3d620b5c13b0016015caea84ab0b4e022c651845302d6397c014824f0a864d745bb876d0ee61dac3ea876720061fe499685970b324024a2584350c160f3c245848d0ace10bc2c8416b801603c403880571cc205ac01082011cc505ae0058e610c3604ec129845301e2399c02480572b260aac45f8e63082619243298a430c4e39b209dc00b00e2169c0788df91b7204ec6f882910a8650943bf8777106e4cb430586270b821adc6ff413b80e2002c6388c6f1b7203c46fc80572baa12ac2d38df30026220c44683c524062ffc5f68b871bfd01c602b843b0b4e575409d862517ca01c43129491059e119c21d87af2fe21a9c587413b81e2015c16787af2baa12ac2d38473087600e4005813b24aa5554a9398832102220cba984f7028613ac22e85b304fe02149e2860904860aac0e1860b0a1e06ac0b584db15e2207c7bd87c529ce0b7a0e1cf731ec63ddc8fa9518827709140788057059e1ebc33595d50956169c239853b0876002c7dc85590a6614bc102824d0276004c103860b0c4e4164861826b049606fc88a877f0eee0aac3b387f904fa18242c894d3047e125c0e1426b9e9e17dc7a9413b8016015c3d7853b0b4e03c4167866b048a15642978205049a014c229843b1cd2397c30d8285049609ac313813a84d72044301424d801603c402b87af0a76091410285a7087639847ad8f47049a189c0b5424d8bd65092102ce671ee63d647a680130c36092ca1293450efe166441b87c50f6e1d9c2e0866f000a09342c886850409091602b82cf0f5e19ac2a6800b0876081c025862720b2282c46f86851a71081e2d382b308b106ae3c5840b1ef505ae82c8f5b0b7a35c209dd0591cd216f473640578016015c0d58df701e204ec0b5864f1e963d5c1248625118e0a7ca14888f1a4a349c2d3825f02325da430093c30a0213dc50f8b4882d704ec0058057035637dc02480f11ed639947ab816b00264c347a5413b8016015c7b681ab1bee04ec7328f5704a6193c208825f183104ee00581ab00ae37dc024813b1ead06ae00580570356573c732800b00ae06ac69282071e963d5c31285a7045b17ac0df41ab8016015c7ab80f11ed63db430d81ab24aa549c447814322ce3d842558d7508a6014c109c6c12d2a20bc41a81b58ff2411470f41ab80ae002c7b68f570c3603c47b585a71cca004c0d58f4b1aea06fc88a877f055620dc95a91871ee106ae00580571eae39940098f6d0c3603c47b585a703561dfc3be8813208a06d43138f710a2250cc34297930e5e02847e988e2836b002c02b80f11ed639947ab801312f606ae693809502ae0d747b0405780ae18940d588c7053e50a4358853b2aaa223c25580f1001606d423b841b0fe64114269850f087a4b2a0dacdf90ca23d620d5c057042603c400581ab08ee05ac0da8b11048236e20b5c0a5111e169c312949100160a640f786052faa130436186b1014213d40b541ab8356399a109c21308ee015c31285a701e2002c052822d036a090472f87e7220909060058b68836b18942d38e611e8e21bc3f987f7208a1e04a6685b1053a40bc43f81b5090d08b614c97d5040d084e02b80f10016399c00580f11a52081c3648f4c840f169c312949106ba54ba02bc057111e084c2d380f10016081c23b822d04be10446bb841b0fea20dc1208b111bf637c41428aa3256a189c6ff42419be624a47a3422d852e478c8ab813505421c92103cf591bf2271c7b94057842603c4005820708ee015c5888e61045a4c1c7a3405780ae36e2116c00b05aa3982109c00b04264954a93888f0286459c2558d7701e2002c11684770f3a106c3f9904509aa143c28890f51ef647d40e7422d81e2002c7ac8f731ec63d3430d8d17240647d2109c5a701e2002c1038477042608b42a089050c361fd43fb88370f6e1e04b4a857f1cc6090472f8411050a407c41592b503ce158c73685390c4e1becb0f4241994e0d72116c00b1cd20eccb664213801603c410384771cc23d6c43785410fee1e04109822d1e8e4b84b998486845b) (ReplayFast.packedGroup 6 0x86c08380f11c4a08fc7d9410780161484028920330e6041c0ae8fe3287608b47ed41078016480c10d8051049a012c0f1827f30aa2bd4145803703de2b841ad913d1ab652e4c3082bd0e62041c82e41e380a2086c0058521240603c412681e30b4e61cc12b826b0eee400c3eb93bd0bfa0604847811b03be05bcb45426b837e025455a814d00e227fa12bc00b0a4235c434282570eee1df43fc904529a65e4c24494611e3d095e35b85110016423c78f814d095e5e4c04b881f102e000c4098fff0ff204a439694d303021bbc244905c83c7002c90185211f663f7c34285a704ae1ddc3fc94770fae534c281811b2af249d40f14257851636240df80951f2a0d74847813c849b212c005423f92f62192116c5111459086e02888f91d26002c2908e7f0436370421e825303f63a642888685165641a45f8421b9d2a3a4c29092031d32144435b868504363a54739984f0822092c5a590691859086e3188c3d00e21ba209dcb4f20d230da056ca312b4628ba028c00b00a20124116813b015a3cc411f8253043502b6028822d015a04ea11fc2570eda423c9528f172a0e3e7210dc21b0fee00ac024806b1fde1db40a19237049a44b209dc00b0a420144116823f1e6204ea11fc00b24ce0a94135823f051d0a960e68da0851f16247c140ad80560a2c056951a84d71fdc8264257a46e1fbc89693db1341086e3c08aa10435093613f90cb09d9086e0158781010e44b4976885b04fe086c276423f805601243c08087225a28e403581ef04fe0c22116c051045a012447c89c71d3611dc96f422d9d06002c2908051022e3a0423b93db0fda1fcc3fc904529a61224a308e51095e09146b88627257d045e0058521005612cca3b87ed2ec1031e35886c1176101460638051022e08b470493391c2908b608b80c700a2499caeb8e00822f031c02885a71112370c06380511b8a36ec23b93bf0fea20dc2a384111b7a097c14292b51546189c6e44051822e0144078800b045a148490193391f3a3e9441285110d0a050c11f422d8016148409dd2030459014608b841101e21504005802f05fa1fb43f987f70ff241143c0951b0a42480c6b8813b08a6014c219848928c2093417e87f70f0200bc14880970286546c6b887f50ece1864342859100a2178c5c9424d9f065e4c7884117822e39dc7418031309a092c0788e9b25121fd43b392031d460776342861f0b2103c6005917101e1045e00581172406613420880f11aca1fb43fc85a708a6014c219884b0c1635943f990450fea1d9c0ee84770c361484abf844f0956091473d824b1296125c24d8a731695091635b919083bb39d45ec8e9e81e303c4a1d411791f261346b287f50fe620dc8228e8108ee480c6b881f90a225ba40a340c7818e045c0ee8e15048a3cc4716424588ee5b343f584ed1216229211fc5e3145d077608b80c72bae002c0178f311c2611dc0ee886f15ea1fdcc05880483bb30542c34117818e077400588f90a42480c11685a7023601c42768631022e52f2116c02f00163eec6b8845300a611dc94485110fda21843fc88551e45077606388f90016169c08d807115ea480c2908631027600bca8d81178eee525423987d7022e51da09dcaf51ae2314430c8b7a818f031c6e2800b11f23a6c661835d094e14849018ea30c621ba434285110d7630f2063c0c7001604ec6e18dbd18c2150430d89050fea20dcb4a8dbf02de22fca429621057a0b04843986b123104ee62f812d9b42002a063c00b11f201c408d8521240618c422980530dd215040968905018e1fb43fc8433091229ac621908914f231242518c2e825b15047408e8b1d3e186c14486850d7229f42e08c3d1066127ca8140f19afa12cc2fa4071823601040b78115060e2bbcbff80e7162a005cb97866718a60fecb1581dc80af593c5e9400b80ee002c02b8d351a6604ec03880f11cd6153c40d85be81e3002c03b805701e237f40248f5d002604b489640f1801601dc02b8071027634cc69a831080e301dc0058057027603c47ba80a51ede01c46fe804927b61fdc0438f5d254a10e47a840718276002c03b805700e2573c735413b801601dc02b8f7901e23dd409d822d047e37f40248f5d07ee3d9c12091671ea1090630d8543254a4044b4a423f845a01dc005805702763de40788f7508764954aaa8f5d028609fcac8978f0c363d9c05086c1125908b609d800b01e201dc02b8f751ef23dbc23b822d1bfa2c447ae422d801603c403b80571eea24143fa88370a823d7430d96952a4e3d9a09dc00b00ee015c7bc8e6b1eba04ec0e18dfc8277002c03b80571ef239ac0388f6f1eba186c0788f751a6634d401c87af08760b3c4978f670276113c029845300ee002c02b87af059e11cc29d80131a6634d40788f750956119cb9980a1029a0254a7e877f0eee220c3b387f924fe10cc7a884970496164209dc66b08fa468a038c00b01e201dc02b8f7504823d7202bc13b0b361894a48805700e24c9414f945f175101c6038813b0b361894a48805701e2002cc149317265a1ddc3b5935d045a48a489681cd1e8e09fc2ce422d9cbe154c365854f0e6a1752109c29d12f901c609d859b0c4a52440388057001631bc1099325053e2ea2109c071001603c409d86250b36015c6dc86a31be208b46f942078426575209dc13b00ae57542d3807101e2)))) (q (q (ReplayFast.packedGroup 6 0x22c28e908f004e012403b8051001a070c6b68fbd1e4a114c0a69809200a086c3d0408b822e09ac08a807700a20034005808b1c2e323c145861b08a6014c28e908f1c5e37b445284af1756063404a818f0efe1ddc3be876720061fe43e890452012534c70f85970b320ab424586bd0b5e208c217876104a2164208ac11704d6014403b8dc71d0a01246638cc90016022c12b8e9d211e220c72d81151d1e09040a78e791396114c4878a230b260f1493f411580ee01440058dc71d0a423c72d82571d3a186c1298049198e332400680a508a6018c73c8029050a150c81e8b7727aa1db43b9876b031e06340f581e911721d9c3fc85990b22512c245842e80c70454b108a9b0466018a135c117049b60f40054117822e04b6841800a822f045c135807700a204b412683771c523f74358802700a2002c03b908f1e6e60243bd877d21da41145dd885a86ef01440058077077e0f52135c117049a0ddc0288077001602946a8826b10950dde126811700a2002c03b83d5022e0efc126c11700a201dc1268f311fc238a40138fb72eb2546a126c051080a002a0bbc47303024f74437411780a2002c03b8e97022e3a7412683d900a201dc74b8ea11b8e012421b8e84822f014403b8e97025a002c29381171b8e51fc93487490c5504b603b8051079e05dc09683831c5104b612683cf02ee014405280771aa2012c096826b80ee01447ee815d1f6e0a2c229800b0c5609ac8478b850eee1df479b8fcb156a1fe482284af0d82387a0bbc3cf00a2002c03b83d7079e0ddc0bb83bf80a201dc1f7828b2d9a0efa1f7c00b00a201dc0458fbd08a611dc94587ed0fe641148478f25029a12bc2c3944d09b10f9667f8fbc82ef002c259869702ee5b1a1e7c24d00a2002c03b8e971d420f3c74e8e8507b2271c6e343d99d0a3a843058541120a18ac3fa8b85106e5a5474743cf86ee0f3a1ebcf3107ab3f9c412814d165905de0bb8af4879f002c0b88696877f575c7de43a3abae385a1c1c05100ee3edc0e18fe086f3190434e961e86ef1484005405180a2002c1b8c62510950d8684388b686bf151473a435d8cce2b3a174c6850c3e2d8a028c00b21060142116c25301f907ee8bc905929f104ee342894a815b12bc0a796a680f7182cb4a40578a822a72028c2e9045a02b409d802700920144005852100ae2234129911f0eda1dcc3b592370ece400c3fc81fb28ee40247ec807b089a12f415597f30ac61a1430f94a90b2214ec175cd69182d0ba611680ad0276009c02b888d1e463eec514845303f6053425787770ef61df46b887f921da41142888a6f09a904ee05680510016148402b8e8304a607ec75186850c3e095c74d85110276622c5ce40ad80a2002c290983d00ae07ec71a868522fa38b4288988b145d01ee7f498091e85015e028800b111a08b4174805703f614840e1807b039a35c434280ad1ac63c847c1844b0b4e220c1e2864d24fe5994a4285630b62052c3d04229a1da4114625405780a207ecc45822d00a2002cc1e8521111a0ba40fd82eb04520a3c2d383c5110637a4342861b05160d746418c85136a015c07e909508960a543718e1d0d72291a1aec5a7265a2e543bb9271284a387414a8e06851f0a2c45286b70a2202543bf877d106e411494092a68453002cc1e8521111a07ec175828b0116324c64b8e311bde325464c88a5095e169c441845300a62c8c04a83c5031a063c3bb877d20061fe414787d1208a622c02b900929a6165c2cc8e1f01fa0ab424586bd04a208a2175c08b1ae2378c70986190d0a5e4c25784530d6e144440f88170fa2204c80187f90b261cb4a698fd90dde12242b1850b2dee1822174c2eb00a2002cc1e8521045a0ba40fd835d0c3a1a14056988b00a2169c1e288832baa094c005888d0a4260f41af8cbd197e015c4cd435fa62e4cb461b85010ed630a424c923a815b1adc28880ac86bb0294740868503f214441ae90692b4617143a78b5286bb3a040fc8c3d0dd21b6c12f874f16a10bae0fd82e900a208b44468e9f1cba12bcc4580510b4e0f14441800b1ae2094c6658ccd307a014c446852105d6015c07ec9931336127424b84a3131e264407e893680af010c12f8a3d08922fb493f8057250a288c2fd8cce85d7220caea85a7001635c46658ccd111a148498b8459051e1bfc280876b247640f46028e7b08464a14a428a230bfe333a174c051001660f41168521014a36f46e1861b03f6372434285111106622c61b8dc31b921adc61e86e90db6430c6dd854318590b5661e8ad501de2e3215bc43314de5f7403442a5888a0912147c45301161f442c9932c84af1474005423f8c6a5bea116d17d00a1086e7f787770ace06340c7825520061e3c15b885681e31a1407841e38b8a2d0c2e2922b1806155444d415f850a2f82083c25f132503c6c458a4080a3002c028821b020e057c71380f11fb6078c3bb85a702ba4cb20f1c0271f6a44b4c0489d709d9057e028821b020e002c0af862703c608fc3138e111c560a2c50a877f0efa20dc82292a72f26164c43e8de683c7078c0e188f91f65078e47c8e2482bf014410d8107001614840f181fb02be25ec116415f9c2238ac145861d0a221adc5c58c571872386c1d8839b15a6057c452423f845a1df482281c3001635c4bc988f6845b28e46c280273012219478f41e380a2) (q (ReplayFast.packedGroup 6 0xfb41f58e31162637e2058c29f0137417c6bf40758bbe01d404d837b1c5a02c470382830502370c70e97f7079e37e41f98e308163002c1bd8e2d1bae320c64283e704fe41ec6e18287080a387454085a11b260f3c42f83df1c620fcc00990ff068e0d241bf84150b9a03ea04dc27f01fe026c16b80ff00b209fc2ef9555016232f465f913522ba603409780372d6e15944cb83552c6504be13f80ff2aaa34841e78e9f07e6214c73340b184fe03fc02c83e7050604bc5e480b1226a0f3c54085a104ba3e84227834907e6140c1bf872b0026115c7c9412f8bbe2a042d08d93025e04de89a8363089d04be1f38ae1006e07bc84d8d930b42224c89a83cf089e1cc41ef8da709f219e439540ff801609fc2ef80fe80eb002c13f85df07ca01d407fd5551c8a0a1c14582831dca3bd468c8ece80eb09fc03a809baaaa44d48ae89a11126026c276828b1b3e356204dc27f2aaa2684449915d226a3a6c65f82891ab23a2a03ac0750506016413f809b016200dc31b807c81630164c06827f2fc23524540900e81374574155913500ea0a0c13f824304620b942d0945d0f7e113c3c9809b179209749a183cf0692140c7d084f90e55026e2d0844f095645741189135030200dc12c81ef1b26278c398834f026e02ec0978d0a80eb09fcaaa8059197a32fc773913522ba603403a82310b42113c04d963301fe278a04dce9306be348412e9343079e0d244fb89f31d3e42bc281841480eb016413f9555301a32fc7738e9322ba44d465e8075131626643148e9f01360d7c2d08995089e17343ee850306ad026e01b809b03c201f203ac0590bbe55548ae8cbd197e60341258e75006e01f4b5b856513ea28ec03a83430c5202c21f2c27f07ca0fec1728243080a554c6e14405850e0a0c70e96211c0d0fee005837b1c5a375c6418c8504fe1efc91b95531b860a1c1418e1d1c0e54dc1e7818f1bd23894a72885300250f96005837b1c5a375c13f82ab22b2570a1bdc27f05160a146e1907b1c0d04ce1f2844e80e701cc80e8bc12d0e04ccb9f41618a8250340b084730d62108483b837a84eb07bc1fd8223139228f413a96b323f90fee32085a929dd0fd674393ae87df165430688c087cb0fd41ea850487b3573c310412d8b5a06cc26286e9081a23c4918812c87af190c25e83d50ae614121eac4bd0d4a113a1e7c629077f168414e954e870b54cc6dc4383907e61b21bdc5412ddd0dde8d18cbb0c990db604a8ffd28f10bae8598ba2856f2b647ca42ad86b632aa135c02d04a1095e0ab884684a30a442a18cb7012d093690f910b11a50906bca910b243d08be7079047147d086e28991c0841715945a64203850e4b520f5c013292907a608794d0838723fc8d393da837f0c1c021835b290a588414a85550a9a2cf4238864d250a5eb20cac595009e02344874029849200a487687b30405063e2a9818d8082340402f837a82ef150c73d417392c20ec4521417185122bb208dc34f023505b6b0893ae829f2bd462b85b0827718940ae412da40a073a08dc1512ec5045e04783ff1a4621d208ac15310e902a66a9851a814b2d043a7408b87d61b0433940778cca2ee2035c1730e75014e1cc8a8e801b003420e405187d61b041c240499bde1ae46f2400d903a4eba005c0a500ee0144006811500a60124013808b022e094c035876d246e002cc0481bf1fde3c640a181570259002e08a8053009201dc028800d0152009c08b825300d61dac3fc800b0a4214746d18da51fb251dc2b193c1097a0baa08bc08b00ee014402980a9022a009c0058f8711461db491b851d211e3ef4c048f2480a70034054854f022a014400580770116045c6468c911c16385c2298053005a0a0c04987770b42400c3fc93bd08663f640c084890ac64174290982728ee35a41054117849a02a208ac0a9001a01440058077022a0124841854f1992331c7428453022e39e4952876b0b421fe421a85631106160a08bc051001a02a408a8065014a24ca08ac0a900a2002c03b9083307a371a054c05100ee02a40248117022a3edc045930f1f31045608a811701520124006805100ee02944128143029a055c21c811b261e3c64096c1951f21046e052807700a2003408b8115104a055c0a184c507ca06542d84117801a01440058077022e05b474b4117822a02a40248051001601dc04590831cf2306c74241158152014403b81150116045c7ee8f991f6e0924a8a924c822f012402880771e623ef49878f9e822b0034028800b00ee420c4488e9c8153014400580772106022c0548e291c16371c08a8e2f174a385a08ac0510016420c03b80a91b8e3cc471440a981160034028800b00ee029408d8115022e04b47cc8fb71aa200b422981bf0eee400c05481811aae3cdc25785211626077c7f2816f0a220db47e5412d822e0454005808b00a201dc8478825029a3c9499c8f18822f0454005808b2106003402880771d2e39e4742847710962c4c305813b1d490456005805100ee04542028fdc822b0454045805100ee045c7de93391f3d045e08a80350016046c006852702e214a40ef8177045d0456005908300a201dc2028e9c8117003402880a5087100360968051001601dc135800d1d4238cc024802708a6022c7f38b2d029a12bcc0487770ef61df43fc90ed208a0ada045c257022d003608a81170016) (ReplayFast.packedGroup 6 0x2c4c2ae85512a6614441f686bb0d0a350c3ff47138b5a150c1548aff08462bea37cd07717e51bce37c86f306e214e422986f30df200c428382850c3623e442886450d6e45c42a846f98aba14e410f84528de71a6429c86f30def191437ac05511f21572379c453043e1574603888d0c010ba63128551143e0ba2378c02910651b862a0904d0c36311236fc28b15ea415c2fd45b78b6e5c02005c00b18991b6e0058bd48d93002c56d46c380162f1235cc00b12ad066600581988d6b002c83746ad80165d12353c00b292d1a960058cec8d47002c677469b8016338a34cc00b1c751a5e0058eb68cef002c6ec46758016376a336c00b1de919860058eb08573002c15c41918016064232cc00b1ddd195e0058edc8cab002c761465380163b6a328c00b1ba119260058cda8c8b002c7224643801633a2320c00b19c118fe0058cde8c6f002c774462180163ab2304c00b1d5d18060058e388bff002c75a45fb80163aaa2fbc00b1b9517c60058cd08bdf002c75445eb801639022f2c00b1dc917860058ec88b7b002c6eb45b98016374a2d7c00b18c916760058ecc8b33002c76545898016373a2c1c00b1b9915ce0058ec68acf002c75d455f80163afa2aec00b1c9115660058db48aa3002c7254539801638fa299c00b193914be0058eb28a4f002c77c451b8016390a283c00b1c8d14060058ede89ff002c77f44f380163b12275c00b1ded13560058ee289a3002c75e44c780163b0225ec00b1de512360058ef08917002c6ea446b80163b6222ac00b1df5114e0058e3c8897002c769443580163b42219c00b1d7110be0058ed48843002c767441b80163bf2202c00b1bb90ff60058eec87f7002c63143e5801633aa1ecc00b19e50e5e0058cd486f7002c672436f8016339a1b6c00b19350d9e0058cf086bf002c669433b84961854173429f851656b42e04083807250f432f855b01050a561388022851327b44fc849313dd086e1f487c90fb2218ca74909f13d1084e4ad89ad14660eac1d286f113a227c443387cb06610826374840d1651074e30a81d282b750043be9155043504f625582f0826f005c00780e2825f0064993409b85160db203acaf523290046008805700163b6c6b18ee71f6601d47dd809b107a1fbc88287cf1f05026e03a8fbb268e002c04d8f5908a23b6c2ef969922ba5adc155913500b2358c0e68d711842145c30985f10b26113c9e384f9242e1794619409b80164cfc76d407580163b6c6b18ee71f664574155838280af384c008c09b025e184403a813700ae457489a98990576004465f83968023015c09b815b006e44d40f788ab22ba0aec02c980d1126004409e953d303643fca4d923482b7457489a8893052a356433e976e827b44d48ae82bb31323ebc1cb4011806e01640f7802322ba0aac308809520a61dfc121883700fa203c29d8010826f002c2ef820880af18442ca81372aaa16b409e815b00b20aec0f0841100ae26ba09bc00b0bbe04dc155915d04135ed42b298791dd9056e8ae813c826f18442ca8137027a08240ad90491ce908262a1824b10b216ea09ec00b1d9e4d14722413780165ed430881371d9e092c17088a90f7904de0198059111616b42ef913522ba056c15d82650a86092c80e81e11156008c1fe8d89242e0404b5b89950aca0d1c1a481d0825f026c30a8075025e04dc6cf8ee722ba3f6c155813d1f3a1044125854505c226bc4ca82bb04ce1efc12e93430676277c91b89f313a652f41b383d91d3504f6097813722ba0164c068d9f1b3a177cb5b856513620824b1c8c52826f04bc30a8137053a04f20f0c0390876407209ec9b30bbe230cbb741378b4204bc09e81371b2504f609795cf0c2a04f48ae82ab03c239d47c694bd0efe1f1417183ed07d63e845898f4c83c34574155824b05c21efc3de81d58f621fe4bbd901e83a7092c4de413d825e18542d095cf089e056c09e8d7b1dce3f1a0adcd491dce3e5209ed15d0556092c17087bf246e1ec40ad81d330363a4c09e8b6e82b7092c89a83632fc6056c3d78e931ed605445b7415ba2ba177c29d905b000a15944f0836f12bd04be0058ce719d63bd409783111dd904be00585df2b9e391401794bd0ef61fc410f8ecf083e14ec0ea40b180160fb434a82e304960aac84d8ece813718540058dd70bbe02c422f809b0aca0184bc340b18162370c0058dd70bbe230c2b29167212a097c4cb409b8016375c0588dc3013638b405a82ab025e1eac3e290832b2219546fc412f8016375c0588dc30166060428790832b2241fc6fc96191c3903fe13280228163026c716859501624d1470340b18016026c7168dd700ea02c43bf877710861fe407dd86d26fa069a058c6e1012a38940058143190a375c0df971f140e056c6fc409b80ea03ec0058dd701fe381c0588dc3025e07843bf87c505c60aac04d41e19bf216846418c85297a2dbc712971f17fe153c109409b8b42113c04d80b7016a0a740f0412f801603fc7038dd70162370c01685a1089e026c14e8e1d025e0aac05b80b503c30d8c00c8644825f002c6eb8c8505c61efc91b815b300e37a207fc00b190632146eb907d2136063c6e182ab0e26389207dc0750bbe03ec70e80ff054604bc6fc8b131c62364c1ef89b90e2e14844d6412f81f638741f983cf1c6103fe03a8e0701f6387414e809a81f7))) (q (ReplayFast.packedGroup 6 0x386c3ba8e2509ce389c708850701f65b2420b450789161304b498e2889fb13047148365310e122a273c4c11c52122c3128895112e139c4a685032299139e24584c11c52166c31282c325fe0a74301902f023250a2266c3012909130621e85df09160a9422e4417ab223702152c8c32ba505eea56827f297a5b1c3bd844d0fe2279c2ea412bb04a156207dc12b1bfa160c6388c6f02f636e41528df911121464a3f85930c1622446fd84c11bee11fc20b814304d637c4a0b882f0ff2201c07d44c1825637f40bd8db9054a37e44488dfb005e37cc009925682f741fcac885831be6220c21680a1011a04ac6fe8df5158637ec0bd8df9095e483490f442d83525e7c43e8273016d09f638186b70c321a1434584fc8257169c2c182c3230e37fc4448df9220602dc0078019030206a413e91fb014213841a7827f1bf637cc09586c51b7104ae2578583278e31c4637845302561e5c3ca88370fc61df495a8a4916de14ec6fa8d311be10a962168df70b0615946f9861508a60a946388c6f2f4a063c25f8df101422dbc125877f0eee1df43b387f9208a163c218849709264fda216cdf30026160c22992c0854b10b46fd41af8e0206bc152442d9be6160c22980890026026c04a87770d8237d42c1842d2cf5114e0a1876f022910b625795430141109e5738bdf26922e5a1fccdf9315638c21cad13f1f390db631f95d70d490b2ea4e8896854b0f8c05b42978b6a1e6c5aa4275802238ba119c5fb180e17820f1c5e505021082041d59109a9002600480830ca2558c0f1421982aa144c4e041e38012459c2f041e1ab2213420b1c4af2f35033e450904c815f41d400486528107139c0329075002249540a1908302f2058c0398477010613440508567095e17ca039c4d50c1201cc23540838a26165423b808308a201da041c5fb0482188203bc08d095e02ba039c451282500f68418432801318442ca85ad0bbe159400481a715d61ffc155876700e600f403b80830a7634fc34d8925052e07bc8ab9899089228f48bb822727a60e541198a9f04e9020e2b285950c22002457581a70ffe1d9c3fd90eb0b160b2c40740778aca1844bda85410596162a039c6110aca00240d387ff0ece1c742ca8aeb0b5a01cc353859d0b160b2cbda40738c22159400481a70ffe1d9c38e87fb21d6177c039858b0a7653e4ac884810b32487c210407384a661e42c440098aca18442d680470002013c93d9167001216742c4803f2aaa4954a9387af0876020403f81e10b963ee41a3832304625cfc03991fc80130004004824b0a861ee4565405580aa01dc2ae81e30a3601140f78219008e013c011855902021ebc167843b010655740678a64843314e402a82190a0e01dc2ae85650c2211442ca842d0c8a069c57587fb055643ac45c921f0c0258342f541e38a7201dc2ae82190a0e10b43228147920a49ecb1487ec80ef078c28f836d054a146c10c8507085a19142a886b703c6143c0a386990a821a1479381430292178c3008bf900ee300a1b6c2a50a3615440f182190a0e10b402a845706da310c1fc86312112419a1fcc1e304320a94216851b0c8a11dc28785070aa21adc2ac802b1786543a1b6c42d0c8a0a9428d847703c6086428385510d6e115c1b68c1d07f219942a08c1087f3226c60e436d8432141c2a8861d0a710a9610c8507085a19142a886b703c6143c02a80450c32171434284530aaa0a94214845709f90a962a881e3085a015410c85070c32191435b850f0b8a1a14229854d06da14cc1fc41e38432078c28d82a528f6141c21686450aa21adc0a386990a2a109a152c05503c6146c0a38699085a1914289845f0c4e15442e28e7c83c7051c34c842d0c8a086428380550a26241423b87f3208a5e54b0785eb121618020a3c2190a0e14e430d9171085a191410c85070aa2078c28d8541120a11dc3fa87f3106e4114152814683c71544342842d0c8a144410c85070d6e078c02a446f913606d2229cb7d2456119c22b84531879119e61b8c550d3e52ca229c66711350866229855d00aa0db429982190c4a07bc14c8d93111e18142608da909990866229855d0c4a01541b685330ac20a646c9888f2a5e1a7c81784c11b520e7436e82190a9654d4237846701d515862cd8625285208542ea44538bbe10e402a442d898a1bd2174c625282105b6ad1917926ed015629c816d08a6092c174855d00aa159430a842d0ab2558ca9985070ffe0f3c3b395590aa110b629c855d0c2a1594379851b06da14ccc1e82cf087649dc34c866b2aba60ec2898bef17f6609cc0e42e98a72114c12586f30a360ba42ac983d087649dc34c975320b215441f98685166610b45e742e98a72114c125816d00ca097c2b0852105d2141c2d988f90c8916ce30d84530a86092c26285a7110616cc2a885110d6e2d3c5a590c316a516ce31386a915450ba631182e88ac3019412f804f0a72114c1258699021e480c2a882e90952141a0b6c6f70de6146c229836d0a6605b423982cf0ab246c4127825f0ac2114c2f585390502131428382a9213240320b6c5eb0de6146c229853905021c4c34c81551196156421d927708b614ec2d9851f0a0e05b42a845b38de6146c21d845d007249dc80385cf0b662dfc2ae471388a617ac29c82810de6146cc1e85212afe212c2ac860b04be092438985073052) (q (ReplayFast.packedGroup 6 0x18dcbc984ff04a648ec607810b030251d20b1c06b03461404432877d208a1dec8768027009e362a0b0c063211e138c03580890346058c2fd4063b07a068c33b8675211e60f40d1865100d617dc25788a50b5e0fec04484512cf659cc3bb85b916de018c2c4414b88a2111a03ac16f15a901ae0358523033e068c03a8055096605d427895b1089e012c39985a90162141203ac19f00d6148c0d1829903c60e2c0f2846b00ea0af42804075805e16c40b08075029617ea0f1c2990346078c32b42bd91f2067a14cc1e3033e068c0f2836d1b41079628e819e83c7067c294806a833f01ac0d181e300aa0af414c8653033e0a1c1df85e4833f068c03581e300aa0a642918653033e0ff499c842103ca0af41f2836f0eca14ec4014299834601ac3368653053245c42754299834601ac0f1829900a90af60d1806b03c6015431486270cda13ac329829985160044b69819f07f9078ec1295b10cda189c00484ea833f068cc1e85bd004e01acae6866d079e16842f2887d175a1982058c4b32252488c232875c80d701ac2bb8da080d701ac0d18527016219b40cf865303c613ac00495cd00a9078e0d18619210601541458865243a1dec1f685e5117e1084364802880d7068c29380b10cda18640cf85bd002260f427583fd0ca60a6402a806b2b2210840f186db2dc50a662a085270d0a1864145802f296221443fa800b0ece22fc2c8824b084102c64418521033e068c2d083c510fa198405881e5802260a427540b18ca6426c210824b0a4e187cc128055050600b42d083e506de019412f80b10bca0a744b9837716022bf436e86250bb62c14380865f129d02c630f982500aa601c82880b0833f068c1558883066a0dbc1f2852706d2113425d819f0cda194c1b884eb0022185c03289c903ca1084546829903de24020f2d825222a01520cfc1a3033e077e8418054833f068c19a852707c6194c30e82c1057a0aac145819f20aa16f20cfc1a307ca0dbc2909001307a0ff45bd85f90016050c0f281df033e2eba1f1c1a3066a0da425f8661011a12ac275979b00210da60d183350a4e0aac447844f09d6164c2d0866d0c1e46fc0084335910614842598891111e04cc93184b108ca33ec066cb190199068e42985230ada068c29193c728920cd427483e3176a142a19ac52303465a5c8588406861f527c70a830984a62db2176d70d10c90b2e1a093d306690ac632e86e2854b150c2a28fe283e7173c20841098b42346c43d835b096a04220c4c053001219d20bdc25f1b8e02940c4414188b6147c70a8e3507e61a144f5907314150416c128e1480a7609433b404980a636dc0bd85ad0282014c6db81b31bc611740248de9020a189c6f786b707e65644374840d17a104162fb82a51bd9014e6f181b3061e046c20b87eb03e637a423993550a7605042a080530a8a37ac6f78de10a2e0fcc30f8a95020a10348e341f3823611dc20b4141887a046e08d8deb028237bc0d98de307e6187428b81f31bd25b2435b8db720d6422c13f9349028656446f286e9084e2f5c22b82af91b2111457841f382821722024d075009236da0f3d1cd03a7199462a411bb04a046c6db8de9003e378a0a0cde30282014c8b38db6828305046f1417bb04a37aa0a0cde1028237a4125825f0a3e17dc22f90f51bda144c461820a8283378c02990751b6d046ec128db725ea046c0298de2823737bcc128db7061e37846f1828304962dc45b74053809237ac00f8de9061e18a429286d502f6105c97a8de104be2dbc125877f0eee1d9c3fc95771bda18542b284312f222d3a024c049061e0a2c04a877f0f6e1f1441b861b0bee046c6f0825f04d6092c4c2866f1bda079c6f2862723f6014c993411b80920c3c14580950efe20dc2d6801f1bd2023c2fb809b1bda33e4b5e853b236a105a04dc627058658745bc4049861e0a2c04a877f0fc61f142fb8def18ba58041558243049637840248ded2c3a475c08d8de480930c3c14580950efe20dc04d8cf92d7a012429d9113082d007e00f8deb2d9205046f7401f861e17dc00f827f050e0a0c6f28de125fe0bb41e7909b03de37b420b8def05561854a2383f30efe1f1418482e4803f4c6c3bf87c5003e37b40e98de103e60ac20e9c24b03a658046f283cf1bdd007e98d877f0f8a1314187808f0bee06cc312889709560ac46f0825f04960abcb00853b1bde0b2c0dc83690dae007c8a642b1a70a2e0466e8416855f18942fb824b2c023fec6f781e709ea45347fb932682834e1420b85130bee0a2c30d931b0efe20dc0a08ded0c4e0abc2dd859305864612157cc6d18d214ec2a18de1008a2df423994ff0956169422741418516186c98d877f0f8a2a0c3bb87f9108620dc9c284170a260c3c6338c6b0b2a026c4768cf90a7e1acc6f0853b0a7a2df423994ff095a61b4218862d05620abc0a040db81b62c4c42940db920622442de852101b6139c1e784e70ca2101428884050d0a04ac2d783fb05da168414e98270b12176c14195a31719139e2fb812b0ca216bc1fd85b9050e0bb42c4882d04961dfc3e284c10d2a1012260c5a1304e18a4acf86cf0b7d036e44885bd0bee12bc09588a50ca21484312859b09821bec31180db0d5216e43588287012a1df482292a909b113063128405143e144438f4417898238a424584171c56189cb0a441789fa) (ReplayFast.packedGroup 6 0x177c0c481f704be063c25782830112092c88a8b070bd217b43e840db820a00b444881f70506044c33a82751c6e02fc0ab80970efe1dec3e287f101b6580407d40db81b6105c2a282fc82af054c0ab80fa831303ec082818902bd065e02988451b9104ae0b085b9025607dc082825f130505860cc802d02c2105c06d80fb051a054408280970efe1f141f5833b0332058420b80db01f60a3408283eb03ee097c0898365191a324405f81968333044c0298c5f18c2058420b80db01f60d940fb810504be029414083eb032f1304206815f15ed064630a85450aca162c41481d5104d05860b080531b7a05840298113043e371a0b0c04d01f605443e1415781b6105c0898105028622940ab819705de087c710415f82c2171c029804d01f621f4444815f053a11020b0c16108bd063e30f86151c6d062614e88c482c3013407d8113020a014c28c827502c2372430f868507e604340c4818e821b014c02a804d021a03ea0c7cbdd26922b920b0c1130a3209d402680fb020a054c0b083f30c3e058a0c4d073238d058e5f391c682c3013407d8105022638dc30a815f053a23c44fb415f83660a7420641558a2a02ae0a980ab09ad046e34f903e8227014c02688950b36044c44481b90b36189415998288227013407d8895022634749a381050c4a046c202861f12c1046e45e804d01f622540898d1d268e23c490741138c4a014c02a9615009a03ec44a804900a655dc6e181490b3618940828a1f1b920fcc30f868517ba2b9420683a926921762086c053028605243b78db6820b041402680fa820b06cc32885a1089e12ac0e68c7d00a636f4448891710fa12ec70984871bc6144c1788e11031e609c700802d0a9e46c4326847303ea35a45df827f150247ec2b8405380a6041408980531c2e41d413a810d02aa013407d842d02360234257982d009a03ec83a811304ea014c08681550a2610b408d8a3f0b85055683a811300a6385c2ca84171c26564401d85b1013e1b0413f8e1922ce3802089d715021b1944029d8252106014c07d90752b2247b4024810d0a2612bc08991671c12380c1268e0a822700ec04f805322ce1b142c44053a0ea014c2de971504e9014e0898053210603ecc1281f72b220504c4383730a2638cc12f8571049618542b28b5f08ae2d32089d591022605540af8417310e5434710415f82aa044c142908301f607dc8458143310e0dcc710861b02be097c54885710a26082a0afce2102be115c12f8a910ae22a920afcd8108e616dc5f5415582260a1484180fb304a0fac0aa86c1310e186c0af86e90c56109a0afc113304a057c20b81f7310e186c84586c1050a420c07d851302c2097c6578b53017e09348f684af0091058628986c107d6058422b825f195e2f7c5b2812706a61d4405f8a7b18aa128412041618d820554157415f850a420c11b80fa82270a1484180fb2b2216e43608113046e105a089d08301f616e41f58189304a07dc8458caf04be186c12582090c4e2d92086c5bd310e09d205cc4ab089a09dc13c8019069e597c05c40f38c4a453414e850323f6006490540c784a60246b3393da80e7395428984a480e33d5c4128e6080d7093c1298f4680c74e142b3404d80e20134031852100d6068c58998291096116c25e848d0aca1444342807280eb41a431898190b3a092c5a640739456557a038c1a3009a609402a806b2a0e068c035804d304a015403988950a4201c499c862511a2166c2f885ef08ee525413f85d70602223a039c07103460134c1280552672068c026982500aa01ac8478825304a01540a686c31a3217ba038c1a300c611ac026982500aa01aca83908f0bf50136031806b098a068c026865708d6423c2fd86b903be01a6257814d25c217840178587083a515c57a87f30a2241146b88a3509b1013684781a3009a14bc0d180630c1201ac30d8541120a1fd441b96950c42564402a828b2e0a4ad42ff92030d2d0136031806b034606cc8418055029a01a403888650eee3ffc0cc88650ef61fc49ed864121da0a2c30d82532476415490e8c0f223e044c08683c30322013483640718346420c02a806900d6053403184c500ea122c30d80910b3a01c426a80730d82123490184bd0c621ba42888685040902460358063034600b41288b6f091a1dfc901883702be12f203ac1a321060154034828b00d6053496040698346018c32c806b210601540a684770cb2420c3f5805480c7068c0ef983d0346018c06d806900ea138c97d8287050618dc418844a80eb068c03180690a0260f406d806b2a661fec91b80272f32554404885e10486055c2a983370b6101a6c1e806301b6009c0d1806b0c4a22542cd80750bf6013cc04877b0efa43b4822935d00d217845dd855325d101d6031983d01b64bec031859b0c4a524413f97e101e5018e031983d00d6068c4468075029a22940b185fa80eb018c44681610a4260f403581a303c619442fd802700ea189c06398090ef61df4027822880eb009c6b885110d0a08bc2d8988b00e9078e0b0806b00c62234c1e81a302c60a3c0cfd203080905d637d8627230e29c430385a3020215ba0b1d5cd02c360f40d186570cee058401398950121058603581a3029a423c297406382c2068c031865709c611520b0c0630a4201ac0d181610a0221943bd877d21da411484785ff02c6))))) (q (q (q (ReplayFast.packedGroup 6 0x140248dc30966223c02980050092370c2598c5f18c2000c6838053000a01246e1847b0007022c02980050092370c001862b2fd605b46e4801b01e236f46e38611054e311a045c053000a01246e193770d62006c0788dbd1b8e184444484b318be318436c86d1027e468c020931d01165ed43fd841721d6497c8d840b18352032200dc0f100a600146de8dc70c2201246e184b3000636ec14280a504be150c8d280b100364ddc36c938b05522bfa00dc053000a01246e188890b2636f462f8c6101e211cc23f801b082d02c602980050092370c259804d01f636f46e38dbb234a097c05280f1050a1844444851918be000c6e481330c560fcc0588b0126922c9205fc95b13e20ea4518404980a6001402a93c7009a03ec289810d098a36f4078861b0092372428f8a2d12b602fc51886bd0d8236fc06d89f107e20334517959d0e72274451982ff10d20f1a06dc73d08060e3c1d08a33024627744e883cd066624fa066c053000a1a1c340804d01f6131408680491b92147c289805501e236f430d8a2d017e28c43608dbf2a8636dc35986bd12b64f1c62f8c6107ce0fa43ac86fd019a274417f87c90fb20d444ee8399135a0a1416682d71b7626fc4c982010576421c20b893f036e4eda066c3030f6902fe4ad8055009a1d043a48733145e27c456f8a330d0e1a0c1f5817f073a0ebc4ee89d11fae21a417f404980a600146de80f10c36015402680fb00061c0c1f986b70d0a04b43398e711b7658743154005809a03ec07880050516194457a9543009207346af8e13095e0a44700805304020e1c20b408b89120404a7980472ae1007e0a992c0800b007c00280f1009a03ec90184cf0116384c718861b07e61a1405f83f920e62d6a05fd54708bd022e02680fb003e001490180bf082e133c04585df01e2054c066861b2d9204b404a877d208a041411d80db08be26b4077839914625e7cc4586b3009228bc10993f7092621e451040db820a115c06d410581e2013407d8153019a02543be9045003e0014901808b017e105c09684cf134e25541cc979f008601249fc842881b7033400f804d01f6001490180f10c36054c04a877f0f8a2a0c3be90452d92133c62b812d017e105c04585df136625840b1817307320eac35e979f13aa622c02482ff14824fdc2498a2509f6086a066c04d01f6054c00f8005240602fc20b84cf01e2000c6b886b70c321a14c4580cd020a036c13e41058086115c23784850851033616a845e817f473c078408b803e0014078804d01f619442de96c9033d007e00288890b4626ec25985190006007c02585f50a0a12c4058817d0199007e00289bb0a3211642e4843c800b001470b80f12e0a105c30685950ca2013407d801f294e46d42408d1d0a764ddc35889690002441a00fc04d01f6001470b80f10c1a09d4289814f000a385c078804d01f609d40a9826b1c025c1420b805304010016078804d01f6014c00f8365011619d46478c8b0c36473c20b95431a3a012404a877f0efa20dc3e287b7208a2a0c26482750a2612bcaf893f70d7a1acc2398475236214ec74885970ed208043e48e0b017e196c002408b809a03ec078808b1a3a01248ca8cf9082e14ec8da91b104ea11cc600408bae66007e00f804d01f603c428c851f025a09d200fc04d01f603c4082827526361dfc3bb88370ff2022c90f85b9029610c400f84892f4d022e02680fb04ea4c6c3bf87e3106e5c7c07883a31c42186c20b808b137a0fac36083892d2a382c12182fb0a7646b2082c0f1020a4ddc91186b1028602543bf88890c3620dcb1d410588e6525408240f1809a03ec0018e1500a6371433b80f11c5a51fc28c84b30c16529c6f58d1d020e105cb6587eb0f4a11cc911817d094e0facb2593f31855041e00180f11c5a000c02680fb0cee12cca3f8e151912321c23f888f26ee38cc31588c30db21d242b284a707d627d2078c003009a03ec0a080030cee10b4001812b082e3854083845f0a3e1d8c0788e34820f04ac20b800300a6371402680fb0a2619dc22984c50c16115c11d817f0402000c18781068257013407d800300a64e146e24113986a568c61941058902105a06dc04308ce079a02bc59f089d000e02680fb00ae014c06d8dbb02261684448844f04ea12ac08280031c0604ac9a38e0c8007013407d805701b6044c4488275079e000c28a8e0c82571aec143815480070134029805701b636ec44880fb0b4221f45ff8049089e12ac0898275078a245c6398c75053a04ac20b98270bb61ac436e95f10c9a205c0fa92d91ffe09ec001967e8257015c06d804d01f616840298dbb112221f45ff844f0956044c178827481b7014c06d8c6118be02e206dca8d009a03ec089889104ea054c06d8831082d036e02680fb022609d42d0813d089d02e62d08a8d099a113a02bc0570c5205840fb81050226097c05c8e21152218544cc40b9879e015e448816103ee014c02b8dbf1b92370c089804d01f6245c0868515020a097c05283f302be02e406d8a8916420e3c1d485a104f2176cc3087dd0b69036e029805508ae230c0bd40b9809a014c6e480fb020a0fcc0af81131b8e184c5478b250752065c2ee405782560414026889101b6015c229891701f6177c5b781890eee3ffc2d0844f10fa01240ab92630171055e44880db00ae01342298b6f0eee) (q (ReplayFast.packedGroup 6 0x131c02180290f8258041708527055605d2028c0d501ba13ba012d07500a9002e3278054800b00f4002800b004a19b4263908302aa0152012c00b000a013432a856720ea04f2005c101000b00f4002800b004a015432986572d6a17ec25c88fd0dbe5c142804025800a00f483a8652801711ac002c03d0016015400295d707fa1a6c31f861b00a205f401285ab28fe15a423d84830d62229c440829f028a1822012c03d07fa1a6c31f853b0d4e00940be85ab28fe028c2b4848303e2229c258919d2d7d014601e800b00aa0014aeb83fd0516186c0288003006a13540a889bd07d60254121824b0efe167441b87e30966146402d853b23520becb8b8b1680b7203c447848c8017001430d8051000606cc01e95272aaa41d48f683fd020a17942a083eb240607b429386e90016145c5ef806903e62f6a002c051000600d401e866d0cb241d401e866d00aa4ce4017843500b6024ca4a877f0ef61df423987c50fe2455417e853b000a090c39f805501261dfc3f1803d0cda129c8d4815107d60bec1c486b126ed0016239803d0cda580420d8525000a6124253852f137a592c30a81812282115202dc6a3007a19b42768401290a5b142974051807a47143b692370fde014432c805b00aa0bf4101853b15561a9a02dc03d01f501468e2876d0fde48dc432904d00aa41d41fe403d80a20154841803d00b6000c037808508d6157c30d8513238a1db48a790eb2506020a042c06f00b6000c0288055210602142b386e103c1021682687f7010e08648e285c280df00f402d800300a2015484186570caa031c32c405b807a014402a908323da016c32a86590a5e301c8b3843480b7014402a916700a20154aaa827f24aa050c8f69527007a420c353806f0d82016c30d846b0466159a02dc5c100b620cc25787f1120a1822037c4d509a21664603862080b7170441988350fe2411448284d70a26157a01ec05100aa00ec060803d2a4e4954aaa847908760b3cbc5858523da050c13f8fcd256611f402d8085287a2f045308315199e479c22e888f0c1612ac2058af0807b030402880552106000c004806f0ace186c1fb84d10042193c01e85430de25a52037c05100aa0fdc0648003021e144c00480c100a201542d880db0eda01bc12782070bc1036e8a78bc311a50326001810f0a260024060805100aa420c30d8253184e4eac84380c9025a189c4cc40c980a20fdc02a40c180a2015484186570caa0304001825323861dc48aa88ff11b9030602880552106195432b803b2a4e555421d82cf0f5e5e2c2538fcd08fa016c1f58085287a03dc5e58bcf0936297a048c249012101a638186190d0a18c4374820480a3014406080c900d20134b66855e80d30a2c57a815708d6159c8e4847700d217ea064c0510191030602880c10193013432a40c180a20304026800302d6159a060c051098a0b3c3d784730a76030435b8511009a159c00992b5106a411404584da81830144060804d0ae503063d7853b08760144262804d06be159c1cb80132ea613cc67c88ed0d5a045411284328117036c356405180a24e1406481cd0cae1924235815701160b3c3d7847308fa03045c040c9811601449c2815302821964083859d01922dbc3bf883708221a9c28981532296607c09f84d50d62123431386fb0a3e1d6c5c483a515a1050602882cf0f5e11cc0b0815f02b6129c5c097330281057e29d847d08e60a2c98d8b810efe12ac41b95d5027e0d9c1ec8d3c80a3144c9c2815f0116014421d82cf0f5e11cc23e853b02c2058c145931b17021dfc22288371d21058e35286a3055a129a0b0c53b08fa11cc2898153050e452c5c086a50d4603062558d3c80a3054c0d9808f098a1964145931b0efe1df441b87e322aa411406084d500a2552c51f834f030231e430440c18c7e1a6ca4280c10a7604fc246415fa70a054c04784c50cae11ac0af80030012006c013888f0b6212ac12b415f8c92073421d82cf0f5e11f429d82ad02d1056e32b82830869055e14582910bc10556aeb8652829f14445df4141895e14ba09fc28b101d02bec1284eb015e19b209ed5d700a904ce3c787bb057104ae14e84d480bb00d411a823900ba01f4095805501aa4952095c12b059e017411a8a69006a08e45f4832300fa5694304832900ca04cc09e851f268e12342b586590c8e052c24794fb002104ce11a812b059e01745348133097a1a1425e855f06460c5c235840f07e627e209ec23d02e904ce11e831706521a4c34886350c66123c538856a825708d411c805d006a037403e410d8ace07ac2af4107897a5b2432c4105802213aa080c04d0abd03ee83a866c81e3009ca9992c5202d03be9bc856681b75ccc08a40cd82a6056a064c46b05061672045d37900050026004805500a6000c02684e32a661fec91b94010acd0026045908b0116014c00498250006196484186570caa4f6c0e187f7094e021cac591c3049210d2045d083304a014c004800302f2129c32a83930cad014e0298055304a000c841959109e6043c28084550c6e0fac129923b237205c2029c50100a618dc00180c90eda48dc04540c9809a13cc0139016811701342798865280211546c784ea80a7000c143804d09e64b5408781650ef5012606180b3016e462c007805f05ea0f6cbde87cc803708040b781be800b1494a5b400380a6) (ReplayFast.packedGroup 6 0x5c5400287af009a01e458d97ab081a4c84212809926920e341cf80e3003a4c9a04cc48500f211f400a8005009a0294468866301310296002804b159a103c18d809985860dda03cc005090a45e403c827f205e226c04c80a5015216042fa85fd0a0602da052c00504fe35c4141828b227e3e9204cc07904fe40bc07b87af2642109423e8015009a000c04c8d711cda3a7c6668ea304a6144c1f08177169502669908425090a01e413f902f113603dc8bc804d013202a42c08e671cc217f4288831880f303dc3d7888d264210948bc8473009a000c03c80fb0132399c73086850a22094c5a840998f5e000c28b810f22f21ebc3428b51185a29dc052857927560d8429b809881f735c47368e9f1cba043c12981490a262a2406c8a5680f32234026800301f635c40b5802726d2025c5cf807881f7009c446804d01f6040408a8b9f0efa455408194eb0141040e013814e8203013408081ab04a6187c3428f730c4a2d8a080c3f30a2e094c59040fb804e2234026848730461dec3be8809208a03ec7ac810f0d7d03ee446804d01f614549d794ff177e12ac0c98f2281f7053c05040f78f5e22349908425090a11f4026825f01ee006c0bf40f7809a1ebc22490fd08e228f412f8015176e16943269665046a4f4c09b845f000a429c05a40efa3f6001206ec3b917660eea03fc0052f8200e402c81030f5e0b3c195807f203a083406e40db9eae004c73240c988ae2ff2063c63d0cf612c46cf40c1aa663f9a03bc14900ed02be4b68ae3061a2b92055c60d237d02a6363871901521c8c38d8bdc81531c645ef872918a9029eb1681c481470dac1be838106ea2e9a04cd78914e9022e34285650225015e2618056810b192c00240838aa6097a03aca9d0a8215147ce407180e20a947d240718a82150c7cd406f88ae01bcaaf8491143501be2498497142501a62488a5480c7251449c82dd126d016e1298e6080ab01c47ac4053a78e123a01ec4c5112200a60059075005251fc0258d5e8053001420c803d111200a413480b4807b001428c98b68053001420c88890b52014c2598519225201540f78041007a088c113805900c2017c0144055883222242d480530b2601346bb80550316050ca3f860b00b601767c780a880b710646bb805b1cd2236c7a7405b8b7620e43c0805b1eba4654730405ba88e544c72f4055809634cc0e68d2d013218445c8403d83de010491e803c80a7155c8449376807b202c0c54029947a4f4a005c8f900150096270800480170014026800b2e2a399a005c04d00163dccaeb8f588017023c0268f590026002400187650a7606e4026800900063d6400987650a7640bc69493151e9a0a8cc514009800a189422f81db226900160028009083200940148625001600140148625004a0194082804d007900a60268028807b00240128005304a01540458824805300a40128009000a609402a80630ca500a60048025000a00a423b84c700a6166c901803c80a70094002982500aa13ac078810480530024002982500aa4ce40128419021a1fac9c286ad028a10848e4866080130024012c8910009002600280250012166c01483fd00b6480c50f84bd0d0a014c02e85d5161e01a435d812a80d313dc61e405d84fe0014c12889507fa182425780550202016c35880aa80a700940048029000a609444a804d240612f434283fd0c1212bc02a81011a46016c2cd9429205e1ac458784d70dde207c409872d0c3e11aa014c029000a609402a95b70006009c02688952406131c3308527202e043c0a2877122aa545c3294029800a56dc001859b292200a4c14805d00a609fcbf09429205e0de458784230a924f0427d931c80bb0014c14982500aa56dc001854f0b36524436585531662175413f83790dce4bec29580ee80a70014c12805525f625e42f04009804a0174004805308761182029c005304a014c02a40098012098caae857123620c5c533811c80130014c128055001213ac034810480130014004806f07b20d9c188406f887615945fd86130c2a147c6b8405d804a12341fe856500120174037851f097a1a143098c25189d01be1fe805b091a1594618861508d5016e2898100804b0014312862900b612341fe8025097a1594342851100ba01bc22b93c517f901be002862500ba11ac31480751865017602e857080b70014312982500aa016c21d8053800600240298069804e5664329405b800a18a4c4580430c4a4c64215955d0b9e00143148625304a015402d850109fe112c34282831705016e0028629304a01542b28b7f17fa1a146b88283085d00f62939505014d00a68038004804b177c005c005304a015400483fd0ca64ce421c8420800b002c002802522d2000c0138029009a195480b876d099248dc32b8203094d00a601e8029009a159a01ec00b000a00948b49091000500a60058005004a45a4ae68002804b00f4336800b004a000cae68652804b00f402684c7001619b41b783e506f6190c002806508760b3c08280112ea611f424285271102194c28b861d07e619841459469028a1dfc3be87c522aa0b9c17181c72a2e08ac0c18187022204ca005c005007a01548418025015e002c4418029000610ec167952731065d4cc2192c7111a07b49e2852709ee1052014c03d004a19b402a8653000a02bc30d800b0842092c36482852106))) (q (ReplayFast.packedGroup 6 0x120403c88b326ed012603c80490aa6005401c8003004e4764acc876d246e4ffc0608f9f1a8e35244d140c1802a00e4001802723b21db491b93ff0ee61f14acc804905062dbcb008015029e5e941e780f31fd5012602480150072000c01381b323861db43b592370ff24ffc060888d09962dbc04b827f030d063600a80392386000a024c039000621943bd90ed23860052002c049000906260d78004825f04bc00240b181620012079c0f30009061e1ca80048137026c0024185b06e00120c1c18d000905f66ac800482f729740024179a67a00120bbcadf000905d6566800482e751540024171b10e00120b7d7a7000903e607c800482db603400241698fca00120b2d3c70009058eb93800482c34dfc002415fa20600120add79f0009055e87f800482ab06940024151abf200120a7c3cb000905069d18004827f4574002413d83fe001209cd13f000904de8a6800482671dbc002412ba26a0012030c0610009017e02f800482370aec002410d8586001207bc2bf0009016602c8004816f02dc00240b38166001205ac0b50009038e0d48004815306740024083835a0012037c1a1000901ae129803e802b013400a403fa83e54ca00ac0390006005403c853b007e117c305806f00b601ac735941f070901ae0358079007e117c0258039000600540378ca707ae49fc25d855300b61554313917d0bea1714736889b1cce1444054403f800a01e4035803f058a22348548a5c807f00fc035851f0b8a01e422b803900060054aae9167021901be8b3806b800a00fc03c84230072000c035825f00de6094553805300d2115c2878fb9211641ac29d91ed0a32147c05081fb26925644b8a86e9035e31646b88f771ef63d4c0e7861b08c501a65a4865f0ab601a407b80e31671014e029800480df00e412f800300d601e401f8423002a397c037808308ae18a43128e6d20b239ac3428b3f121a556a041c06f0072000c00a8e6104be01ac03c80832aba39ac30a8aa48107329465389a280df001401f80390006005472f825f00d639a4ab18e6b00de117c8a6807f8b4e13da037c03900060054ab18e6b009e01e421184570c4e39b482c86850952243459f403f800a00e4001801500f21174037800f007e011405a805b04be61fc5978565220639aa037c0050072000c00a8079085201bc00c806100be42a486a807f04be085484390f920d647ec5328e6a80ff0014037807900c242a4214866b08b6117404185530226459c01c8003002a01fa041c00500de01e403090a9085219ac22d845d0072000c00a806b0886113c26e80831cce2cbc2b28e6b0c4a189c0898e691cda1adc59a4083800a116c03c866b08ba110c227982509f202dc16188b480df001403c84290cd6116c22e80b300de110c0e5406f800a1174214806f00f202d4c3f866b08b600e400180150aa6020c089807f994e01fa089c74709ca226a041d06b2116083c62d407f80f2154c02580390006005402d8e69166a2cbc2b28e6b048e189c0c28e6680df0014c0680790cd6012c01c8003002a11c4070825f042a085c224826110ee1534835834108d2034c326811b077a1aac1658e628073001402c843b007201fc0404015809a0052036c06f1442284424e8a26802b05ac026806d002a020c7ad401580da044c3138d710d0a01e43139059002a45f40d585110356430c35b81b4822716b4089806d00f2480ca3f90591ae206ac342827d0d6e074a089c06d01063d6c30c92031ae1020e68f81cd134601e2036c02700ca01e429d804d1eba04042b2804f2a661ffc4008767010e044c2c6806d0b161284305860d08ba3d6c21180831675044e00295330ffe210c3fd90eb1a3e14ec121806b008a15542a98f5b2b7261b413f8af5055604e48ba8373016e0f7410841118d0a36ca083d37901e23ef207dcc3f1eb9038e24a8b448133485c002407981c60264915845700f204040228b7d020e1ebc5ab80e1210e03ea086ce6b2ee639b207dcb5716fa03ec0e88b730aea57d2083d59d164e46a2082c40d118a110204cc0e30a3e02643d7825f00f20404c458b568133026407141038c2a2262080c0052d6e4dcc2b840e380f21ebc00180e30cf211c40828101045a35bc6a095631acd040600281050f5e038c238867b00f2117c461860b0006040c6b794c5020104163d780e308e2117c03c8045020a1c0c989862a820b00145be87af01c611c433c867f00f2117c4618003020a35c46b786290aca359c2ca80ab055602d49b680df03a1041600287af01c611c433c807908be230c00182530d41040633f81010aca1aba081c0050c52230c001825f04a6264c4cf86a12b3a41ccad18987131626749dc83308203179ca9940fb800a4f1c86a40e3800a038c8d840f7893e126459b40e380f2117c461804b1ad20f5c94240e1800a018411880b481b33a141f78e8280d3294c0348a56815300142c08297159a561a052d7150009026622b932080f30014b8a80790a3e22348d891790a3201343d7804308fa12142158457013205fc06c80e1014a006c12f40a5800a5f9c002804d278e0b1428f80a5000a0d34054919d058e0cba054c67d16ad0296566840f0636467427b914c813301345db809908ae147c8bc811c813300149e382c5147a11c484393d3233a04dc22784f9016501e68d8920300f215b44954079800a) (q (ReplayFast.packedGroup 6 0xa082c1b3020901b622b806c8213199c08941078496064207ec2f71f7903ee0b5800881eb226400440cf819e0022079c09b2385028e35880a281e32c2c00040d9886e002206bc09b2aa1030626f835c817b0ecc7ad408180b2020203ec05900f902c607b89728157013407180a08137094c0044085802a365203cc0151b2d012602489a1012259dc727406b9cc239a41428e5e809301244d081490122393a033ce551cca05241ff4029811e1fac48440098012459c00480650002106421e845b08ba00a4080825f304a10443a6862a80ab0f540c44029814a0026014804d1cc200247408001000e0124b3b8e50800f001c43e400991f2000420c80652e32182c01490751966073474280092f4204247374029809a01540148001005614d480b402980aa00a409280668053347c02a81cd11f200a408480fa80531314014800080ab01547ac80010056405c03497a880ab4de4047805480d3050c099848680ab000420c8f5900aa050c099811480cf01340b380a08013000474297971d05000600a8000800f038c0ad8273016d00060008007000500060bc8000800f001c7d980650ee900060038fb3001201347ab8fb7000203c4001400180ce3ed42ca804d1eae001c7d98d5b039a04ac09f82ab30da18342b2883d15d648dc0b3808500023c7c73f81451c1e09442d8817d1f01019e00388911f65002683a8e7e800f002403380e31e3e01a47db8fff009a3d5c0c09529000e589a034c04d1eae029473f93790085019e0958003009a3d5c00493791cfe47b478f808d095e60940528fb52cf63eda004c06900ce39fc0448827102e1ddc0268f572802144c001813f001205049a382ab1f6e3c7c6b884510c26159408884af2be22e6c3e9853b0d6216c42c9887280d3019c73f88170eee3ed40268f572802000c0a08f1f23fe35c4901851f02963eda033c817304a3ed402691ed1eae564478f8513147e16c2024c1b3090e3a040a48e50808b05d48b9404382f2000a01fc51328020f4c3bd818121da019c05940398c2a01aa00dc9f113da12744fc40158072000c024801b008a010c74295330ffe1d9c400804f196232cc65681cd002a01e429d810f0222556c6b88e6f0a3e154c1eb8e8301b249fc2ca860d01561bbc1e884bb007e08ac28481770a0a09540c08e5109121ad405e80f4808b006c8f688af2b2216c403c8043304a22d42118165211641ac00a81b322ce220c5539099091e011422b851f03f635c40c4934918b10116845814300f200e4835923304fe609400d80150006117c305804500d2144c12783091a6e3e1c0ca8f10808b42540344043814a01e400d81cd009232cc4d192030b9201e4024801b002a00e4001810f1d06013c6b884a91cde155428b868520b23a0413e81f908dd006e01c80030036097c12980450086263a022c0390006006c129825f00f2108c4c6404388e600e4001801b04a6097c00a81b300f2041c9d580f9024642a4021834b132e10a44cd857b008a226200dc0390006094c00a81b300f214ec087923b0ee61d9c04d85130162164461386812756421c00d8fcd1332011622b80fc803701e429d80390006094c00a810f24761dcc3b380b10b16158c04d80450ee2455447f84c50ed61fe4024817b003654cc74740b1802a00e4001810f24761dc48aa809b11fe01e42a980490c2a186c30f84a705423a849018ea2808b005401c8003021e48ec3b89155013623fc28980790aa6153402280b10182309c59e80f30c3611c456b84a68163005401c8003021e48ec3b89155013623fc3b690eb00f2154c2a68555008a06cc29d93ab210e0cb45e38ad72a22129c227861b0b2616ec13f81ef22ea0c1415a409b802a00e403c854d0aaa06cc04d81072756421c5e3832d2a22030c02280b1307e1aac0ad40b1889e538c058813301ae09b48ba41078072000c00a810f00f203cc536893b128e174c2118943127a15ec24e8c2681e700e40018015021e094c49b40c1802a00e40018253021e01e491989368137459c00a80390006043c91d876b0ff21dcc3b3825300f2154c024853b01363a6c30d858b0ac605eca998e9c8137005401c8003021e48ec3b587f90ee61d9c12980790aa6012429d80c103ba3a8c04d95331d41030600a80390006043c91d87730ece094c03c853b0c36162c2b1817b0072000c00a810f24761dac3fc804f034e01e429d82530ee61d9c30d85910d0a1db487580491d4a3324663847f26ee1ac436c96910b81012601c80030092094c060848100f2012400a80390006009c07940c18092005401c8003004e01e406080f3820e154c9b480f2820f000c9bc90948183012400a80390006009c08395cb01820c2480b876d246e16ac51c41078c7a19ec25840c180f2154c01c8003039a005425b80f102e2009c7e093691471012600a80390006009c609803900f204e40608049002a000c6b181cd1346041a09cc0c10092005401c8003004e04e40c6876d246e4ffc7c194251f7504e60608049002a00e4001958301e7000c013808f27fe3eec00d8a388183012400a8039000601e48e1876d246e03042a98481039a06cc00180f3096e0cb4a6440f3804e16c451c92d504fe554409c8fc08093012400a8039000612042e492230b564fb40a184ed004e560c04b40c180f212cc2278531018212049c593768183) (ReplayFast.packedGroup 6 0x42638189fb0e0e01544fe40e7853a01fa060c01500163dba02fc051002a1c0c1d883ad00be1a3c0739063018221ec158405f8e0605841d881790e560dfc2e8810900be05aa0b0c39b0d3a05820bcc70300aa048c0868703027e01640598179030e160209fc035027d05e602c80b3006a005438183b1075a05e40bd818789f22ae4091417d80a218bc31c86e282f71c0c16985d10c5505e6028865d0d1e2c520bbc17713fa27ec38489f082ef05dc5258723146505de3858717146105d64b389530e1625920b3c70300fe035c20683a701d60d141a181670256026c1ab416b816602d427c8ab882cf03ac1a1840d071a05d4563934900a20054073906302c304bc0c4413f8d260d2c1a4807c80ff01fc09f89b880ff1c0c02ac05500fe1bfc22f86ed0bfa140c05b414180aa01fcc14413f8dde050409f89b308ae269a09fc7070e1a1c5409f40ef81de00640af412f825e057a0adc31b064e103a0a0c9ad13721c3c38b8709027f26d44d290c5136d03c600080f11d2a0a0c7cb40e58a863e2a02fc017001e017cbde94dd01c904ee087812082730a447a34137806e0d52099c01300d5044601b8110825700d403e412596360492090c0150016399208dc1db305103ae0ba840e81d300ec0b6942f0165035e0ba958680df104404083091329016e170911f0556011c05a404b81ee01bc05b402b8a221b32005c02b007a002c02680d71cd5002e01e808500164f6c3f990450fea1d9c23b804d014212bc01580092406016c73686850a22187c12285910d9a39a429d86b105d100f602580e9009603ac02680090afe1ddc3fc803d02c6059c0b780471eea1224a7940eb809a0024022c57f0ef61fc49ed8519009a00242bf877b21da1ddc3fc80130056525402280e9911a002a066c2430216536a042d7330049012e02680092bb615fa01ec04d0012004ca4a803d0afe1dec87687770ff200ac23b800b008b44047ba403b8096117c28c80cd007603ac0a18015302a0114c12804d06260c84a6e893d021e34943f58ca4808b033400a9815009600ec50c80eb039a0c7c18e8313010a117c8b38121131e011416c81d908120e944d44085807603ac0a18015010a33043f58d8c810b073400a9815009600ec50c861d0c2203ac0a180850fd6331c9018cca810b073400a9815009600ec50c861d0c2202149018d98807700ec066c059006a222a01dc01501d66054025831306420bcc17c803b008203a4a6e81d708bd00ee00a981506260c8417982f9009a5374074800f007602cc0c0811b08ee32e40668d248237073465e8d4703d234a2075c04d01d501160e6804b143201144c740eb802a6054189832105e60be407380eb29ba00d2030c061023602d208fc037023e0442029c0530a19049e0898111822201f206fcc091e4502b625793b7029206049e880590165028e1a594dc808b0b744f64025800e0134028817f247e0094022805901660604041815f002a0404559879f0aca3a7473593b71cb5020e09188832599011600a804d00a248fc0418ff70146043c02280ad0266002409c8e971d12395446787a5229e28fc09d8136815b043c00a8e811cae3a2c74988cf00564ff43d3404580a2020c051810f009a05fc91f85131d02011474540a39fee0054026923f1cce398c0508e650d1a12bc05694590d621aec209850f1cda39a448b8629286e1d6a041c015009a01440bf923f004a020c526810f1cce0284732868d095e11dca2c8aad0932128c557846d156d020e0288015009a05fc91f8025024e2aa409f94dd010629fc051812b0376147c55840a382fe48fc7338e630142399423b80ad155a037c051413f809a05fc91f834701362a12093c127024904ae20688f115510096012805180a2547403bc0150a5901462598059024614640b2816d225200d403b811300a200744434077a8fe048c444804b09661464894805902da02cc0b2803500fa03849e9816104e2062c1a4802301a60f02012c04d247e05fc03b8025024e103409581250a3e04fc0878a510a26480c74e413f809a480c735412b809a016401a816d22e610241a0807c804b01dc0128059028204ac00a813e8283057c72d413f80b202cc0c0804d02be39ac9db8e96825701640af8e9c804b01340bf923f027e00947408e8b1cce0fac0878a4e804b01dc02680150256398c0508e651cd602b436080251cd104fe026817f069e005409f816529ba0cf40958e630142399405180ac8257002400a804d02fe48fc095851302722af41f58e88827f0134085817f247e3a0474580451ccd01de026817f247e01dc74080111d16399c087804587d60112092c34329b901160268935008a254a03bc015009a05fc91f8077024a04cc7348e631cca11dc2d0844f268e103473686bb07da2b040608aba8273070c9e884af1ca504ce289804d247e05fc03b812512b604ae28f8104824b01347308e83268e35c4478840d0bc61a1455f4077809a48fc2ca81250002398403b8e50824b005402681251cc6028473284af08ee17ca092c595002a04947448e5300ef114403b41258a26093412084af08ee3952091c059016903fe02c803501fe02d2032c06504c10486032825a8103019412f40038102000a03ec07d0005047e09080028227047c001411184b2000a019c033000500d601a8002806f00dc001405980b2)))) (q (q (ReplayFast.packedGroup 6 0x36003801900be09fc077802b009a012c0a1800f002e02fc0248031005e11dc00680de809302fc02f802b009a01ac7378e851d0611dc2a383f4802f014402c80b30302017c015804d0266268403480ad00ad003e028805f0056001c00c804d001204cc024805100be00640038165005601340048133134214541f9805d00760a0c034828b29aa06046a68f17021602cc05b809910c2005c007830322c1012e02f8007003209fc077804b00be00ac02e8005009a09fc3818053016605b40c080dd00fe04fc04183df0829020e07580d7068604aa03fc05100be00ac004800b134201a40a480579cb20a14727405380a20164004800b1342054c0a48e59204e393a025c70300aa0014026870325e2020c0ba401980be0014015804d04fe005438180f110e2168443d80b100960d6413d80dd003204c4059404b8056005402f80f1000a09fc2d085db0e06015400080610096092c82c8005082a0014015934306ad012e028801500be00ac0788871016200ec030800504fe16842ed863b02ca0cbc3818055009a39cc7ca8115006e10549788343071e056413d40378e064162015c05700a6017c13f803b00c2012c0158679006e055c1a4822080571c0c02a80050056105202bc05300be09fc002870300ae015420a80eb01ae23aa02bc05300be09fc381821c80a70014381805500561c9a01bc679067e055a015c703008200ac02680d680571c0c02f827f22ea0ce402680ea800b014c02f827f0056013400281ef00c241ec01d8121194e00da002c7030076017c13f8061005607bc02b805320f600140048cb3006f016409180370166049c398405780a20c94193831501ee04f4ae186e8800b01441f9805f04fe00ac83d804d0e06015cb99840d0dd2364c43d8005026a254a02bc05100be09fc0778703213a00ac83d810500a200ac1ad804d0e065884a4280d72186353c1bf405380a2017c13f804d0d621c0c03f80090026022c02b80690a2a296c0c084ab016e03bc43d80f7047e4274029405780a2013402f807f0012004c1f9828b04fe00ac83d870301de07bc0558057020a132c0d88d9311aa185c1c885cd13ed015e028800523921ba2002c0510286364c43d80572a6e0d8c9638faf000902ae028804d00be01fc004801307e609fc015907b0e0602ac20686e9020a254c6c9813510f502ae028807f0012022c02694470efe1f1402f827f01de004c1f9802b20f61c0c1ad80ab1b2645dc07e86e30556185c33286692e1e0b92045c05100be01fc0048287009a004c1f9828b005607dc00a808b1f8e3f6c15b8d93022e02ae1ce839112a5022e02f807f00120134702801280ff017c13f802b20f6013400a80590166060403f800101b6022c0a98ba30f4a320405581631a1102ae01d80a780b202cc01b8123026e049c04c408b80a200440778fdc80ff017c13f807f011603bc05f408b80be013403f808b07e6005438195a30156145c05340ab80a219fc0ad972f0511029e028802b00fe017c026808b07e602ac01b805901661c0cad1802f030209fc05781c9014e1e943f78163146d02be08584a100fa035c4fc40ab80b202cc0c0816d006e00ec43787f322aa0724085807d0222038409b832e811701440098f5880ff0164059807f08ee144443080aa80ff1ac428a8153198a054ca29406982a60baca23402b80be09fcaa9802a806304e405e402b80a2017c13f80ef0d62022c034807f1d0a39bc740803108ee00ac74186f9277d00ae43d84ab005501fe02880690116017c13f80ef009a1ac4381807f10f612ac05780310056399c74e85170c2e004409d8189024a309a057c0511cbe39d473c851707e611dc30b84d317ee207a03fc05100d2022c02f827f01de013435880150e06017411f817d00d6268403f8477015e39dc73c80c9309a0fd2064c051028605247278bb920ae0d64334844d0dd502be030805f007600c4048828500b202cc05781430292396401a80c32f7a0552057c4770a2e4f2c26d406980be09fc077808b019201a402686b1015e00243af80be80d3014402686b100be01a409997b7134101a602880688193022c017805f04fe03bc02686b1007621ec25580e7019201442d086b104fe0a1c14180132f6e05146a48f8d0fd23c52073c02f009a1ac402f80af0193002401580bf80a200447de40af80a20a0c00994472f6e1df47cf915529d60042045c051009a1ac402f80150002036c078887107e621ec04582831f2a145c6c38153017e016427c80b28117017c13f80ef002a013402f80db0a2e1ac438195a3002a1a1474b870302021e7cbb980c90115020e1a280ea80bf013402f407f80a21c1202fc05100fe1c0c0b3805f0536015404190b90d3e1b9c32e837e81071c0c02a808301ce002420a80af0e2241a408482dd0e422672057c0af0829039e02c8187016502be22b870320d200245068a0f0e16094c58e408385361c0c057817680bf059c03f805f010502be02890b908bd020e028803b0e0605940c2817f247e039c0918035027e020c097814105521ba4093862b013219ec057414180b202cc381814110f613e40bd858081cf014400a870300121104082800b11c5017e0b3807f2e6605e402f80e702c205ac0c4c00907e615f20b5c051002a002c090868d01423daca19811713b5058600480150c3a04241f9800b1ed9) (q (ReplayFast.packedGroup 6 0x405c3b687ef246e023c97c94bd288e107c13f814f0a7600fc02481831f41005e0288017004e008c0268009005e3dcc80b876d246e080ca5e94470052129a017c051005e002400b84ed00460134baa92c0805f00bc01880510046005c4128fba806301440178023009a005c9aa853b290a00c44128f728063000c02880171b0e07a47ce402f80120144011804d002e132c0a180270052024ca4a877f0ef611cc3db90ed2a4203b47a781531f3900a602884cb011e02f40a991c91341008e00a8023009a3db2011c051002a000c00b8d871fb5005e0028015002e002405291670822094c04080291fc601c4315802316b100a600a8017001202948b380291fc205740814029802a000c00b916701020024129804d003a054405a82ab004603d422b8029017a3d3c16f90150f7d00a60288015002e459c040800904a601bc0178992804701440268017001202948b383c90c2a3de40488fa2803b000c22e845b0ea62c7200bc051002a3a540058e9b010a003e0568e58800700f400b8035003a003c01e8003002e008c1f59347007600040918029004a480c05f801f006e0172014c0510002358c6b38cb305265b42011c03d268e005c02c800f000602cc2d8803d004600a402881b3004a038c0a784ed248100a602880350246016401d8015036603fc15480c3024e018401b817f247e03a433c972f12b1008e01a801da0fe027c8b380ff00c2034406980cb0a3e04ac12e83490781005e007800300120fac01e81b322be002400a860b0c52598c0189167003a13b404d8016803b0054744813b019d005e00488650efe1dec3e290ed00b5000e028803d002a003cac88041000600240408253002e182c3148411132a614403a940102a61dfc3bd87c521da016c028807530a203c423b8028802f0104001808107ce002416880f504a600f400a801700a615ec08e899702321d5a00bc0030082020400e801707ce003c00482d104a606cc13389890046018c07c80a28047000c00e8017001e00241f483e7037a20541d583b1130e0ccc4ce401d80120b5c16d8998802f2c0c004400380b202cc01a8123008200f401d801507ce0f3c0308411000618bc369830b076e008c00e80d30e621a2400b4023806a016401180ff04de0ed2001c041002a00f41e7841102460434001831b022604ac1318d690a3e00d4091805900760f5c32680c5052a0f12001c69100a20054030803b00b202cc09180350082097403e86e52e5e000c074803d07ce147c03696d8808300f401d801500820f3ca42805500b2048c09381690c5e5b5202ad62100c200f400a8065068e147c296800f038224ea029c00913360b745204045a97a1dec3f890ed004e388c97b841d019a1d9201fc6292a0100f600788f12b2200fcb99803c807f01440028d71001e00544789591009201140258f9b05063f7c029810f049200fa029c0051ae2003c00a88f12b220124022804b1f36016409180b30556445430598730c2a3f940ed845e809700140288d71270a4ce47d04049800a01446668d9b270a369a022c045007602e2022c00f11e2472400788f100a20014ac8803b002a00f40228fdf1b364de40534045800a01446b893852bae3fa201ec051000a005474c8e9f015a3972018c4a7001202042088253132a1504072402f8a2601d200bc6d30ce1003e026800f005e005cac88120802f005c009802f002a00c4896877b21da00f49758f4a807b005c009802f225a1dec876800f2ce24932018c03d005f005c007802f00620014022801300b202cc091803b02360f3c69c8f7d020e00dc7a94045800a00541e78f708063005c0178015001e00c47b680438026048c1558015021a3dbc21f853b290a35d2018c02f0246010c086803080872da400b403180a200447ba402f800a003c0108e6d002a3994091801700564d1c734402b80a2399c0a3810d1cd5005e0078009002e3984010c0332a49005e02880171eb63d64000847721a23d1c41291c90229005e00293471ae1003e002800f1ae24d1c7ad85b1002e39841498d1f0012010a00bc0510b623d647ad86c1001200040199167013e02747a3827f028607f2007c017001e00840b8802b005e0114090402fb04a00c40248051000a00bc28f8f768093001428f8f7c8063001428f8f7a805f487c96188328057001401080150a3e3dc2010c017002a579a00bc00f00b2005c0108015005600c40af80431a5e349c69a802f0c224e4a021c08f024600ec00a8037055210446bb89ae806f00d402c812702d100c60288059006100ae0288059005600c6008815f1ee900ae00a802100563db4734916702e23d3c0838f7880570164059818102460054012803322ce027c04e801901fe09a40a180a10176113c257812909f21e5c22f88371aee01ea00cc0590166048c019809f013a09a4098844e802f003c00b98250049005e0288017002205c47ba4017802e001400a93471ee1005e00996d0801f00140e7800f002e4d1c253401780863d9c00b8e6300260054b828f60802f005400b8f60801f00547b0800f002f6094253916702e23d24b268f66801f00540058f60801b014400a800b1ed5001602f827f2aa6017c002802b04fe1c0c00685a100aa176c00780090102094c01b8356801f0034002805f04fe16842ed887b0e06015402680590166416427c80830b01) (ReplayFast.packedGroup 5 0x2d48b39083007e020c28998250032028c03880c308c6017a002c0170012003403d8029007e001404180a9023e0262002c01d005200fc011807d0a2602dc3d2923719024c6c02f91c9000900a600e802300fa03140168283012e1df48aa804d0106144c05b4023801601f40a9814d010605cc02f401d8302005a00dc2ab0019005e00580b2801b0024091400b80b2002600680090016006c00e88650ef643b400b92eb007d007600d800b0012003400e8041204e009a00ec01d00160024011800d2b2204b200ec00b0072029400e90830105007600d800b0012003402680552c9a019200dc00b0036007400685ad0016008c42e809101550076004800b003a10340d9803a803b002c00dc307003a006c026808280370024006801b0516011200ec0290037459c00580390092009a005c01d00360124005401b8a3e013400e9203008e122400d401d80ee00248b382530102007200dc16f0036002400688650eee0224026802326f20b24060401b801a008c090804900c6006c017808d095e114405d8595101901260cd8022808f011c00680230052021401780732bc611442ca8914808f0134004800d01820bb4090403b801a16b4ae6861b0072459c052862b01e900e6005802680534de4011c009001a16b4ae680170136459c05280750072024a00bc04f01b2003600b800d304a00ec011810f0a2600a49ed87f30fee455404380692676060402380b28053008c01d8009004e03cc3b8915511fe0f3c014403bb04a002c0908b13004d005600a8048806f00ec01b4051802a03c200dc051002a019a001c0030035033600a879e80e70054039401180a20042065c051002a045a002c005161101d600a805100e9032600a8d76818b00146b840c3802a61ca038c015000a01c205fc01500a25cba05ec0510995026601d80988177000c92540b980a205fa05bc003038d02d600281ce8163001475140af802a3a52055c00313f5029e00a8410814700540028fe28143014474e409b80a20054749409380a200547ee409180a21ba2045c0151ed9020e00a80051ee101fe02880151fb501f600a8051000a3f7a03dc005002a366a037c0151b2101ae00a80511b1101a600181c880cb00147be4063802a395202fc005002a3ce202dc0151a11015e00182e280ab00147a94053802a01447ca4041800a39ea01fc015000a3e6a01ec0051a7100c60028ea4805f005474b4029802a3a22013c015000a3a62012c0051999008e0028051304a3a7c1e78024801b0134006937901f50036047800d002e001400a80510012009c80b876d246e080c0118fc7079e3f7a011c015000a014401d8009004e))) (q (ReplayFast.packedGroup 4 0x17404c8113060604ac1a483c108e621bc3fb8781002602f4a234013802e029c2a089408023001433f8679017e147c22d806d08bd003e0088013001e016c002800300d6147c901814b00f1004e0088013239e000a009c003001a0a2c086800f000235bc00d83828023005c0018011001e01bc0638d0f1ace013405680128023000c00b800f00de031c026801f1a5d003e0068009006d002e0478003801a001400580090a3e003c019809d013e459c13280ff00c20354069812b268609741a48002801f002c00b801b0022058c00c800f019a0004057802f00c6186c228808d1a75003e0058017003200440b1804d004600840078e688047002c0088163009a39840568e508043002c006801102c601340158147015a396a00cd2030009004600580090022057c0504017a68e001200ad0b3016d00160068009009a00640478005006e005401e40058032005c002804d0096015200cc00d0012005c01a80190082009401b40178012005c0198018802f00340868005018a008c2d0801708be182c010821f00610086062828300360314010877f0f8a015a011c1f7000a0314038802305060bf43fb87810041008e00280c5016259340184021a97a001200bc1cb002d00660068017021a609404f862b04d2072c22f4005801201f400280270042) (q (ReplayFast.packedGroup 2 0x2c00b80030036003c002800100a2032c004807f00a6092cc3340098016005c0018009000a032c00780510002029c006808b0192010c00b800b055202e454c400d8006007428980150129001600b8003001e0014006847700ea491a006d49500050016005800d000a000c00b80090022003c01a81650a3e) (ReplayFast.packedGroup 0 0x7009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39994 : (runProg 6 (evenMask 217) (s39994,get4 s39994 0) p39994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h104 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u104 (R u101 Z1986 101) 104) 111)
  have u40 := (R u104 Z2011 104)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s39994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z905,(R (R (R Z4860 u8 8) u36 36) u72 72),Z905,Z905⟩,⟨Z1644,(R Z5784 u36 36),Z1644,Z1644⟩,⟨(R Z2853 u103 103),(R Z6794 u88 88),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4020 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1106,Z5067,Z1106,Z1106⟩,⟨(R u74 Z2161 74),Z5990,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z3052,(R Z6976 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z554 91),Z4600,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,Z5323,Z1344,Z1344⟩,⟨(R u111 Z2420 111),(R Z6247 u88 88),(R u111 Z2420 111),(R u111 Z2420 111)⟩,⟨Z3259,Z7293,Z3259,Z3259⟩⟩,⟨⟨Z724,(R (R Z4783 u8 8) u72 72),Z724,Z724⟩,⟨Z1519,(R Z5469 u36 36),Z1519,Z1519⟩,⟨(R u52 Z2658 52),Z6525,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3380,(R Z7502 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,(R (R Z4876 u8 8) u72 72),Z931,Z931⟩,⟨(R (R Z1737 u33 33) u38 38),Z5815,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2883 u40 40),Z6837,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4148,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1138,Z5112,Z1138,Z1138⟩,⟨(R u44 Z2239 44),Z6040,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3137 121),Z7034,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z608,Z4680,Z608,Z608⟩,⟨(R u91 Z1385 91),Z5366,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u104 Z2470 104) 111),Z6306,(R u111 (R u104 Z2470 104) 111),(R u111 (R u104 Z2470 104) 111)⟩,⟨Z3279,(R Z7337 u88 88),Z3279,Z3279⟩⟩,⟨⟨Z758,(R (R Z4799 u8 8) u72 72),Z758,Z758⟩,⟨Z1538,(R Z5548 u36 36),Z1538,Z1538⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6665,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3465,Z7556,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3823,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z985,(R (R Z4898 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 Z1880 37),Z5852,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2939 121),Z6890,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4352,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1189 85),Z5146,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2320 101),Z6090,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,Z7076,Z3178,Z3178⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4745 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1425 91),Z5388,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2553 52),(R Z6356 u88 88),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3301,Z7395,Z3301,Z3301⟩⟩,⟨⟨Z796,(R (R Z4821 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1554 27),Z5675,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2779 u38 38),Z6721,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3547,(R Z7685 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z5013 u36 36),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5956,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2975 121),(R Z6934 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4516 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1224 u8 8),Z5183,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2362,Z6131,Z2362,Z2362⟩,⟨Z3204,(R Z7117 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z701,(R (R Z4764 u8 8) u72 72),Z701,Z701⟩,⟨(R u85 Z1493 85),Z5409,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2593 u116 116),(R Z6471 u88 88),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3319,Z7434,Z3319,Z3319⟩⟩,⟨⟨Z826,(R (R Z4844 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1596 91),Z5749,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2811,Z6765,Z2811,Z2811⟩,⟨Z3602,Z7766,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z910,(R (R (R Z4864 u8 8) u36 36) u72 72),Z910,Z910⟩,⟨(R Z1653 u88 88),Z5796,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2858 u103 103),Z6803,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4036 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1110,Z5081,Z1110,Z1110⟩,⟨Z2170,Z6020,Z2170,Z2170⟩,⟨Z3091,Z6982,Z3091,Z3091⟩⟩,⟨⟨Z560,Z4616,Z560,Z560⟩,⟨Z1351,Z5331,Z1351,Z1351⟩,⟨(R u111 (R Z2432 u103 103) 111),Z6256,(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,⟨Z3267,Z7301,Z3267,Z3267⟩⟩,⟨⟨Z729,(R (R Z4787 u8 8) u72 72),Z729,Z729⟩,⟨Z1526,Z5488,Z1526,Z1526⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6548,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3386,(R Z7511 u88 88),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R (R Z4883 u8 8) u72 72),Z935,Z935⟩,⟨(R Z1760 u102 102),Z5832,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u104 Z2899 104),Z6846,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z322 u8 8),Z4176,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1147 u88 88),Z5127,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6046,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3144 121),Z7054,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z640,Z4712,Z640,Z640⟩,⟨(R u91 Z1390 91),Z5371,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2477,Z6326,Z2477,Z2477⟩,⟨Z3283,Z7343,Z3283,Z3283⟩⟩,⟨⟨(R u111 Z765 111),(R (R Z4804 u8 8) u72 72),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1542,(R Z5588 u36 36),Z1542,Z1542⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6701,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3472,(R Z7633 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,(R (R Z4902 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u101 Z1898 101),Z5860,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2943 121),Z6899,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4412,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1199 u88 88),(R Z5154 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2335,Z6096,Z2335,Z2335⟩,⟨Z3192,(R Z7083 u88 88),Z3192,Z3192⟩⟩,⟨⟨Z675,(R (R Z4751 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1429 91),Z5394,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2573,Z6380,Z2573,Z2573⟩,⟨Z3305,Z7400,Z3305,Z3305⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4825 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1564 27),Z5705,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2784,Z6730,Z2784,Z2784⟩,⟨Z3563,Z7694,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3883,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1072 85),Z5021,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2100 121),Z5966,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),Z6943,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4544,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1254,Z5189,Z1254,Z1254⟩,⟨Z2371,Z6147,Z2371,Z2371⟩,⟨Z3208,Z7126,Z3208,Z3208⟩⟩,⟨⟨Z705,(R (R Z4768 u8 8) u72 72),Z705,Z705⟩,⟨Z1502,Z5416,Z1502,Z1502⟩,⟨(R u35 Z2606 35),(R Z6485 u88 88),(R u35 Z2606 35),(R u35 Z2606 35)⟩,⟨Z3341,Z7443,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4848 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1614,(R Z5761 u36 36),Z1614,Z1614⟩,⟨Z2821,Z6773,Z2821,Z2821⟩,⟨Z3615,Z7841,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z918,(R (R Z4868 u8 8) u72 72),Z918,Z918⟩,⟨(R Z1658 u88 88),Z5803,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2863,(R Z6819 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4084 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,Z5085,Z1114,Z1114⟩,⟨(R u44 Z2224 44),Z6024,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z6991,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z584 44),Z4640,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u27 Z1377 27),Z5340,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2447 44),Z6285,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3271,(R Z7308 u88 88),Z3271,Z3271⟩⟩,⟨⟨(R Z749 u47 47),(R (R Z4791 u8 8) u72 72),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1530,Z5495,Z1530,Z1530⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6560,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3441,Z7520,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z967 91),(R (R Z4887 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5843,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R u121 Z2931 121),Z6873,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4240,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1157,Z5131,Z1157,Z1157⟩,⟨(R Z2299 u47 47),(R Z6055 u88 88),(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3158,Z7062,Z3158,Z3158⟩⟩,⟨⟨Z648,Z4728,Z648,Z648⟩,⟨(R u27 Z1395 27),(R Z5378 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2519 121),Z6341,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3291,Z7352,Z3291,Z3291⟩⟩,⟨⟨Z771,(R (R Z4808 u8 8) u72 72),Z771,Z771⟩,⟨Z1546,Z5606,Z1546,Z1546⟩,⟨Z2762,Z6710,Z2762,Z2762⟩,⟨Z3489,(R Z7642 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u52 Z1007 52),Z4914,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5864,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2949 57),(R Z6920 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4456,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1206,Z5172,Z1206,Z1206⟩,⟨Z2348,Z6106,Z2348,Z2348⟩,⟨Z3196,Z7092,Z3196,Z3196⟩⟩,⟨⟨Z685,(R (R Z4756 u8 8) u72 72),Z685,Z685⟩,⟨(R Z1469 u21 21),Z5400,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2585,Z6394,Z2585,Z2585⟩,⟨Z3309,Z7409,Z3309,Z3309⟩⟩,⟨⟨Z809,(R (R Z4831 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1571 27),(R Z5715 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2794,(R Z6736 u88 88),Z2794,Z2794⟩,⟨Z3574,Z7721,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z3976 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1081 85),Z5033,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z2112,Z5972,Z2112,Z2112⟩,⟨Z2998,Z6948,Z2998,Z2998⟩⟩,⟨⟨(R u27 Z522 27),(R Z4560 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5199,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2379 u102 102),Z6162,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3232 u47 47),Z7135,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4773 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1507,Z5432,Z1507,Z1507⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6489 u88 88),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3355,Z7452,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4852 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1623,(R Z5771 u36 36),Z1623,Z1623⟩,⟨Z2829,Z6779,Z2829,Z2829⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3743,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,(R (R Z4872 u8 8) u72 72),Z925,Z925⟩,⟨Z1712,Z5809,Z1712,Z1712⟩,⟨(R u52 Z2870 52),(R Z6828 u88 88),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z290,Z4100,Z290,Z290⟩,⟨(R u85 Z1128 85),Z5096,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2230 44),Z6028,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3112 57),Z7000,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z596,Z4664,Z596,Z596⟩,⟨(R u91 Z1381 91),Z5354,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 (R u104 Z2463 104) 111),Z6292,(R u111 (R u104 Z2463 104) 111),(R u111 (R u104 Z2463 104) 111)⟩,⟨Z3275,Z7318,Z3275,Z3275⟩⟩,⟨⟨Z753,(R (R Z4795 u8 8) u72 72),Z753,Z753⟩,⟨Z1534,Z5507,Z1534,Z1534⟩,⟨(R u37 Z2708 37),Z6566,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3456,Z7529,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z977 91),(R (R Z4891 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5848,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u121 Z2935 121),Z6885,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4292,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1174 u21 21),Z5136,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2311 101),Z6062,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3173,Z7068,Z3173,Z3173⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4740 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1421 91),Z5383,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2537,Z6348,Z2537,Z2537⟩,⟨Z3295,Z7361,Z3295,Z3295⟩⟩,⟨⟨Z784,(R (R Z4812 u8 8) u72 72),Z784,Z784⟩,⟨Z1550,Z5661,Z1550,Z1550⟩,⟨(R Z2774 u38 38),Z6716,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3496,(R Z7651 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,Z4957,Z1029,Z1029⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5871,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u57 Z2955 57),Z6929,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4480,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1214,Z5177,Z1214,Z1214⟩,⟨(R Z2354 u38 38),(R Z6122 u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3200,(R Z7108 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4760 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1481 85),Z5404,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2589 u116 116),(R Z6454 u88 88),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3313,(R Z7428 u88 88),Z3313,Z3313⟩⟩,⟨⟨Z819,(R (R Z4838 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1586 91),Z5737,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2803 u102 102),Z6745,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3589,Z7732,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z181,(R (R Z3996 u8 8) u72 72),Z181,Z181⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5045,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2148,(R Z5982 u88 88),Z2148,Z2148⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6957,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4584 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5317 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u111 Z2412 111),Z6234,(R u111 Z2412 111),(R u111 Z2412 111)⟩,⟨(R u111 Z3240 111),Z7162,(R u111 Z3240 111),(R u111 Z3240 111)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4778 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1513,Z5452,Z1513,Z1513⟩,⟨(R u52 Z2651 52),Z6510,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3373,Z7486,Z3373,Z3373⟩⟩,⟨⟨Z896,(R (R Z4856 u8 8) u72 72),Z896,Z896⟩,⟨Z1629,(R Z5776 u36 36),Z1629,Z1629⟩,⟨Z2837,Z6787,Z2837,Z2837⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R (R (R Z4861 u8 8) u36 36) u72 72),Z906,Z906⟩,⟨Z1645,(R Z5786 u36 36),Z1645,Z1645⟩,⟨(R Z2855 u103 103),Z6795,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z191,(R (R Z4024 u8 8) u72 72),Z191,Z191⟩,⟨Z1107,Z5073,Z1107,Z1107⟩,⟨(R u74 Z2162 74),Z6006,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u52 (R u44 Z3066 44) 52),(R Z6979 u88 88),(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨(R u91 Z555 91),Z4604,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1345 74),Z5324,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u111 Z2424 111),(R Z6248 u88 88),(R u111 Z2424 111),(R u111 Z2424 111)⟩,⟨Z3264,(R Z7295 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z725,(R (R Z4784 u8 8) u72 72),Z725,Z725⟩,⟨Z1521,(R Z5470 u36 36),Z1521,Z1521⟩,⟨(R u52 Z2660 52),Z6526,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3382,(R Z7506 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z932,(R (R Z4878 u8 8) u72 72),Z932,Z932⟩,⟨Z1752,Z5816,Z1752,Z1752⟩,⟨Z2887,Z6838,Z2887,Z2887⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4152 u36 36),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1139,Z5115,Z1139,Z1139⟩,⟨(R u44 Z2242 44),Z6041,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3138 121),Z7035,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4684,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1387 91),Z5367,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 Z2471 111),Z6308,(R u111 Z2471 111),(R u111 Z2471 111)⟩,⟨Z3280,(R Z7340 u88 88),Z3280,Z3280⟩⟩,⟨⟨(R u111 Z759 111),(R (R Z4801 u8 8) u72 72),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1539,Z5556,Z1539,Z1539⟩,⟨(R u101 Z2738 101),Z6666,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3469,Z7564,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3824,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z989,(R (R Z4899 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1881 37),Z5853,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2940 121),Z6891,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4356,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1190 85),(R Z5151 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2322 101),Z6092,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,Z7079,Z3180,Z3180⟩⟩,⟨⟨Z671,(R (R Z4746 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1426 91),Z5389,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 Z2554 52),Z6358,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3302,Z7396,Z3302,Z3302⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4822 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),Z5677,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2780,Z6725,Z2780,Z2780⟩,⟨Z3548,(R Z7686 u88 88),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3880,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z5014 u36 36),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u57 Z2067 57),Z5958,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),Z6935,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4520,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1225 u8 8),Z5184,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2365,Z6132,Z2365,Z2365⟩,⟨Z3205,Z7118,Z3205,Z3205⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4765 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1496,Z5412,Z1496,Z1496⟩,⟨Z2594,(R Z6472 u88 88),Z2594,Z2594⟩,⟨Z3321,Z7438,Z3321,Z3321⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4845 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1597 91),Z5750,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2813,(R Z6767 u88 88),Z2813,Z2813⟩,⟨Z3603,Z7767,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,(R (R (R Z4865 u8 8) u36 36) u72 72),Z911,Z911⟩,⟨(R Z1654 u88 88),Z5797,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2859,Z6804,Z2859,Z2859⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4040 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1111,Z5082,Z1111,Z1111⟩,⟨(R u44 (R u35 Z2172 35) 44),Z6021,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z6986,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z565,Z4624,Z565,Z565⟩,⟨(R u74 Z1352 74),Z5333,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u111 (R Z2433 u103 103) 111),Z6272,(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,⟨Z3268,Z7304,Z3268,Z3268⟩⟩,⟨⟨Z732,(R (R Z4788 u8 8) u72 72),Z732,Z732⟩,⟨Z1527,Z5490,Z1527,Z1527⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6557,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3388,Z7512,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z941 27),(R (R Z4884 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1761 u102 102),Z5837,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6847,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z323 u8 8),Z4180,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,(R Z5128 u36 36),Z1148,Z1148⟩,⟨Z2276,Z6048,Z2276,Z2276⟩,⟨(R u121 Z3149 121),(R Z7056 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z642,Z4716,Z642,Z642⟩,⟨(R u91 Z1391 91),(R Z5375 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 Z2481 104),Z6328,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3284,Z7347,Z3284,Z3284⟩⟩,⟨⟨(R u111 Z766 111),(R (R Z4805 u8 8) u72 72),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1543,Z5591,Z1543,Z1543⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6702,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3473,(R Z7637 u88 88),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 Z1002 52),(R (R Z4903 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1899 101),Z5861,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2944 121),Z6900,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4416,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1202,(R Z5155 u36 36),Z1202,Z1202⟩,⟨Z2341,Z6098,Z2341,Z2341⟩,⟨Z3193,Z7084,Z3193,Z3193⟩⟩,⟨⟨Z679,(R (R Z4752 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1430 91),Z5397,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2574,Z6390,Z2574,Z2574⟩,⟨Z3306,Z7401,Z3306,Z3306⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4826 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5709 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2786,Z6732,Z2786,Z2786⟩,⟨Z3564,Z7695,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3886,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1073 85),Z5022,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u121 Z2102 121),Z5967,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2980 121),Z6944,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4548,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5190,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,Z6148,Z2374,Z2374⟩,⟨Z3209,Z7127,Z3209,Z3209⟩⟩,⟨⟨Z707,(R (R Z4769 u8 8) u72 72),Z707,Z707⟩,⟨Z1504,Z5417,Z1504,Z1504⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6486 u88 88),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3351,Z7447,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z840 1),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1620,(R Z5763 u36 36),Z1620,Z1620⟩,⟨Z2824,Z6776,Z2824,Z2824⟩,⟨Z3620,Z7842,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,(R (R Z4869 u8 8) u72 72),Z921,Z921⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5805,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2864 52),(R Z6823 u88 88),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4088,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1115,Z5086,Z1115,Z1115⟩,⟨(R u44 Z2226 44),Z6025,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z6995,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z585 44),Z4652,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1378 91),(R Z5342 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2448 44),Z6286,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3272,Z7310,Z3272,Z3272⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4792 u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1531,Z5496,Z1531,Z1531⟩,⟨Z2700,Z6561,Z2700,Z2700⟩,⟨Z3443,Z7521,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z970 91),(R (R Z4888 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5844,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨(R u121 Z2932 121),Z6881,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z4244,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1158,Z5133,Z1158,Z1158⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z6056 u88 88),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨Z3166,Z7065,Z3166,Z3166⟩⟩,⟨⟨Z650,Z4732,Z650,Z650⟩,⟨(R u27 Z1397 27),(R Z5379 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2523 121),Z6342,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3292,Z7356,Z3292,Z3292⟩⟩,⟨⟨Z777,(R (R Z4809 u8 8) u72 72),Z777,Z777⟩,⟨Z1547,(R Z5615 u36 36),Z1547,Z1547⟩,⟨Z2764,Z6712,Z2764,Z2764⟩,⟨Z3491,(R Z7646 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3861,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u52 Z1008 52),Z4943,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5866,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u57 Z2951 57),Z6921,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4460,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1208,Z5174,Z1208,Z1208⟩,⟨(R Z2350 u38 38),Z6110,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3197,Z7093,Z3197,Z3197⟩⟩,⟨⟨Z686,(R (R Z4757 u8 8) u72 72),Z686,Z686⟩,⟨Z1470,Z5401,Z1470,Z1470⟩,⟨Z2586,Z6398,Z2586,Z2586⟩,⟨Z3310,Z7410,Z3310,Z3310⟩⟩,⟨⟨Z810,(R (R Z4832 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1580 91),Z5734,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2797,Z6737,Z2797,Z2797⟩,⟨Z3575,Z7722,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z175,(R (R Z3980 u8 8) u72 72),Z175,Z175⟩,⟨(R u85 Z1083 85),Z5036,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2117,Z5974,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6949,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4568 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5279,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2380 u102 102),Z6164,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3233,Z7136,Z3233,Z3233⟩⟩,⟨⟨Z711,(R (R (R Z4774 u8 8) u36 36) u72 72),Z711,Z711⟩,⟨Z1509,Z5436,Z1509,Z1509⟩,⟨(R Z2646 u99 99),(R Z6490 u88 88),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3357,Z7476,Z3357,Z3357⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4853 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1626,(R Z5772 u36 36),Z1626,Z1626⟩,⟨Z2830,(R Z6781 u88 88),Z2830,Z2830⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,(R (R Z4873 u8 8) u72 72),Z927,Z927⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z5811,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u52 Z2872 52),Z6829,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4104,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1129 85),Z5099,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2233 44),Z6030,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3118 57),Z7024,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4668,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1382 91),Z5361,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 Z2464 111),Z6296,(R u111 Z2464 111),(R u111 Z2464 111)⟩,⟨Z3276,Z7319,Z3276,Z3276⟩⟩,⟨⟨(R u111 Z754 111),(R (R Z4796 u8 8) u72 72),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1535,Z5535,Z1535,Z1535⟩,⟨(R u101 Z2729 101),Z6568,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3458,Z7530,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3818,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z979 91),(R (R Z4894 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 Z1857 104),Z5849,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2936 121),Z6886,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,Z4300,Z406,Z406⟩,⟨(R u85 Z1186 85),Z5139,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6064,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨Z3174,(R Z7070 u88 88),Z3174,Z3174⟩⟩,⟨⟨(R Z666 u69 69),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1422 91),Z5385,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,(R Z6353 u88 88),Z2541,Z2541⟩,⟨Z3297,Z7385,Z3297,Z3297⟩⟩,⟨⟨Z787,(R (R Z4814 u8 8) u72 72),Z787,Z787⟩,⟨Z1551,(R Z5663 u36 36),Z1551,Z1551⟩,⟨(R Z2776 u38 38),Z6717,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3539,(R Z7675 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z4959,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5872,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2956 57),Z6930,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4492,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1216,Z5179,Z1216,Z1216⟩,⟨(R Z2355 u38 38),(R Z6124 u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3201,(R Z7112 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4761 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u85 Z1482 85),Z5405,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2590 u116 116),(R Z6456 u88 88),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3314,(R Z7431 u88 88),Z3314,Z3314⟩⟩,⟨⟨Z822,(R (R Z4840 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1590 91),Z5741,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2804 u102 102),Z6746,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3591,Z7756,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4008 u8 8) u72 72),Z187,Z187⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5052,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u74 Z2150 74),(R Z5983 u88 88),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6958,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4588 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,Z5318,Z1307,Z1307⟩,⟨(R u111 Z2414 111),Z6236,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨(R u111 Z3245 111),Z7170,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4780 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1515,Z5457,Z1515,Z1515⟩,⟨(R u52 Z2652 52),Z6512,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3375,Z7487,Z3375,Z3375⟩⟩,⟨⟨Z898,(R (R Z4857 u8 8) u72 72),Z898,Z898⟩,⟨Z1635,(R Z5779 u36 36),Z1635,Z1635⟩,⟨Z2839,Z6790,Z2839,Z2839⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,(R (R (R Z4862 u8 8) u36 36) u72 72),Z908,Z908⟩,⟨Z1648,Z5789,Z1648,Z1648⟩,⟨(R Z2856 u103 103),Z6796,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4028 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1108,Z5076,Z1108,Z1108⟩,⟨(R u74 Z2163 74),Z6008,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u52 (R u44 Z3069 44) 52),(R Z6980 u88 88),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R u91 Z557 91),Z4608,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1347 74),Z5325,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u111 (R Z2429 u103 103) 111),Z6250,(R u111 (R Z2429 u103 103) 111),(R u111 (R Z2429 u103 103) 111)⟩,⟨Z3265,Z7296,Z3265,Z3265⟩⟩,⟨⟨Z726,(R (R Z4785 u8 8) u72 72),Z726,Z726⟩,⟨Z1524,Z5474,Z1524,Z1524⟩,⟨(R u52 Z2662 52),Z6530,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3384,(R Z7509 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z933,(R (R Z4879 u8 8) u72 72),Z933,Z933⟩,⟨Z1753,Z5820,Z1753,Z1753⟩,⟨(R u104 Z2888 104),Z6842,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z300,Z4156,Z300,Z300⟩,⟨Z1140,Z5116,Z1140,Z1140⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6042,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3142 121),Z7036,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨(R u91 Z1388 91),Z5369,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u104 Z2475 104),Z6310,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3281,(R Z7341 u88 88),Z3281,Z3281⟩⟩,⟨⟨Z761,(R (R Z4802 u8 8) u72 72),Z761,Z761⟩,⟨Z1540,Z5584,Z1540,Z1540⟩,⟨(R u101 Z2740 101),Z6668,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3470,Z7565,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z993 52),(R (R Z4900 u8 8) u72 72),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u37 Z1885 37),Z5854,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2941 121),Z6895,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4380,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1193,(R Z5152 u36 36),Z1193,Z1193⟩,⟨Z2329,Z6093,Z2329,Z2329⟩,⟨Z3181,Z7080,Z3181,Z3181⟩⟩,⟨⟨Z673,(R (R Z4747 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1427 91),Z5390,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2557 52),Z6362,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3303,Z7397,Z3303,Z3303⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4823 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),Z5678,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2781,Z6728,Z2781,Z2781⟩,⟨Z3550,(R Z7687 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u85 Z1069 85),(R Z5016 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2093 121),Z5960,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2977 121),Z6936,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4528,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1226 u8 8),Z5187,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2367,Z6145,Z2367,Z2367⟩,⟨Z3206,Z7122,Z3206,Z3206⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4766 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1500,Z5413,Z1500,Z1500⟩,⟨(R u52 (R u35 Z2600 35) 52),(R Z6482 u88 88),(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,⟨Z3322,Z7441,Z3322,Z3322⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4846 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1598 91),Z5751,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2815,Z6768,Z2815,Z2815⟩,⟨Z3613,Z7768,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3670,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z913,(R (R (R Z4866 u8 8) u36 36) u72 72),Z913,Z913⟩,⟨(R Z1656 u88 88),Z5799,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u52 Z2860 52),Z6805,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4044 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1112,Z5083,Z1112,Z1112⟩,⟨(R u44 (R u35 Z2179 35) 44),Z6022,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R Z3100 u116 116),Z6989,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u44 Z574 44),Z4628,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u74 Z1353 74),Z5334,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u111 (R Z2434 u103 103) 111),Z6282,(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩,⟨Z3269,Z7305,Z3269,Z3269⟩⟩,⟨⟨Z735,(R (R (R Z4789 u8 8) u36 36) u72 72),Z735,Z735⟩,⟨Z1528,Z5491,Z1528,Z1528⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6558,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,⟨Z3390,Z7516,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),(R (R Z4885 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1762,Z5840,Z1762,Z1762⟩,⟨(R u57 Z2929 57),Z6871,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4184,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1154,Z5129,Z1154,Z1154⟩,⟨(R u37 Z2281 37),(R Z6053 u88 88),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3150 121),Z7057,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z643,Z4720,Z643,Z643⟩,⟨(R u91 Z1392 91),(R Z5376 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2490 57),Z6338,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3285,Z7350,Z3285,Z3285⟩⟩,⟨⟨(R u111 Z768 111),(R (R Z4806 u8 8) u72 72),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1544,Z5596,Z1544,Z1544⟩,⟨Z2753,Z6704,Z2753,Z2753⟩,⟨Z3475,(R Z7640 u88 88),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3840,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u52 Z1004 52),Z4909,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1901 101),Z5862,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),Z6917,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4428,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1203,Z5159,Z1203,Z1203⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨Z3194,Z7085,Z3194,Z3194⟩⟩,⟨⟨Z680,(R (R Z4753 u8 8) u72 72),Z680,Z680⟩,⟨Z1446,Z5398,Z1446,Z1446⟩,⟨Z2577,Z6392,Z2577,Z2577⟩,⟨Z3307,Z7405,Z3307,Z3307⟩⟩,⟨⟨Z806,(R (R Z4827 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1566 27),(R Z5710 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2790,Z6733,Z2790,Z2790⟩,⟨Z3566,Z7696,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3890,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1077 85),Z5026,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u121 Z2106 121),Z5968,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2981 121),Z6945,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4552,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5191,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2376 u102 102),Z6158,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3210,Z7131,Z3210,Z3210⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4770 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1505,(R Z5421 u36 36),Z1505,Z1505⟩,⟨(R Z2642 u116 116),(R Z6487 u88 88),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3352,Z7450,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4850 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1621,(R Z5765 u36 36),Z1621,Z1621⟩,⟨Z2826,Z6777,Z2826,Z2826⟩,⟨Z3632,Z7852,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R (R Z4870 u8 8) u72 72),Z922,Z922⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5807,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2866 52),(R Z6826 u88 88),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4092,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1126 85),Z5087,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2227 44),Z6026,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3105,Z6998,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z592 74),Z4656,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1379 91),Z5350,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2451,Z6288,Z2451,Z2451⟩,⟨Z3273,Z7314,Z3273,Z3273⟩⟩,⟨⟨Z751,(R (R Z4793 u8 8) u72 72),Z751,Z751⟩,⟨Z1532,Z5503,Z1532,Z1532⟩,⟨(R u37 Z2703 37),Z6562,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3446,Z7525,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3814,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z971 91),(R (R Z4889 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5845,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R u121 Z2933 121),Z6882,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z4276 u36 36),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1169 u21 21),Z5134,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2307 101),Z6058,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3167,Z7066,Z3167,Z3167⟩⟩,⟨⟨Z654,(R (R Z4733 u8 8) u72 72),Z654,Z654⟩,⟨(R u27 Z1399 27),(R Z5380 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2525 121),Z6344,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3293,Z7359,Z3293,Z3293⟩⟩,⟨⟨Z780,(R (R Z4810 u8 8) u72 72),Z780,Z780⟩,⟨Z1548,Z5636,Z1548,Z1548⟩,⟨Z2768,Z6713,Z2768,Z2768⟩,⟨Z3493,(R Z7649 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3866,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u52 Z1009 52),Z4944,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1974 37),Z5869,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),Z6922,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z496 74),Z4472,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1210,Z5175,Z1210,Z1210⟩,⟨(R Z2351 u38 38),Z6112,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3198,Z7094,Z3198,Z3198⟩⟩,⟨⟨Z687,(R (R (R Z4758 u8 8) u36 36) u72 72),Z687,Z687⟩,⟨(R u85 Z1475 85),Z5402,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2587,(R Z6450 u88 88),Z2587,Z2587⟩,⟨Z3311,(R Z7423 u88 88),Z3311,Z3311⟩⟩,⟨⟨Z815,(R (R Z4834 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1584 91),Z5735,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2800 u102 102),Z6738,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3578,Z7730,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z176,(R (R Z3988 u8 8) u72 72),Z176,Z176⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5037,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 Z2118 44),Z5976,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6953,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z534,(R Z4572 u36 36),Z534,Z534⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5282,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2381 u102 102),Z6166,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3234 u47 47),Z7160,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z712,(R (R Z4775 u8 8) u72 72),Z712,Z712⟩,⟨Z1510,Z5441,Z1510,Z1510⟩,⟨(R u52 Z2648 52),(R Z6491 u88 88),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3359,Z7477,Z3359,Z3359⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4854 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1627,(R Z5774 u36 36),Z1627,Z1627⟩,⟨Z2834,Z6782,Z2834,Z2834⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,(R (R Z4874 u8 8) u72 72),Z929,Z929⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5812,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2874,Z6833,Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4108,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1130 85),Z5100,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 Z2235 44),Z6032,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3132 121),Z7025,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4672,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1383 91),(R Z5363 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u111 Z2465 111),(R Z6302 u88 88),(R u111 Z2465 111),(R u111 Z2465 111)⟩,⟨Z3277,(R Z7332 u88 88),Z3277,Z3277⟩⟩,⟨⟨Z755,(R (R Z4797 u8 8) u72 72),Z755,Z755⟩,⟨Z1536,(R Z5545 u36 36),Z1536,Z1536⟩,⟨(R u101 Z2732 101),Z6662,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3460,Z7554,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),(R (R Z4895 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5850,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2937 121),Z6887,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4328,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1187 85),Z5141,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6078,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨Z3175,Z7071,Z3175,Z3175⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4742 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1423 91),Z5386,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u52 Z2542 52),(R Z6354 u88 88),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3299,Z7386,Z3299,Z3299⟩⟩,⟨⟨Z789,(R (R Z4815 u8 8) u72 72),Z789,Z789⟩,⟨Z1552,(R Z5670 u36 36),Z1552,Z1552⟩,⟨(R Z2777 u38 38),(R Z6719 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3545,(R Z7676 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4963,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5946,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2973 121),Z6931,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4500,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1219,Z5180,Z1219,Z1219⟩,⟨Z2356,Z6126,Z2356,Z2356⟩,⟨Z3202,(R Z7115 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z699,(R (R Z4762 u8 8) u72 72),Z699,Z699⟩,⟨Z1483,Z5406,Z1483,Z1483⟩,⟨(R Z2591 u116 116),(R Z6469 u88 88),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3315,(R Z7432 u88 88),Z3315,Z3315⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4842 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1591 91),Z5747,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2805 u102 102),Z6747,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3595,Z7757,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5054,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u74 Z2152 74),(R Z5984 u88 88),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6971 u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4592,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1329,Z5320,Z1329,Z1329⟩,⟨(R u111 Z2415 111),(R Z6245 u88 88),(R u111 Z2415 111),(R u111 Z2415 111)⟩,⟨(R u111 Z3247 111),Z7171,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4781 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1516,Z5462,Z1516,Z1516⟩,⟨(R u52 Z2654 52),Z6522,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3376,Z7488,Z3376,Z3376⟩⟩,⟨⟨Z901,(R (R Z4858 u8 8) u72 72),Z901,Z901⟩,⟨Z1636,(R Z5780 u36 36),Z1636,Z1636⟩,⟨Z2841,Z6791,Z2841,Z2841⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,(R (R (R Z4863 u8 8) u36 36) u72 72),Z909,Z909⟩,⟨Z1651,Z5793,Z1651,Z1651⟩,⟨(R Z2857 u103 103),Z6800,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4032 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1109,(R Z5078 u36 36),Z1109,Z1109⟩,⟨(R Z2164 u108 108),Z6018,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u52 (R u44 Z3072 44) 52),(R Z6981 u88 88),(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨(R u91 Z558 91),Z4612,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1350 74),Z5326,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u111 (R Z2430 u103 103) 111),Z6252,(R u111 (R Z2430 u103 103) 111),(R u111 (R Z2430 u103 103) 111)⟩,⟨Z3266,Z7297,Z3266,Z3266⟩⟩,⟨⟨Z727,(R (R Z4786 u8 8) u72 72),Z727,Z727⟩,⟨Z1525,Z5478,Z1525,Z1525⟩,⟨(R u52 Z2665 52),Z6532,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3385,(R Z7510 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,(R (R Z4880 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1759 u102 102),Z5821,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u104 Z2893 104),Z6845,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z321 u8 8),Z4168,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1141,Z5125,Z1141,Z1141⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6044,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3143 121),Z7053,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z621,Z4700,Z621,Z621⟩,⟨(R u91 Z1389 91),Z5370,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u104 Z2476 104),Z6312,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3282,(R Z7342 u88 88),Z3282,Z3282⟩⟩,⟨⟨Z764,(R (R (R Z4803 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨Z1541,Z5587,Z1541,Z1541⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6672,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3471,Z7566,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨(R u52 Z999 52),(R (R Z4901 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5857,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2942 121),Z6898,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4408,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1194,(R Z5153 u36 36),Z1194,Z1194⟩,⟨Z2333,Z6094,Z2333,Z2333⟩,⟨Z3186,Z7081,Z3186,Z3186⟩⟩,⟨⟨Z674,(R (R Z4748 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1428 91),Z5392,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2560,Z6378,Z2560,Z2560⟩,⟨Z3304,(R Z7399 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4824 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),Z5691,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2783,Z6729,Z2783,Z2783⟩,⟨Z3551,Z7691,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3882,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1070 85),(R Z5018 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2096 121),Z5965,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2978 121),Z6940,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4540,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1227 u8 8),Z5188,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2368,Z6146,Z2368,Z2368⟩,⟨Z3207,Z7125,Z3207,Z3207⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4767 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1501,Z5415,Z1501,Z1501⟩,⟨(R u52 (R u35 Z2604 35) 52),(R Z6484 u88 88),(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,⟨Z3326,Z7442,Z3326,Z3326⟩⟩,⟨⟨Z830,(R (R Z4847 u8 8) u72 72),Z830,Z830⟩,⟨Z1606,(R Z5757 u36 36),Z1606,Z1606⟩,⟨Z2819,Z6769,Z2819,Z2819⟩,⟨Z3614,Z7840,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z916,(R (R (R Z4867 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨(R Z1657 u88 88),Z5800,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2861,(R Z6818 u88 88),Z2861,Z2861⟩⟩,⟨⟨Z247,(R (R Z4048 u8 8) u72 72),Z247,Z247⟩,⟨Z1113,Z5084,Z1113,Z1113⟩,⟨(R (R Z2220 u99 99) u108 108),Z6023,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R Z3101 u108 108),Z6990,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u44 Z583 44),Z4636,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1355,Z5338,Z1355,Z1355⟩,⟨Z2435,Z6284,Z2435,Z2435⟩,⟨Z3270,Z7306,Z3270,Z3270⟩⟩,⟨⟨Z738,(R (R Z4790 u8 8) u72 72),Z738,Z738⟩,⟨Z1529,Z5492,Z1529,Z1529⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6559,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3430,Z7519,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z964 91),(R (R Z4886 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1763 u102 102),Z5841,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2930 121),Z6872,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z326,Z4232,Z326,Z326⟩,⟨Z1155,Z5130,Z1155,Z1155⟩,⟨(R u37 Z2285 37),(R Z6054 u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3155,Z7058,Z3155,Z3155⟩⟩,⟨⟨Z644,Z4724,Z644,Z644⟩,⟨(R u91 Z1393 91),(R Z5377 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),Z6340,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3290,Z7351,Z3290,Z3290⟩⟩,⟨⟨(R u111 Z770 111),(R (R Z4807 u8 8) u72 72),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1545,Z5601,Z1545,Z1545⟩,⟨Z2758,Z6706,Z2758,Z2758⟩,⟨Z3488,(R Z7641 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3841,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u52 Z1005 52),Z4910,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5863,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u57 Z2947 57),Z6918,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z489 74),Z4436,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1205,Z5162,Z1205,Z1205⟩,⟨Z2345,Z6105,Z2345,Z2345⟩,⟨Z3195,Z7089,Z3195,Z3195⟩⟩,⟨⟨Z681,(R (R Z4754 u8 8) u72 72),Z681,Z681⟩,⟨Z1447,Z5399,Z1447,Z1447⟩,⟨Z2584,Z6393,Z2584,Z2584⟩,⟨Z3308,Z7408,Z3308,Z3308⟩⟩,⟨⟨Z807,(R (R (R Z4828 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨(R u27 Z1570 27),(R Z5714 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2792,Z6734,Z2792,Z2792⟩,⟨Z3572,Z7720,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3891,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1079 85),Z5029,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u121 Z2109 121),Z5970,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2982 121),(R Z6947 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4556 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5192,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2377 u102 102),Z6160,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3211,Z7134,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4772 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1506,Z5431,Z1506,Z1506⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6488 u88 88),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3353,Z7451,Z3353,Z3353⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4851 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1622,(R Z5769 u36 36),Z1622,Z1622⟩,⟨Z2827,Z6778,Z2827,Z2827⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R (R Z4871 u8 8) u72 72),Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5808,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2868,(R Z6827 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z272 u38 38),Z4096,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1127 85),(R Z5092 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2229 44),Z6027,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z3106 57),Z6999,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4660,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1380 91),(R Z5353 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2454 44),Z6290,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3274,Z7317,Z3274,Z3274⟩⟩,⟨⟨Z752,(R (R Z4794 u8 8) u72 72),Z752,Z752⟩,⟨Z1533,Z5504,Z1533,Z1533⟩,⟨(R u37 Z2706 37),Z6564,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3447,Z7528,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z973 91),(R (R Z4890 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u36 36),Z5847,(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R u35 (R Z1789 u33 33) 35) u36 36)⟩,⟨(R u121 Z2934 121),Z6883,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4288,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1170 u21 21),Z5135,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2310 101),Z6060,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,Z7067,Z3172,Z3172⟩⟩,⟨⟨Z660,(R (R Z4735 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1400 27),Z5382,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2529 121),Z6346,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3294,Z7360,Z3294,Z3294⟩⟩,⟨⟨Z783,(R (R Z4811 u8 8) u72 72),Z783,Z783⟩,⟨Z1549,Z5656,Z1549,Z1549⟩,⟨Z2771,Z6715,Z2771,Z2771⟩,⟨Z3495,(R Z7650 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3868,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1018,Z4945,Z1018,Z1018⟩,⟨(R u104 Z2054 104),Z5870,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 Z2953 57),Z6926,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4476 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1212,Z5176,Z1212,Z1212⟩,⟨(R Z2353 u38 38),Z6114,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3199,(R Z7107 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z691,(R (R Z4759 u8 8) u72 72),Z691,Z691⟩,⟨Z1476,Z5403,Z1476,Z1476⟩,⟨(R Z2588 u116 116),(R Z6452 u88 88),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3312,(R Z7424 u88 88),Z3312,Z3312⟩⟩,⟨⟨Z816,(R (R Z4836 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1585 91),Z5736,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2802 u102 102),Z6742,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3579,Z7731,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z177,(R (R Z3992 u8 8) u72 72),Z177,Z177⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5039,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u44 Z2128 44),(R Z5981 u88 88),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6956,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4580 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5316,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u111 Z2411 111),Z6168,(R u111 Z2411 111),(R u111 Z2411 111)⟩,⟨(R Z3237 u47 47),Z7161,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z713,(R (R Z4777 u8 8) u72 72),Z713,Z713⟩,⟨Z1511,Z5443,Z1511,Z1511⟩,⟨(R u52 Z2649 52),(R Z6492 u88 88),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3372,Z7478,Z3372,Z3372⟩⟩,⟨⟨Z883,(R (R Z4855 u8 8) u72 72),Z883,Z883⟩,⟨Z1628,(R Z5775 u36 36),Z1628,Z1628⟩,⟨Z2836,Z6783,Z2836,Z2836⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3747,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,(R (R Z4875 u8 8) u72 72),Z930,Z930⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5814,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u52 Z2877 52),Z6836,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4112,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1131 85),Z5111,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2236 44),Z6038,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3136 121),Z7026,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4676,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1384 91),Z5364,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u104 Z2469 104) 111),(R Z6304 u88 88),(R u111 (R u104 Z2469 104) 111),(R u111 (R u104 Z2469 104) 111)⟩,⟨Z3278,(R Z7333 u88 88),Z3278,Z3278⟩⟩,⟨⟨(R u111 Z757 111),(R (R Z4798 u8 8) u72 72),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1537,(R Z5546 u36 36),Z1537,Z1537⟩,⟨(R u101 Z2734 101),Z6664,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3463,Z7555,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z982 91),(R (R Z4896 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),Z5851,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2938 121),(R Z6889 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4348,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1188 85),Z5145,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6080,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨Z3176,Z7072,Z3176,Z3176⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4744 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1424 91),Z5387,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2552 52),(R Z6355 u88 88),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3300,Z7387,Z3300,Z3300⟩⟩,⟨⟨Z793,(R (R Z4819 u8 8) u72 72),Z793,Z793⟩,⟨Z1553,Z5674,Z1553,Z1553⟩,⟨(R Z2778 u38 38),Z6720,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3546,(R Z7677 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5002 u36 36),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5954,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2974 121),Z6932,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4504,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1223,Z5181,Z1223,Z1223⟩,⟨Z2361,Z6130,Z2361,Z2361⟩,⟨Z3203,(R Z7116 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z700,(R (R Z4763 u8 8) u72 72),Z700,Z700⟩,⟨(R u85 Z1487 85),Z5408,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2592,(R Z6470 u88 88),Z2592,Z2592⟩,⟨Z3317,(R Z7433 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4843 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1592 91),Z5748,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2806,Z6764,Z2806,Z2806⟩,⟨Z3596,Z7758,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4016 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1095,Z5061,Z1095,Z1095⟩,⟨Z2160,Z5986,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6972 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4596,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1330 u10 10),Z5321,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u111 Z2418 111),(R Z6246 u88 88),(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨(R u111 Z3257 111),Z7172,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z721,(R (R Z4782 u8 8) u72 72),Z721,Z721⟩,⟨Z1518,(R Z5468 u36 36),Z1518,Z1518⟩,⟨(R u52 Z2656 52),Z6524,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3378,(R Z7501 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z904,(R (R (R Z4859 u8 8) u36 36) u72 72),Z904,Z904⟩,⟨Z1642,(R Z5783 u36 36),Z1642,Z1642⟩,⟨Z2850,Z6792,Z2850,Z2850⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39994 ok39994)
