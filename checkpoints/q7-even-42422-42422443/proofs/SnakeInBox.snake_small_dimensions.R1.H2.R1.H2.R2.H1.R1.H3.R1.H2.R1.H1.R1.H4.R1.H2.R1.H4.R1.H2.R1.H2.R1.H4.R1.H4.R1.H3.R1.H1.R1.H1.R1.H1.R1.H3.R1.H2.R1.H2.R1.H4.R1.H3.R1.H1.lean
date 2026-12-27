import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s31517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 1008905284121002036) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554317000) (lf 6493884492663606050824) (lf 125358554317000) (lf 125358554317000)) (node (lf 7584211025) (lf 120958090969136) (lf 7584211025) (lf 7584211025))) (node (node (lf 900812294652502148) (lf 1135039056821846128) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026184060967) (lf 9372063005305799114848) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513271053890756686) (lf 6051171644292049518604) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17249018041)) (node (node (lf 2214797321) (lf 13423345728) (lf 2214797321) (lf 2214797321)) (node (lf 1098979476296319140) (lf 720654009127665678) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555817045) (lf 6493974567954688507918) (lf 53332555817045) (lf 53332555817045)) (lf 70926621089857)) (node (node (lf 1302559) (lf 8855446045267516456984) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 990890335318802468) (lf 139100906021037) (lf 139100906021037)) (node (lf 61029808365639) (lf 130852219371546) (lf 61029808365639) (lf 61029808365639)) (lf 3326241))) (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 1117009267364134996) (lf 15503515811) (lf 15503515811)) (node (lf 1646791) (lf 8781289765007005958152) (lf 1646791) (lf 1646791)) (node (lf 17248952529) (lf 120959567364166) (lf 17248952529) (lf 17248952529))) (node (node (lf 25840603750407) (lf 11544002588) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458745999) (lf 846751500763291656) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 6936696424625011425292) (lf 14430150867) (lf 14430150867)) (lf 16846119099)) (node (node (lf 10404368998033204142098) (lf 136354475212896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023591) (lf 1071934784022142990) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 7305703364793423233038) (lf 123709890928797) (lf 123709890928797)) (lf 9482770506746634698944)) (node (node (lf 855771900802187414) (lf 9297942725255005323292) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341883) (lf 1071953475719815216) (lf 8523341883) (lf 8523341883)) (node (lf 16712081639) (lf 103364830920736) (lf 16712081639) (lf 16712081639)) (lf 3359023))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 9298023803242437673012) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 9445453616455050592264) (lf 1794255) (lf 1794255)) (lf 2056403)) (node (node (lf 10403111059) (lf 13423149096) (lf 10403111059) (lf 10403111059)) (node (lf 1369155863667154984) (lf 639588116323221516) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5839151175) (lf 7674638245168773726220) (lf 5839151175) (lf 5839151175)) (lf 1153060609606975676)) (node (node (lf 51129505521691) (lf 9297861658262689251352) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 990890334647713818) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 8781587005880947834894) (lf 6510223393) (lf 6510223393)) (lf 3293449)) (node (node (lf 123705863954589) (lf 1144008874627416104) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221944865) (lf 1112503470458011718) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117024664419893416) (lf 7305703376888051138596) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 1008923977697722454) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 103363220307976) (lf 7449731143) (lf 7449731143)) (lf 16980549845)) (node (node (lf 10268893331) (lf 13423198254) (lf 10268893331) (lf 10268893331)) (node (lf 417827) (lf 1112497969007476748) (lf 417827) (lf 417827)) (node (lf 1549291054145634328) (lf 9445669791436188024844) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70927023841401)) (node (node (lf 51131384569869) (lf 900818891721572376) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 990890335050367008) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772459235) (lf 8117360110635189665818) (lf 15772459235) (lf 15772459235)) (lf 3227925)) (node (node (lf 811043) (lf 8265006128515753967656) (lf 811043) (lf 811043)) (node (lf 106115288670369) (lf 13959299123) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503584177088541343790) (lf 8781587017975575740452) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3293511)))) (node (node (node (node (lf 286727) (lf 3244381) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 109964049088576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125358554316932) (lf 8117197971152999383048) (lf 125358554316932) (lf 125358554316932)) (node (lf 62129856716849) (lf 7674737350748855124028) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 98415686901772) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579145) (lf 7674485122781442850828) (lf 132505178579145) (lf 132505178579145)) (lf 8389615675)) (node (node (lf 828750302635278472) (lf 136352327729216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515699) (lf 792711603165724686) (lf 1515699) (lf 1515699)) (node (lf 68725718605853) (lf 8117288046444081840142) (lf 68725718605853) (lf 68725718605853)) (lf 141304358969585)) (node (node (lf 18144022421519) (lf 6641584557038233780252) (lf 18144022421519) (lf 18144022421519)) (node (lf 103915996946589) (lf 1071946878650048548) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400242012120989734) (lf 7305649331493499338784) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3260709))) (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1135030262943416416) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 7674539163777948139528) (lf 13490512009) (lf 13490512009)) (node (lf 1153054011731607728) (lf 140750776959046) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1216014783430770703) (lf 105563585773596) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176731410574) (lf 936823494652878856) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430134419) (lf 87970325725196) (lf 14430134419) (lf 14430134419)) (lf 8658067517)) (node (node (lf 87421711769747) (lf 136355548954736) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 806232304564568090) (lf 3825639465) (lf 3825639465)) (node (lf 8265136760400524181660) (lf 8781442890692871716878) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195139)) (node (node (lf 1318945) (lf 8855301932278463594524) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 891816092325429308) (lf 12953575611) (lf 12953575611)) (node (lf 16712081637) (lf 8781541979780278698016) (lf 16712081637) (lf 16712081637)) (lf 3244337))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 12416524453) (lf 1008916280579457088) (lf 12416524453) (lf 12416524453)) (node (lf 1794187) (lf 8117306057544056471560) (lf 1794187) (lf 1794187)) (lf 1728691)) (node (node (lf 5704687641) (lf 12483657786) (lf 5704687641) (lf 5704687641)) (node (lf 106114751766697) (lf 806232303625043980) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108003719927611542) (lf 7305757406889440149516) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2089087)) (node (node (lf 33537051025421) (lf 774711505085333528) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124059) (lf 1071955127940530202) (lf 4094124059) (lf 4094124059)) (node (lf 123709890896033) (lf 130851414065166) (lf 123709890896033) (lf 123709890896033)) (lf 3244301)) (node (node (lf 123708011454621) (lf 9297942731852075089960) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 13289021510) (lf 70922862469153) (lf 70922862469153)) (node (lf 137454927306978) (lf 8781442902787499622436) (lf 137454927306978) (lf 137454927306978)) (lf 3195197))) (node (node (node (lf 9740061028098481635332) (lf 711652313336627224) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 846773498580074636) (lf 1135030264822464608) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 108860778528776) (lf 14027448519) (lf 14027448519)) (lf 16443416757)) (node (node (lf 10671546515) (lf 138550143057966) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 1112503466565697548) (lf 1466531) (lf 1466531)) (node (lf 8255152219) (lf 140746884644876) (lf 8255152219) (lf 8255152219)) (lf 70927023808625)) (node (node (lf 103914386186381) (lf 9297969744653746339864) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 10738393120) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772442787) (lf 8117414153830718210074) (lf 15772442787) (lf 15772442787)) (lf 3162395)) (node (node (lf 1351717) (lf 1117002670025932840) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 1071971067906097203) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407411994799) (lf 9445723847825856102436) (lf 131407411994799) (lf 131407411994799)) (lf 3293515)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 6912548903) (lf 1144019870012129344) (lf 6912548903) (lf 6912548903)) (node (lf 12027736546106338197510) (lf 5903597689503081414664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926083956785) (lf 114361826410556) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 147336437276676) (lf 102264782405656) (lf 147336437276676) (lf 147336437276676)) (node (lf 61027123585039) (lf 693629112828510216) (lf 61027123585039) (lf 61027123585039)) (node (lf 1008921229322191048) (lf 9445372553860781031436) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114833147)) (node (node (lf 828750302635278472) (lf 14362935382) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023609) (lf 891811142040076302) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861148) (lf 6493992582353198022670) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224686305)) (node (node (lf 88521357615247) (lf 9150341751067296202780) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697948) (lf 1112497971423395888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16040911015) (lf 8781388857392947822624) (lf 16040911015) (lf 16040911015)) (lf 3424553))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 1144052855360962684) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399305) (lf 6051252706886319079432) (lf 14027399305) (lf 14027399305)) (node (lf 2007267) (lf 9445723872015111913552) (lf 2007267) (lf 2007267))) (node (node (lf 927828394254614662) (lf 11544018974) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416622121) (lf 990890333439754248) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820755) (lf 6936714439023520940044) (lf 6241820755) (lf 6241820755)) (lf 8389369917)) (node (node (lf 8043492070650799079562) (lf 139654620758136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 1112485875318915098) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 8781496933888400261134) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 53330676293661) (lf 9150666010240467468316) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 1112510066856788028) (lf 12819325103) (lf 12819325103)) (node (lf 16711983273) (lf 8781587015776552484896) (lf 16711983273) (lf 16711983273)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 11879653513) (lf 9298167925027583557696) (lf 11879653513) (lf 11879653513)) (node (lf 14027432077) (lf 6936768480020026228744) (lf 14027432077) (lf 14027432077)) (lf 8389566565)) (node (node (lf 10182981059645284696068) (lf 15033794656) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 8855301943827497320616) (lf 1112479277309526028) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167513) (lf 7674737324360576057356) (lf 5839167513) (lf 5839167513)) (lf 141304358985967)) (node (node (lf 4093911069) (lf 954857689203769368) (lf 4093911069) (lf 4093911069)) (node (lf 138001528627387) (lf 846775146974248992) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709823778976) (lf 9445453626350655242266) (lf 123709823778976) (lf 123709823778976)) (lf 3162383)) (node (node (lf 8265006124671624773784) (lf 9150395800859894513704) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691421873) (lf 1112519963132674118) (lf 106115691421873) (lf 106115691421873)) (node (lf 24428642416) (lf 8781496945983028166692) (lf 24428642416) (lf 24428642416)) (lf 3375425))) (node (node (node (lf 1188972293469052932) (lf 1008893187278503966) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 103365704188044) (lf 9150548947436481200212) (lf 103365704188044) (lf 103365704188044)) (node (lf 13893165199) (lf 120955406614536) (lf 13893165199) (lf 13893165199)) (lf 974935)) (node (node (lf 14429642887) (lf 13423247412) (lf 14429642887) (lf 14429642887)) (node (lf 4094074917) (lf 16577036300) (lf 4094074917) (lf 4094074917)) (node (lf 12765696388745191374874) (lf 6493947546356924235790) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 70927023743041)) (node (node (lf 121506840682637) (lf 1008916277895102488) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658630518499585720348) (lf 792723697793630244) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852564517) (lf 108861986488346) (lf 7852564517) (lf 7852564517)) (lf 3293467)) (node (node (lf 10773132748219717271556) (lf 9150593959243499175976) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9445602264933327044768) (lf 14765416540) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773255855) (lf 103365904662576) (lf 140203773255855) (lf 140203773255855)) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 131954818515056) (lf 11745435815) (lf 11745435815)) (node (lf 1035941177416278150) (lf 7305550239107557474312) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194289) (lf 140750105870396) (lf 16175194289) (lf 16175194289))) (node (node (lf 918828891447050372) (lf 131951596797976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155279) (lf 1112479277041090568) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080987069898653896) (lf 84671790792716) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 17114816747)) (node (node (lf 50029859659795) (lf 16644636792) (lf 50029859659795) (lf 50029859659795)) (node (lf 1564839) (lf 9529876494) (lf 1564839) (lf 1564839)) (node (lf 123709890977949) (lf 8117306060842591354894) (lf 123709890977949) (lf 123709890977949)) (lf 141303956119745)) (node (node (lf 87421577519247) (lf 864785696924631068) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 11811577904) (lf 4362592303) (lf 4362592303)) (node (lf 16175128805) (lf 96767761055776) (lf 16175128805) (lf 16175128805)) (lf 3244331))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (node (lf 11342766245) (lf 8855446057362144362542) (lf 11342766245) (lf 11342766245)) (node (lf 181425459019842) (lf 7674566185375712411656) (lf 181425459019842) (lf 181425459019842)) (node (lf 2023651) (lf 140752253354076) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 11544100904) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430824) (lf 16577003528) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 958549) (lf 90169349013516) (lf 958549) (lf 958549)) (lf 141304224719069)) (node (node (lf 1286173) (lf 6641530511643681980440) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1112497969947000858) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313297) (lf 8781541969884674048014) (lf 70925010313297) (lf 70925010313297)) (lf 3178761)) (node (node (lf 87046201075363972919820312) (lf 837764099965665320) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325167) (lf 1071960077420576828) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664420122824) (lf 9445723845626832846880) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 163831125229602) (lf 9372026958916594040896) (lf 163831125229602) (lf 163831125229602)) (node (lf 1695823) (lf 96766150443016) (lf 1695823) (lf 1695823)) (lf 16712114405)) (node (node (lf 2080579607) (lf 17047060606) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564863656) (lf 1112485874379390988) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120967253) (lf 9445624755439914237964) (lf 8120967253) (lf 8120967253)) (lf 1153061709118619838)) (node (node (lf 51131384602653) (lf 1135001674298916888) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126003273486450842) (lf 936847139521822752) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214430625952) (lf 8781388854094412939290) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3293455)) (node (node (lf 1335331) (lf 8264979106917989695528) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 990906273405468723) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856897071) (lf 8781541981979301953572) (lf 62129856897071) (lf 62129856897071)) (lf 3547567))) (node (node (node (lf 900803497552822404) (lf 1080969473014235200) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228259887) (lf 9150666047623862812768) (lf 4228259887) (lf 4228259887)) (node (lf 1513271053890756686) (lf 140746616209416) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023639)) (node (node (lf 1677910025) (lf 105565599039546) (lf 1677910025) (lf 1677910025)) (node (lf 134702859460773) (lf 1112519959240359948) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 84671925010446) (lf 14698569883) (lf 14698569883)) (lf 70926889525345)) (node (node (lf 990879889489084556) (lf 8265096191712208519192) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557187741) (lf 936838887815667748) (lf 106115557187741) (lf 106115557187741)) (node (lf 2007269) (lf 114359544709146) (lf 2007269) (lf 2007269)) (lf 3211553)) (node (node (lf 10773348927599102173188) (lf 9372080988917983051816) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 811075) (lf 5239505895649074839560) (lf 811075) (lf 811075)) (node (lf 9372026984762365821102) (lf 8781541988576371720240) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 1135006073687605300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 116561924391044) (lf 6936606350433440595976) (lf 116561924391044) (lf 116561924391044)) (node (lf 7584210993) (lf 8781641067768174051376) (lf 7584210993) (lf 7584210993))) (node (node (lf 1155211) (lf 1135043454868357240) (lf 1155211) (lf 1155211)) (node (lf 34637904994319) (lf 9298276037806919712880) (lf 34637904994319) (lf 34637904994319)) (node (lf 184725470445649) (lf 6493893502061884063756) (lf 184725470445649) (lf 184725470445649)) (lf 1153058410315284664)) (node (node (lf 3825410057) (lf 116561118134336) (lf 3825410057) (lf 3825410057)) (node (lf 1098981675319574692) (lf 806232303759261710) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725987057755) (lf 6936696425724523053070) (lf 68725987057755) (lf 68725987057755)) (lf 70926620958785)) (node (node (lf 18144022454295) (lf 9150593950447406153752) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021021) (lf 1112510065246175268) (lf 139100906021021) (lf 139100906021021)) (node (lf 61029808136231) (lf 140747824168986) (lf 61029808136231) (lf 61029808136231)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3260781) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1117010366875762774) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 6051225685288554807304) (lf 13490512009) (lf 13490512009)) (node (lf 17248952497) (lf 8781641079862801956934) (lf 17248952497) (lf 17248952497))) (node (node (lf 43433863667727) (lf 95667980976156) (lf 43433863667727) (lf 43433863667727)) (node (lf 855780697969049742) (lf 846775145363636232) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698586323) (lf 7305631306099873546252) (lf 14698586323) (lf 14698586323)) (lf 2072701)) (node (node (lf 10404369013426501156891) (lf 138553498501216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9076653869361316282518) (lf 1071955127135223822) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218653) (lf 7674638246268285353998) (lf 139103322218653) (lf 139103322218653)) (lf 9482770504547611443392)) (node (node (lf 855771900802187406) (lf 7084360458003596869660) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228243487) (lf 1071955129416925232) (lf 4228243487) (lf 4228243487)) (node (lf 16175128745) (lf 7674737335355692335136) (lf 16175128745) (lf 16175128745)) (lf 3440943))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 9150666023434607001652) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925327) (lf 6493992579054663139336) (lf 1925327) (lf 1925327)) (lf 2056371)) (node (node (lf 14161240211) (lf 131952670539816) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 806222408020246540) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839052823) (lf 8117360102938608271372) (lf 5839052823) (lf 5839052823)) (lf 1153060609606779068)) (node (node (lf 1946378253) (lf 774706007527112728) (lf 1946378253) (lf 1946378253)) (node (lf 12416524441) (lf 12013748250) (lf 12416524441) (lf 12416524441)) (node (lf 8657838113) (lf 120955809267726) (lf 8657838113) (lf 8657838113)) (lf 3326217)) (node (node (lf 123705863954585) (lf 6641611585233067819048) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567473) (lf 990900775847247923) (lf 70922862567473) (lf 70922862567473)) (node (lf 1117024664285675688) (lf 7674638258362913259556) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 10604339230) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 1117010368754810966) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302181903) (lf 8781496930589865377800) (lf 5302181903) (lf 5302181903)) (lf 16980549813)) (node (node (lf 10671562903) (lf 123156980039726) (lf 10671562903) (lf 10671562903)) (node (lf 417811) (lf 936825693676134412) (lf 417811) (lf 417811)) (node (lf 1549304248956256280) (lf 120955675049996) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 70927023841393)) (node (node (lf 88521223397517) (lf 8264952076524132401176) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504349) (lf 990879886938439712) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789603) (lf 96767358402586) (lf 15369789603) (lf 15369789603)) (lf 3277077)) (node (node (lf 11208532131) (lf 9150449844055423057960) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695665) (lf 13960110160) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507192090799) (lf 9445669804630327558180) (lf 132507192090799) (lf 132507192090799)) (lf 3162443)))) (node (node (node (node (lf 548871) (lf 3277149) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 1080969475228827712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (node (lf 8657969233) (lf 8117459208518689669180) (lf 8657969233) (lf 8657969233))) (node (node (lf 147336437276676) (lf 11543969816) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449600047) (lf 806221308240166920) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 8117206980551277395980) (lf 132506252353741) (lf 132506252353741)) (lf 8523833435)) (node (node (lf 87971199107208) (lf 138551351017536) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564857) (lf 806241099852414990) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 87970459942926) (lf 68725987057693) (lf 68725987057693)) (lf 141304358904001)) (node (node (lf 34636831121423) (lf 6862945485923151052828) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905906333) (lf 1071955128611618852) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911075) (lf 7674584212968361459744) (lf 16040911075) (lf 16040911075)) (lf 3309861))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 1135039059036438640) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712329) (lf 8117261021547782684680) (lf 1712329) (lf 1712329)) (node (lf 111830139851395718072385586) (lf 9445804931310846591046) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593105864873598982) (lf 13423050780) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8781505959783715618958) (lf 936847137911209992) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 8781370831999322030092) (lf 14698569875) (lf 14698569875)) (lf 70926889361469)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 806234503587856410) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344028) (lf 7305757407988951777294) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3227907)) (node (node (lf 35736342749209) (lf 9150449837458353291292) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 1112497972228702268) (lf 12953575599) (lf 12953575599)) (node (lf 16175112393) (lf 9445624766435030515744) (lf 16175112393) (lf 16175112393)) (lf 3309873))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 11342749833) (lf 1117002671636545600) (lf 11342749833) (lf 11342749833)) (node (lf 1053962173398220938) (lf 90169080578056) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 9224480056518695862450)) (node (node (lf 10182836931263069306884) (lf 12886310976) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132503030833321) (lf 738667308125552652) (lf 132503030833321) (lf 132503030833321)) (node (lf 135254360244374) (lf 8117414146134136815628) (lf 135254360244374) (lf 135254360244374)) (lf 115457138711704186634747966)) (node (node (lf 51129237069837) (lf 6641584554839210524696) (lf 51129237069837) (lf 51129237069837)) (node (lf 8254890043) (lf 1153019921233346586) (lf 8254890043) (lf 8254890043)) (node (lf 141302345474209) (lf 140747018862606) (lf 141302345474209) (lf 141302345474209)) (lf 3260685)) (node (node (lf 123708011454617) (lf 6862999535715749363752) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288241712) (lf 16577511494) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8389533797) (lf 7305757420083579682852) (lf 8389533797) (lf 8389533797)) (lf 3277117))) (node (node (node (lf 1188963496369373188) (lf 1134990677303123992) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103365905588388) (lf 1144037464077221984) (lf 103365905588388) (lf 103365905588388)) (node (lf 16040730831) (lf 8117504215927661133832) (lf 16040730831) (lf 16040730831)) (lf 991351)) (node (node (lf 14429642899) (lf 139649654702126) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 990890333708189708) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 9445804899425009385484) (lf 6241869851) (lf 6241869851)) (lf 70927023808609)) (node (node (lf 121506572230797) (lf 8265006119719660945432) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 1071944679626792992) (lf 68723839311925) (lf 68723839311925)) (node (lf 1053968771944571042) (lf 103364428267546) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3195163)) (node (node (lf 55528088969251) (lf 1135017068535447592) (lf 55528088969251) (lf 55528088969251)) (node (lf 9445602264933595545776) (lf 1071971072536854608) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203773485231) (lf 130852890460196) (lf 140203773485231) (lf 140203773485231)) (lf 3342667)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154436131) (lf 117661167353942) (lf 3154436131) (lf 3154436131)) (node (lf 127008023044231) (lf 6051171642093026263048) (lf 127008023044231) (lf 127008023044231)) (node (lf 13577380161132323012656) (lf 120958896275516) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 112711552966797) (lf 105563317338136) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122137102) (lf 806229004821676040) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080978823360118984) (lf 6936669403027247153164) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980599019)) (node (node (lf 101165808427144) (lf 15034024032) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564851) (lf 891790799531458574) (lf 1564851) (lf 1564851)) (node (lf 12839492372788973043740) (lf 6936714440123032567822) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224686273)) (node (node (lf 105014166282395) (lf 9297915703657241051164) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 936847140595564592) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15503777959) (lf 7305703374689027883040) (lf 15503777959) (lf 15503777959)) (lf 3457321))) (node (node (node (lf 303109) (lf 3441009) (lf 303109) (lf 303109)) (node (lf 10920724715757726105608) (lf 9297969756748374245422) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 647235) (lf 6493974564656153624584) (lf 647235) (lf 647235)) (node (lf 2007251) (lf 130855843250256) (lf 2007251) (lf 2007251))) (node (node (lf 927837190347636870) (lf 95668115193886) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62125695688745) (lf 990866692798906376) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820755) (lf 7305649320498383061004) (lf 6241820755) (lf 6241820755)) (lf 114852675792889672658288700)) (node (node (lf 8043618172539944263818) (lf 139654889193596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 846775146571595802) (lf 3825541145) (lf 3825541145)) (node (lf 6510321745) (lf 7674737325460087685134) (lf 6510321745) (lf 6510321745)) (lf 3326211)) (node (node (lf 53330676293657) (lf 6862999530218191224862) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 12617932860) (lf 12819325087) (lf 12819325087)) (node (lf 15369576617) (lf 9445669802431304302624) (lf 15369576617) (lf 15369576617)) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 12416524425) (lf 9371954901322555981888) (lf 12416524425) (lf 12416524425)) (node (lf 1810637) (lf 7305703361494888349704) (lf 1810637) (lf 1810637)) (lf 8389566517)) (node (node (lf 10182981059645553131524) (lf 16107536496) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1080961229026328744) (lf 792710503654096908) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8120967255) (lf 8117459182130410602508) (lf 8120967255) (lf 8120967255)) (lf 141304358887615)) (node (node (lf 6241394717) (lf 963864888458526744) (lf 6241394717) (lf 6241394717)) (node (lf 138001394393243) (lf 846764698862321696) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589652128) (lf 7305649328194964455450) (lf 140752589652128) (lf 140752589652128)) (lf 3211535)) (node (node (lf 1008911880453079196) (lf 9297969753449839362088) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691323553) (lf 1153030368271532102) (lf 106115691323553) (lf 106115691323553)) (node (lf 24428642404) (lf 7674737337554715590692) (lf 24428642404) (lf 24428642404)) (lf 3408193))) (node (node (node (lf 92919001325703) (lf 837761894164414504) (lf 92919001325703) (lf 92919001325703)) (node (lf 846773498580074636) (lf 9150593983432754987092) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714383) (lf 8781641045777941495816) (lf 16040714383) (lf 16040714383)) (lf 2040055)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 1071933684510515212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 6936669404126758780942) (lf 14832853203) (lf 14832853203)) (lf 70927023611969)) (node (node (lf 121508719763613) (lf 1080973871933161496) (lf 121508719763613) (lf 121508719763613)) (node (lf 11658900736126696767516) (lf 792723702357032996) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1603345245797105700) (lf 8781541976481743814682) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3326235)) (node (node (lf 10773348927599102173218) (lf 9298167911833444024360) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 9445602263833815416992) (lf 1153042462899437660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9372026984762366017742) (lf 7674737344151785357360) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 11342766215) (lf 136352865026168) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575462789254) (lf 7674485120582419595272) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141303419363537) (lf 8117504250012521594950) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 918828892453707914) (lf 138548666662936) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131404458762415) (lf 792708304630841352) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 8781343810401557757964) (lf 6107603027) (lf 6107603027)) (lf 17114816731)) (node (node (lf 50031738740763) (lf 16913072252) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564823) (lf 12013649934) (lf 1564823) (lf 1564823)) (node (lf 121510733455517) (lf 90169483231246) (lf 121510733455517) (lf 121510733455517)) (lf 141303419248833)) (node (node (lf 105014032031887) (lf 1080958479038808092) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 12013928496) (lf 4362592287) (lf 4362592287)) (node (lf 16711999717) (lf 8781442900588476366880) (lf 16711999717) (lf 16711999717)) (lf 3260715))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 9298167915131978907694) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695949) (lf 8117288043145546956808) (lf 1695949) (lf 1695949)) (node (lf 2023635) (lf 140753461313646) (lf 2023635) (lf 2023635))) (node (node (lf 188435) (lf 95668786282536) (lf 188435) (lf 188435)) (node (lf 11216124835161333678120) (lf 1071931485487259656) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832804051) (lf 8781388846397831544844) (lf 14832804051) (lf 14832804051)) (lf 141304224522429)) (node (node (lf 2214830107) (lf 7084252369413516525592) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 936833390257528858) (lf 16711622837) (lf 16711622837)) (node (lf 53332555735073) (lf 9445624756539425865742) (lf 53332555735073) (lf 53332555735073)) (lf 3211529)) (node (node (lf 10625756967207516225564) (lf 864785697729937448) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 936857579513495603) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664420122792) (lf 130852622024736) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 19998818338) (lf 9298276011418640646208) (lf 19998818338) (lf 19998818338)) (node (lf 5436465223) (lf 8781442887394336833544) (lf 5436465223) (lf 5436465223)) (lf 16712114389)) (node (node (lf 5838675991) (lf 98967723868206) (lf 5838675991) (lf 5838675991)) (node (lf 1466419) (lf 846775145632071692) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 8117504218126684389388) (lf 6510256153) (lf 6510256153)) (lf 1153061708850118846)) (node (node (lf 4093878285) (lf 1144008873553674264) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 936836691409895456) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 6936768489915630878746) (lf 6913040483) (lf 6913040483)) (lf 3326223)) (node (node (lf 303139) (lf 9150422822457658785832) (lf 303139) (lf 303139)) (node (lf 106115557105825) (lf 990906279244038224) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503584177088541540430) (lf 9445624768634053771300) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3162439))) (node (node (node (lf 900812293645844612) (lf 1116998270033264704) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288719375) (lf 9298240000213807661152) (lf 3288719375) (lf 3288719375)) (node (lf 184724396580942) (lf 9445804897225986129928) (lf 184724396580942) (lf 184724396580942)) (lf 2039929)) (node (node (lf 2214797321) (lf 123157785346106) (lf 2214797321) (lf 2214797321)) (node (lf 846777897163571364) (lf 1153019920293822476) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16846119067) (lf 8781343811501069385742) (lf 16846119067) (lf 16846119067)) (lf 70926889525313)) (node (node (lf 990895282853224602) (lf 9150539907251877609496) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472891) (lf 936847139790258212) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876133) (lf 8781587012478017601562) (lf 1876133) (lf 1876133)) (lf 3244321)) (node (node (lf 125905424130211) (lf 109962841129006) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369609417) (lf 5682227753418909384712) (lf 15369609417) (lf 15369609417)) (node (lf 9372026984762097385646) (lf 8117504237917893689392) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3227993))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 109963646435386) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125358017413252) (lf 7305541231908302716936) (lf 125358017413252) (lf 125358017413252)) (node (lf 70926084202577) (lf 130853695766576) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1171595) (lf 85772107743256) (lf 1171595) (lf 1171595)) (node (lf 61027123601455) (lf 9372063014101892137072) (lf 61027123601455) (lf 61027123601455)) (node (lf 123709085573321) (lf 6936615359831718608908) (lf 123709085573321) (lf 123709085573321)) (lf 8523849851)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (node (lf 466983) (lf 720654013691068430) (lf 466983) (lf 466983)) (node (lf 53332555816989) (lf 7305631307199385174030) (lf 53332555816989) (lf 53332555816989)) (lf 70926084087873)) (node (node (lf 18144022454287) (lf 9298167903037351002136) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557073053) (lf 12013830180) (lf 106115557073053) (lf 106115557073053)) (node (lf 13208400242012121219110) (lf 9445804907121590779930) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195173))) (node (node (node (lf 729663413244969092) (lf 3309933) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8486285992611741450374) (lf 1026943871886327904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 6493947543058389352456) (lf 14027399367) (lf 14027399367)) (node (lf 16174948529) (lf 9445723866517553774662) (lf 16174948529) (lf 16174948529))) (node (node (lf 1216014782356905990) (lf 98966515908636) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071961176731410598) (lf 846751504722788360) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 7674566187574735667212) (lf 14295916691) (lf 14295916691)) (lf 8389615709)) (node (node (lf 10404369013426366930962) (lf 131956831289446) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515577) (lf 1112519959374577678) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 8117360104038119899150) (lf 139103053717661) (lf 139103053717661)) (lf 9482761497348356702400)) (node (node (lf 855771900802154638) (lf 7822284264148849655836) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8523341871) (lf 1112519961656279088) (lf 8523341871) (lf 8523341871)) (node (lf 16711999657) (lf 8117459193125526880288) (lf 16711999657) (lf 16711999657)) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 11879653541) (lf 9298167921729048674362) (lf 11879653541) (lf 11879653541)) (node (lf 1695883) (lf 6936714436824497684488) (lf 1695883) (lf 1695883)) (lf 1859795)) (node (node (lf 945853788618670227) (lf 11678351406) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030849705) (lf 639588120886624268) (lf 132503030849705) (lf 132503030849705)) (node (lf 135254360342726) (lf 96766418878476) (lf 135254360342726) (lf 135254360342726)) (lf 1139548161054572732)) (node (node (lf 4093878299) (lf 6420178589958019465240) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 16577151002) (lf 16711622809) (lf 16711622809)) (node (lf 70925010214945) (lf 8781641049076476379150) (lf 70925010214945) (lf 70925010214945)) (lf 3178765)) (node (node (lf 106113677893785) (lf 6862972514117985091624) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567457) (lf 990900781685899334) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040943843) (lf 8117360116132747804708) (lf 16040943843) (lf 16040943843)) (lf 3522875))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 1080987069293920352) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731087) (lf 7674737322161552801800) (lf 7449731087) (lf 7449731087)) (lf 16443547861)) (node (node (lf 10268893319) (lf 131953073193006) (lf 10268893319) (lf 10268893319)) (node (lf 1482931) (lf 936847138179645452) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 8781641047976964751372) (lf 1794139) (lf 1794139)) (lf 70927023841377)) (node (node (lf 103914654638235) (lf 8486313005409049673752) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 1112510064977739808) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 8781442897289941483546) (lf 15772475619) (lf 15772475619)) (lf 3293461)) (node (node (lf 15235063971) (lf 9298023796645367906344) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695649) (lf 13959618640) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507192058031) (lf 120957285662756) (lf 132507192058031) (lf 132507192058031)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3293533) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 1116998272247857216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736550504854511682) (lf 8781280757807751200776) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8657969201) (lf 108864268189756) (lf 8657969201) (lf 8657969201))) (node (node (lf 17985282052) (lf 95667712540696) (lf 17985282052) (lf 17985282052)) (node (lf 7449468943) (lf 1112466082901360648) (lf 7449468943) (lf 7449468943)) (node (lf 132506252353737) (lf 78074720927756) (lf 132506252353737) (lf 132506252353737)) (lf 8523833403)) (node (node (lf 101165808427158) (lf 139650862661696) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515687) (lf 792711607729127438) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 8781370833098833657870) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224751857)) (node (node (lf 10551816850933027127318) (lf 7084306414808068325404) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 7084401006900703232156) (lf 1153019921904435236) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007367) (lf 8117306070738196004896) (lf 15504007367) (lf 15504007367)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1135043457082949752) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399305) (lf 84671522357256) (lf 14027399305) (lf 14027399305)) (node (lf 2023669) (lf 120960238452816) (lf 2023669) (lf 2023669))) (node (node (lf 96217938911367) (lf 131951865233436) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 936823497270362120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 981902380739747986) (lf 9445453618654073847820) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389566557)) (node (node (lf 120407194837147) (lf 139654083887216) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543145) (lf 1112479278249050138) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811278492) (lf 8117414147233648443406) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3260675)) (node (node (lf 53328528793625) (lf 8855401011470265925660) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 990895284127760444) (lf 12953575583) (lf 12953575583)) (node (lf 16175112361) (lf 8117504229121800667168) (lf 16175112361) (lf 16175112361)) (lf 3326257))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222793) (lf 8855446067257749012544) (lf 101716705222793) (lf 101716705222793)) (node (lf 1712333) (lf 8781388844198808289288) (lf 1712333) (lf 1712333)) (lf 8389599349)) (node (node (lf 10182981046451145162756) (lf 1638572) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 132504104607917) (lf 806234502648332300) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510272597) (lf 103363488743436) (lf 6510272597) (lf 6510272597)) (lf 14093889002893577470014)) (node (node (lf 51131384569883) (lf 810742501127651352) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550665754) (lf 806234503990509600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345375905) (lf 6936696432321592819738) (lf 141302345375905) (lf 141302345375905)) (lf 3293453)) (node (node (lf 864779649745649816) (lf 7084360464600666636328) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241696) (lf 1071965570347876403) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 200119438671972) (lf 8117414159328276348964) (lf 200119438671972) (lf 200119438671972)) (lf 3309885))) (node (node (node (lf 1188972292462395396) (lf 810734803673841694) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 96768634421388) (lf 1135039060915486832) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448463) (lf 114358336749576) (lf 14027448463) (lf 14027448463)) (lf 1040503)) (node (node (lf 10671546503) (lf 102266661453876) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 9395658764) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 5903651735997144842254) (lf 6107586587) (lf 6107586587)) (lf 70927023808577)) (node (node (lf 121508719730843) (lf 954873082366558232) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 1153009474127421472) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 8781496940485470027802) (lf 1876069) (lf 1876069)) (lf 3244315)) (node (node (lf 55528894275619) (lf 1144024267790204968) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595545760) (lf 1112519963803762768) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140203773452463) (lf 140748495257636) (lf 140203773452463) (lf 140203773452463)) (lf 3440975)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 123158725492832) (lf 6912598055) (lf 6912598055)) (node (lf 1035945575865450695) (lf 6493893499862860808200) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 17248952559) (lf 8781641074365243818044) (lf 17248952559) (lf 17248952559))) (node (node (lf 774704907278172292) (lf 13423018008) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524477583) (lf 806232303356608520) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069898670284) (lf 7305604284502109274124) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16980599003)) (node (node (lf 1269787) (lf 15436677222) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 936847138313863182) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441811996) (lf 7305649321597894688782) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141303956250849)) (node (node (lf 88521357582479) (lf 810742501396086812) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 990890336124108848) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 7674638256163890004000) (lf 131407143297191) (lf 131407143297191)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218145800) (lf 9297996778346138517550) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 745551) (lf 6936696422425988169736) (lf 745551) (lf 745551)) (node (lf 2007219) (lf 140751448047696) (lf 2007219) (lf 2007219))) (node (node (lf 927837191354310794) (lf 102265185058846) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 62126769446959) (lf 1112510063367127048) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852499029) (lf 7674584201973245181964) (lf 7852499029) (lf 7852499029)) (lf 141304224768221)) (node (node (lf 8043618171440365453450) (lf 774704908015468568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 1112492472388780058) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 8117459183229922230286) (lf 8657838173) (lf 8657838173)) (lf 3547567)) (node (node (lf 10625612834976808796184) (lf 783720904437121064) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 16577429564) (lf 17114325179) (lf 17114325179)) (node (lf 16712081609) (lf 120957017227296) (lf 16712081609) (lf 16712081609)) (lf 3473717))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 9150666030031676768320) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679501) (lf 7674638242969750470664) (lf 1679501) (lf 1679501)) (lf 7852564533)) (node (node (lf 10182981059645553180676) (lf 16644407416) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1080969475564880044) (lf 806241099718197260) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510272537) (lf 108861046964236) (lf 6510272537) (lf 6510272537)) (lf 140204578824383)) (node (node (lf 33537319477261) (lf 1008900884732313624) (lf 33537319477261) (lf 33537319477261)) (node (lf 855787295844221082) (lf 891811143248035872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214430625952) (lf 7674584209669826576410) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3244303)) (node (node (lf 1008911880453079192) (lf 9371756729744811786280) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744817) (lf 1153030364848906310) (lf 141300197744817) (lf 141300197744817)) (node (lf 200119438671972) (lf 8117459195324550135844) (lf 200119438671972) (lf 200119438671972)) (lf 3440961))) (node (node (node (lf 92919001325701) (lf 1134999473396146216) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 9150593984532266614870) (lf 1433647) (lf 1433647)) (node (lf 1071971074416623758) (lf 9445723832432693313544) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2089207)) (node (node (lf 1677910025) (lf 131953475846196) (lf 1677910025) (lf 1677910025)) (node (lf 103916265447589) (lf 1071955127001006092) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846135515) (lf 7305604285601620901902) (lf 16846135515) (lf 16846135515)) (lf 70926889590897)) (node (node (lf 121508719730829) (lf 1117002668952191000) (lf 121508719730829) (lf 121508719730829)) (node (lf 11658900736126696718364) (lf 846775147242684452) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876195) (lf 9445624763136495632410) (lf 1876195) (lf 1876195)) (lf 3440927)) (node (node (lf 10773348921001831055364) (lf 9298275998224501112872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 15973376110) (lf 581699) (lf 581699)) (node (lf 9372026984762366017710) (lf 8117459201921619902512) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 139651399909502) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575865442438) (lf 8117206978352254140424) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 141303419363505) (lf 114362497499206) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7527046286980775231620) (lf 86871887822876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221903) (lf 806241099449761800) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 6051252709085342334988) (lf 6107619411) (lf 6107619411)) (lf 17114816699)) (node (node (lf 50031738707987) (lf 17047289982) (lf 50031738707987) (lf 50031738707987)) (node (lf 2023615) (lf 9530433550) (lf 2023615) (lf 2023615)) (node (lf 123709890928845) (lf 8781388847497343172622) (lf 123709890928845) (lf 123709890928845)) (lf 9482770506747171700928)) (node (node (lf 7010483411371519295630) (lf 1135001674567352348) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523358271) (lf 11812134960) (lf 8523358271) (lf 8523358271)) (node (lf 15504023753) (lf 7305757417884556427296) (lf 15504023753) (lf 15504023753)) (lf 3309867))) (node (node (node (lf 1155205) (lf 3473779) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 8855274923874838855732) (lf 11879653543) (lf 11879653543)) (node (lf 1794253) (lf 87970057289736) (lf 1794253) (lf 1794253)) (lf 2023603)) (node (node (lf 221203) (lf 102265856147496) (lf 221203) (lf 221203)) (node (lf 1369155862660497448) (lf 1071955126732570632) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16443482325) (lf 9445471633052583362572) (lf 16443482325) (lf 16443482325)) (lf 139104664395965)) (node (node (lf 18143888236557) (lf 900805697581842456) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 936847139119169562) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313249) (lf 8117504219226196017166) (lf 70925010313249) (lf 70925010313249)) (lf 3227913)) (node (node (lf 10625756967207516209176) (lf 109962706878504) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 936857586157355078) (lf 1581121) (lf 1581121)) (node (lf 1080990369708572840) (lf 140748226822176) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 19998916654) (lf 9372062987713613070400) (lf 19998916654) (lf 19998916654)) (node (lf 7449747535) (lf 7305757404690416893960) (lf 7449747535) (lf 7449747535)) (lf 16712114357)) (node (node (lf 2080563219) (lf 102266258800686) (lf 2080563219) (lf 2080563219)) (node (lf 434227) (lf 891789696731340812) (lf 434227) (lf 434227)) (node (lf 8120868889) (lf 114358605185036) (lf 8120868889) (lf 8120868889)) (lf 1148555360443678910)) (node (node (lf 6241361933) (lf 7084333434206809341976) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026805) (lf 1112503467907874848) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778806307) (lf 7305703371390492999706) (lf 6778806307) (lf 6778806307)) (lf 3178773)) (node (node (lf 6644080675) (lf 9297996775047603634216) (lf 6644080675) (lf 6644080675)) (node (lf 141300197728433) (lf 990906275217506384) (lf 141300197728433) (lf 141300197728433)) (node (lf 13503584177088541540398) (lf 8117504231320823922724) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3211591))) (node (node (node (lf 7379454317793297612932) (lf 1135012668542779456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449485359) (lf 9372026976508780085344) (lf 7449485359) (lf 7449485359)) (node (lf 184725470322766) (lf 5682236762817187397644) (lf 184725470322766) (lf 184725470322766)) (lf 13872528070710259515448)) (node (node (lf 270361) (lf 131953878499386) (lf 270361) (lf 270361)) (node (lf 9002857885867424759972) (lf 806229005224329230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126020867820241050) (lf 9445426598155821203470) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 70926889394241)) (node (node (lf 990895282651873420) (lf 8265105198911463276568) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399665325) (lf 936838890433151012) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443547813) (lf 9445669799132769419290) (lf 16443547813) (lf 16443547813)) (lf 3277089)) (node (node (lf 99517413499043) (lf 864790096044884020) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758963845) (lf 5903588682303826657288) (lf 13758963845) (lf 13758963845)) (node (lf 1974385) (lf 114361021104176) (lf 1974385) (lf 1974385)) (lf 3277145))))) (node (node (node (node (node (lf 155655) (lf 3195229) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 1080966176693944378) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125358554284164) (lf 7674476113383164837896) (lf 125358554284164) (lf 125358554284164)) (node (lf 70926084202545) (lf 140749300564016) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1269899) (lf 86871619387416) (lf 1269899) (lf 1269899)) (node (lf 61026184060943) (lf 9372081028500401651824) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353743) (lf 7305550241306580729868) (lf 132506252353743) (lf 132506252353743)) (lf 8389615707)) (node (node (lf 101715631349897) (lf 131954281152576) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730989123072213014) (lf 806234502782550030) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605909) (lf 7674566188674247294990) (lf 68725718605909) (lf 68725718605909)) (lf 141304359002353)) (node (node (lf 34636831121435) (lf 774711505353768988) (lf 34636831121435) (lf 34636831121435)) (node (lf 139101174472877) (lf 16577232932) (lf 139101174472877) (lf 139101174472877)) (node (lf 13208400238163494748198) (lf 6493992592248802672672) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 1080987067414872160) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 6936669400828223897608) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419117745) (lf 130855172161606) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1216014783430647814) (lf 102265050841116) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1071953480082833550) (lf 891811141637423112) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698602707) (lf 8117288045344570212364) (lf 14698602707) (lf 14698602707)) (lf 8658067549)) (node (node (lf 10404369013426501148690) (lf 138553901154406) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543157) (lf 1153019920428040206) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344076) (lf 96766553096206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3162371)) (node (node (lf 855771350710796430) (lf 7896071240443822080028) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 891816085010481203) (lf 8523341855) (lf 8523341855)) (node (lf 15503794345) (lf 108862389141536) (lf 15503794345) (lf 15503794345)) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 963880284305670208) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 7674584199774221926408) (lf 1925339) (lf 1925339)) (lf 1859763)) (node (node (lf 5704491027) (lf 12081004596) (lf 5704491027) (lf 5704491027)) (node (lf 132504104607919) (lf 1112467182681440268) (lf 132504104607919) (lf 132504104607919)) (node (lf 135254360342678) (lf 8781442889593360089100) (lf 135254360342678) (lf 135254360342678)) (lf 1153060609204125884)) (node (node (lf 6241361947) (lf 900806797093486616) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 1071941381091909658) (lf 1531963) (lf 1531963)) (node (lf 141302345474257) (lf 9445723835731228196878) (lf 141302345474257) (lf 141302345474257)) (lf 3195149)) (node (node (lf 123705863938201) (lf 7084333443002902364200) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953509409) (lf 990900777659367494) (lf 35737953509409) (lf 35737953509409)) (node (lf 16846282987) (lf 96768029491236) (lf 16846282987) (lf 16846282987)) (lf 3178813))) (node (node (node (lf 22541666164743) (lf 702645109250031640) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915460010125) (lf 1117015866312949856) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920481182758518798) (lf 8117459179931387346952) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16443547829)) (node (node (lf 14429659287) (lf 136351119769646) (lf 14429659287) (lf 14429659287)) (node (lf 1532083) (lf 936825696293617676) (lf 1532083) (lf 1532083)) (node (lf 6241869907) (lf 130851279847436) (lf 6241869907) (lf 6241869907)) (lf 70927023841345)) (node (node (lf 121506840682651) (lf 8855247886883911794712) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860061) (lf 12013797408) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504007331) (lf 7305757414586021543962) (lf 15504007331) (lf 15504007331)) (lf 3326229)) (node (node (lf 1017911383462019235) (lf 9371810772940340330536) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197630113) (lf 16577593424) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203907735727) (lf 8781641061171104284708) (lf 140203907735727) (lf 140203907735727)) (lf 3260747)))) (node (node (node (node (lf 548883) (lf 3342685) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 1135012670757371968) (lf 3154452519) (lf 3154452519)) (node (lf 12027664488512300269574) (lf 5682236760618164142088) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7583965233) (lf 8781541995173441486908) (lf 7583965233) (lf 7583965233))) (node (node (lf 17985404941) (lf 98966247473176) (lf 17985404941) (lf 17985404941)) (node (lf 61026049777679) (lf 806222407751811080) (lf 61026049777679) (lf 61026049777679)) (node (lf 8855446076609906966728) (lf 8781289767206029213708) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8255135803)) (node (node (lf 101165338640520) (lf 14228717652) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515671) (lf 846775145766289422) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 9445453619753585475598) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224751841)) (node (node (lf 88521357615255) (lf 8855193845887406506012) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697964) (lf 891811144321777712) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040911047) (lf 90170691190816) (lf 16040911047) (lf 16040911047)) (lf 3375401))) (node (node (node (lf 106501) (lf 3342703) (lf 106501) (lf 106501)) (node (lf 31338833158153) (lf 1144050656337707128) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646729) (lf 8781343808202534502408) (lf 1646729) (lf 1646729)) (node (lf 2056437) (lf 8781641085360360095824) (lf 2056437) (lf 2056437))) (node (node (lf 783713206178758790) (lf 138548935098396) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1450033) (lf 990866690986631176) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 6493992581253686394892) (lf 1744981) (lf 1744981)) (lf 8389566525)) (node (node (lf 6862900449933387776138) (lf 138555109113976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 806241100657721370) (lf 4362543129) (lf 4362543129)) (node (lf 9298154428528259072156) (lf 103363622961166) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293443)) (node (node (lf 53330676293663) (lf 8855446047466539712540) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 990895280101228604) (lf 17114341567) (lf 17114341567)) (node (lf 16711983305) (lf 114359947362336) (lf 16711983305) (lf 16711983305)) (lf 3375413))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 12416589993) (lf 9150593972437638709312) (lf 12416589993) (lf 12416589993)) (node (lf 14832771277) (lf 9445471630853560107016) (lf 14832771277) (lf 14832771277)) (lf 8121131061)) (node (node (lf 10182981059645553180690) (lf 14228488276) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 864788446912544936) (lf 738667312688955404) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885333) (lf 8781496932788888633356) (lf 8120885333) (lf 8120885333)) (lf 14093889002893308969022)) (node (node (lf 2214830093) (lf 109962706747416) (lf 2214830093) (lf 2214830093)) (node (lf 105016045559963) (lf 846764694902824992) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589652176) (lf 87971265249306) (lf 140752589652176) (lf 140752589652176)) (lf 3326221)) (node (node (lf 1008894837821505688) (lf 8264952085320225423400) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268019740704) (lf 1071965574978715718) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 24428544100) (lf 103365099356196) (lf 24428544100) (lf 24428544100)) (lf 3350935))) (node (node (node (lf 9740061028098481635332) (lf 954849991749959710) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103365905588364) (lf 8265105231896812109908) (lf 103365905588364) (lf 103365905588364)) (node (lf 16040714439) (lf 8781587002582412951560) (lf 16040714439) (lf 16040714439)) (lf 974951)) (node (node (lf 14429708439) (lf 105565196386356) (lf 14429708439) (lf 14429708439)) (node (lf 4094107701) (lf 12013633548) (lf 4094107701) (lf 4094107701)) (node (lf 8255135771) (lf 6051225688587089690638) (lf 8255135771) (lf 8255135771)) (lf 70927023743073)) (node (node (lf 103914654638221) (lf 963880281621315608) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810909) (lf 1153019921635999776) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778806309) (lf 7674737332057157451802) (lf 6778806309) (lf 6778806309)) (lf 3277083)) (node (node (lf 55528894308389) (lf 8412724196293774934056) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595480224) (lf 1153035865829670992) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143362735) (lf 9445804912619148918820) (lf 131407143362735) (lf 131407143362735)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 125357748748388) (lf 11342766243) (lf 11342766243)) (node (lf 963883583378350214) (lf 6936615357632695353352) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175194321) (lf 130854501072956) (lf 16175194321) (lf 16175194321))) (node (node (lf 918820095354028164) (lf 123155503644696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403519221927) (lf 806234502379896840) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069898670280) (lf 7674539165976971395084) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16980598971)) (node (node (lf 50031738724379) (lf 16107765872) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466519) (lf 990890333842407438) (lf 1466519) (lf 1466519)) (node (lf 123709890978005) (lf 7674584203072756809742) (lf 123709890978005) (lf 123709890978005)) (lf 141303956250817)) (node (node (lf 105014166282383) (lf 837764099160358940) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592315) (lf 1112510066051481648) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 8117360113933724549152) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3539313) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 9298023799943902789678) (lf 97318121824421) (lf 97318121824421)) (node (lf 745539) (lf 7305631303900850290696) (lf 745539) (lf 745539)) (node (lf 2056439) (lf 130856648556636) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574514024582) (lf 105563719991326) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62126769446953) (lf 12013600776) (lf 62126769446953) (lf 62126769446953)) (node (lf 761941) (lf 8117306059743079727116) (lf 761941) (lf 761941)) (lf 139105067049149)) (node (node (lf 8043618172539877081226) (lf 6420169582758764707864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 891811142845382682) (lf 12416622761) (lf 12416622761)) (node (lf 6510321697) (lf 108861181181966) (lf 6510321697) (lf 6510321697)) (lf 3383707)) (node (node (lf 10625756950164884652056) (lf 810742502201393192) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 1071960072789655603) (lf 12819226783) (lf 12819226783)) (node (lf 16174882985) (lf 8781641058972081029152) (lf 16174882985) (lf 16174882985)) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 3959808035) (lf 9298239982621621616704) (lf 3959808035) (lf 3959808035)) (node (lf 14832738445) (lf 8117360100739585015816) (lf 14832738445) (lf 14832738445)) (lf 16980582645)) (node (node (lf 1677910035) (lf 16912842876) (lf 1677910035) (lf 1677910035)) (node (lf 1080969475564880040) (lf 792710508217499660) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120885273) (lf 8781541968785162420236) (lf 8120885273) (lf 8120885273)) (lf 9445881521099734106302)) (node (node (lf 51129505521677) (lf 1116987275789402136) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126004373065261234) (lf 936836688792412192) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589553824) (lf 90170288537626) (lf 140752589553824) (lf 140752589553824)) (lf 3260687)) (node (node (lf 1008911880453062808) (lf 7084387486198430908456) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744801) (lf 1153057307581481030) (lf 141300197744801) (lf 141300197744801)) (node (lf 1957999) (lf 108862657576996) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 756688309476966532) (lf 131952938975299) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288719399) (lf 9298194964217533874272) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 130851011411976) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 18143619768329) (lf 138550545711156) (lf 18143619768329) (lf 18143619768329)) (node (lf 134702591025317) (lf 1071933685114978316) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853147) (lf 7674539167076483022862) (lf 14832853147) (lf 14832853147)) (lf 70926889590849)) (node (node (lf 846764701413228684) (lf 7896161310237346398232) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557187757) (lf 891811143516471332) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789605) (lf 8117504225823265783834) (lf 15369789605) (lf 15369789605)) (lf 3178785)) (node (node (lf 10773348927598900822020) (lf 9372062974519473537064) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 1153052358504087662) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 108863462883376) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 963886880033259604) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 78074452492296) (lf 14027399367) (lf 14027399367)) (node (lf 132507191877809) (lf 8781587036667273412678) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1171471) (lf 92369446043676) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1112485874110955528) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 6493974566855176880140) (lf 6107586579) (lf 6107586579)) (lf 16846250171)) (node (node (lf 10404224882845128286226) (lf 131956428636256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1368215) (lf 16577052686) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 9445471634152094990350) (lf 139103322218709) (lf 139103322218709)) (lf 9482770506747171569856)) (node (node (lf 720663361889681550) (lf 900815593455075356) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228341807) (lf 16577331248) (lf 4228341807) (lf 4228341807)) (node (lf 15504023721) (lf 8117414157129253093408) (lf 15504023721) (lf 15504023721)) (lf 3326251))) (node (node (node (lf 1351813) (lf 3506547) (lf 1351813) (lf 1351813)) (node (lf 11342766217) (lf 9297996781644673400884) (lf 11342766217) (lf 11342766217)) (node (lf 1925325) (lf 8781370829800298774536) (lf 1925325) (lf 1925325)) (lf 2056419)) (node (node (lf 679955) (lf 105564391079976) (lf 679955) (lf 679955)) (node (lf 1369155863667154990) (lf 1153019920025387016) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 134155184283858) (lf 7305703363693911605260) (lf 134155184283858) (lf 134155184283858)) (lf 1153060609606975708)) (node (node (lf 33537319477275) (lf 8855139800492854706200) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 936833392875012122) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 114358739402766) (lf 8657838161) (lf 8657838161)) (lf 3260681)) (node (node (lf 106113677910173) (lf 1008900885806055464) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356162593) (lf 936857582130823238) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117019166727536808) (lf 9445804910420125663264) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3473719))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 19998916642) (lf 1080980472224153684) (lf 19998916642) (lf 19998916642)) (node (lf 5436465167) (lf 8117414143935113560072) (lf 5436465167) (lf 5436465167)) (lf 16980549861)) (node (node (lf 5838725143) (lf 105564793733166) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 891811141905858572) (lf 483379) (lf 483379)) (node (lf 8120967193) (lf 8781587004781436207116) (lf 8120967193) (lf 8120967193)) (lf 2105473)) (node (node (lf 6241624093) (lf 8264925054926368129048) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026781) (lf 990879885126164512) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023779) (lf 7674638252865355120666) (lf 15504023779) (lf 15504023779)) (lf 3195157)) (node (node (lf 319523) (lf 9371783751342576058408) (lf 319523) (lf 319523)) (node (lf 141300197728417) (lf 1112510068198965328) (lf 141300197728417) (lf 141300197728417)) (node (lf 13503521126143398363182) (lf 114360215797796) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3227975))) (node (node (node (lf 900812294652502150) (lf 1117024658312331376) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941189316623) (lf 9298276029010826690656) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513271053890756686) (lf 5903597691702104670220) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17249018101)) (node (node (lf 204809) (lf 138550948364346) (lf 204809) (lf 204809)) (node (lf 1098981675520925874) (lf 1112473779885522958) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1810525) (lf 6051252710184853962766) (lf 1810525) (lf 1810525)) (lf 70926621089889)) (node (node (lf 990895282853224588) (lf 9150548914451132366872) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 103916399599773) (lf 1112503468176310308) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 120956614574106) (lf 1892455) (lf 1892455)) (lf 3293473)) (node (node (lf 125905424130181) (lf 109963243782196) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369674885) (lf 6051162634893771505672) (lf 15369674885) (lf 15369674885)) (node (lf 8657969263) (lf 8781587024572645507120) (lf 8657969263) (lf 8657969263)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p31517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6042e883c108b2207c42887790f4e06d415f82751eaa2094408874d011e03ec6024f619df63342795c08508b23c6c42887a7057e0b0413a80b7002a007c02885d1044e0abc4118825105620443e5874d011e30141168f2b19653d7e0068e6e9d4b10d4752881c9ebb0f0479fc4590ba2021479f881e9eb7056c0a88ca29eb320ac3e54ef98ba23be46514f098f9e1d3a093c127124f117c69b4589886a3c22093c5890302249c0c88e0d0ba235c440e884f0ed210d40934927924e38327abc4351d45249e22c8da70ba20f0440f88510f4e0afc13a892718d23d560288e8e924f369c2e883c1103e21443bc85890302249a7a9c6150da217e27a8c82b0ef93c2e78585d09e9f1e9c15f4f4d84ea3d0c15f8f498f2a213c3d24f31886a3c2e785881c97ab2144403492782a21b3e07d81b4824f0d2405e81268b13117c69b8e0d08b23ccc6348f49010a117422c85891c4e1744796881d103e335442788510f2a1e9c05a8275057e09741af83490c2a35c40b188ac8b1311747988f4d010a11647158bd50c5e174440f80b51256214413a85e50bce1e9c4938933057e0af41088589073a1b3c40c884b10c13d3622c8f4b1e5a33527a5c0851e3e00540584f499b4e174440f88510fe23d1e2a084829e8b208c74085109e8709d47a0c34904b93cfe42887a71e7b0afc13a80b49e7715142414f398cc21b02793c0831e4d3cde0ac85109e6b115401e857b08093cce0428f269e63174440f88511e5f1fc47944f2d80523bfa795c37505da09bc1014f298a7e120a793c05101613c960aa808e9e47023c3a78f218f9e1fe42414f1f88ae021478ec171012d3c6e40f85d09e3300a40464f17887e10ec2c78f158c3217da789c2ed04113c46014806c9d4f04f47538eda9e1f20ac3b74f0d811e1d14785c84f0ed23c261a481229e0f00e403e4f0580ae108c20c4f0383d209b2780c22305493bfe779808c859f09841674efd8d62058477dc5d11df3392c0474ef78ba20f96765880c87af0f5c1f283229deb0bac17480249de7392c2e84eed845a07c2774c5330a8236d2773c45308763ba47738eed00ba3b92778c10700f13bbe2998ce29ddb117c775c5331a853ba622d85331c413b9e22e85331c6d3b962c7842108313b8e35185d09dc320443d54edf8ff2203c23d84350a1d3b7676e8edf0a6638e276fce351dbb14fc29a8e2c9db700bc0a7808a9db301ec03c834302193b5e0ca819706453b5601c84049da708442c24ed18a76120a767c02f01223b3672585ce9d9720444124ec9807e101a441c0eb098d1d8e33a83b50ec51b6633a86d887030e0434b86c090ff0b9419c82fe86ab0b9c1aa487b8c36125241ac83510f6220c37d887e9d8f076c72347518ea2213c39c4ec58c421252761c0431d8302343a388510e7601aa3f5c7eb08713afe0468ebd88f63aee3a787cf0ff10d561d983548d0719cc341487990861cf242dc87910b53ae63a98eb790a2207a736c6731cd93ad61d7870b07e13ace071810c869b0b7c1a64eb1861e0c2c0ce4eaf86160432756c7d11d57217442d47b18f620f2a750cea110c6021c0428d63030a349a750c1a91d413aa618d83f0839307241f74ea78e8a3a9642787691d4702f409044c989421322730c02f01151ece42587b28f8721743e14881877217da3dbc231060e39843c747358e6a1eda43ec52102f121e642e8844906b20d437b86f510f120d6440870110f91e4e41a87929d43021c042819e9d3f1f54424c84b10910c0e17283029d3b0b9419a82fe83471e44423419f833e0c6c0d14e9b836e26363a3881b90a21de23ebc7350fad1ee641a881a8f631f4c3c8c8570f611d8e34e86d88e6f1cdc3dc830686331f5442587908603199c15442fd85ca0bf2154c2e506010a9e1538319055108960f182248d8f20ac3b146c389ee04c231bc193031e04d417383570c6e0c8a17dc2e505f518be363862f0d850d8e4c689cd06c6275a74cc67901ce12842634e9785ce0d5274ac6610d893a4e1838e610fa10fce3178641097d044e089830f02150fbe1f9830b07dd29f65298a7d0e022a02541ca5515061b9c5424e9182e2390601e8096930700ec724497f87c60f54191497d807a39023d1c293060e1e8c42587bc92f7020c01e8455013125e6131809892ef25dc4bd897f099a260a4bbc4d912fa133c4bc44d989a613644bb4e8f810a02ca746c0ef0776131c32086d89d1700c4744c08d1d0f0af43a388510f4d087604280b1016601ec03c80ef076e0d0c10e4e4981063922742c84f0f293a0e3a58e819056202a398c7310f391e2e408878a9cff21443cb4e7d850e029a73dc0a71c9b39343cb4e7988da124a723c0311c8e023273bc46b0c2e124a73ac6b10ba539ce1168e71809201b2737c27d04b539b632b86829cd7007c00c8e6984a201ea733c85710711f6e42787da9ccb1e14428873a9cc7180c2e74e6190ba1ee272fc0fb036d39763ca884f0e89396e02780a69cb3092c03d4e5788d6124a72ac7451ca7213c3a84e51820a0c8a727c84f0ed1393642887529c972094408874c9c93114404c4e4783ea39163a4878790861e1a721c46d0165126621f84430921125e24b843b0931087633b821d064507fe23980b683f707ec0ff80249c8311542024e3f867e07140864e3d81ce131a127c24f047a0c8a2c2c55b0b09) (ReplayFast.packedGroup 6 0x3f5e0718ed89fab0f247e9c907091a24027e8c10100e13f3e07e802b01993f361e485431f9703f40de410b821638327e4c50f1f8f2f543f84fc58ada12bc2044fc3903e21443f84f738e423dcc2fc4f238a76055c79146cf88a63eba093c42b0925042e093810b0d9d3f060808899120e0cfc1f4831b021d3efe0668fbd8e761d7e428875e9f77210c39e80709f7318847dbc44d09293ece18d83e88217042c09386a91f66151c7144fb3824e3ecc0854fb58e963d440de4fb38d52116422784950c4238a27d8c03f08113ebe29384bd09763e5a7d6c0fd03693eae07e80cc9f53185c2474fa78856095a7d2c8430ec13e8e05e81249f4308641524f9f81fe01c601580709f3b0b9c1ab4f9b8c42123a085c10b1c391e0622b808302e21e027c7c0fb1eae06d47b3c7691e43213c3bb410b824e042c367c6b11c41042e22f86cf01060abc22b810b02e234dc3c0cf671e3d042e3678457024e1a8c6d3810b03023c846b8816b09ee14b4298878102a23dd27c6c051006a01ea790c3c108be34dc09f8f8c8f033c843c04f8d9eae1da442787a50eee0b040da822701e603ec7c68c688217117c69b8da71e36115c04184591e4e31a47c78d7102d613dc098801d018202dc225810b0bc6054407d893e9f1f117c7c78d369f331fe47c8c7cf0f013e3e09f84591e4e31a41e08083086a02f407d802b1f22210c3b080cb05da0d9417881251bae1da401d884f103a1e942e782bf058215b413a82271f1e08227c8c76d1f213e5e7ca844a899319e42644f958b8e17143254f8d80a200d403b4f6f9e9a02d2367c1270d9e3dbc7c64f93810a02d27c6c6b119a53dd61e081ba8d9f049c367845319aa1aa4714854b1f1a13dc7ba8d71011e1d1442787691f2310d405e834902493e3e00f80b69f1b1a8c21a852d0a4e04e40b384af011e35c401780bd0e8a1d2442788430ed21d84092836501a53e2e1eb83230d021c927c4c015003e09bc10346cf9c3a116422f8da71a6e33541e080851e4a05543a68747102221443d58779057e09d474780b500a206043678c689f0706040dd4f4390221e747a14f6d84de266278dce1d1df311747134e9184de282a704c27d057d049e0938e0c983320742e848d9817a032a2dac0870895095e22785490921049e12b84350b6a049c46c85d11c42057c7b648d988a2020c15781711ed5049e2da8257024e10d42e888231056202c46a8e1b02be3dfa46ac08308ae3a422dac2571c12049c22c8c191df23e0c157826f1e36234c46b88cb0dbe18bc2278549092223442da88d50dd623643488f87875e1b627c1c1271c12306477c83c31e353dbe77e8e209ed3113c2a48f65885a124278dc2af04de234c78d861b1c513d862f1844a9e370abc153827b11893be67b78c86940f09bc74b8a069b57195c3624c1999a2056c7b0425784ae05446d347ed8d2e0d5a233c035012d095e77c84670782382409387ed0ba2207440f8823109e214441587270ef21e9c3e5880b05820dcc1ba832904f63e0c22883c1010610d41a48cf504ae00d404b816b1a6a2c4e29b85108fdb0f047b444679df238240938da31a0a17442288465103e208c6d4885110561e9c4058f651b560f0c78d4257873e0b7c1078b131832095c13e843308ce1fb442587bd060e011407b81b501ba00ac0094f8384f634ca7adc0fb00d13c6e13d82be9df33d6c7048ef907823c6c42887a7057e174441288110e9a023c13d8c869e7f058c79f80969d4b3d0475285d08f9321443e44f5d93ba0d744e94f31867e0fa2795c3491e820dcc3ca884f0f8d3b1621a881d104a213c40887690e9a048400180909d4b3a1440e4e09810a049c1578f311d8a38242288f5d1d8a3cac7988f83030206447528d669f0b1dcc2e887cf104d3e0e22c84351e96382c7c0c5d11edb208c415880b1efd3b167958f31010a049c15784591d8a04e47b68f81032205146b74f81827202147a580b11c36007400a814d012e35bc79fc43d02613b1676285d090f7153443d4ec59e563cc40938f3f030206447c08451103e21443d38ec508a2021436f83c3057e09d472180151e3e025c31781bf12153b1622c8ec49f0310d47858d6e9e7f049c7988f2b010a11647938f4b016202d402082751e7e174421a881f1046214441587a710160afc1e18f810a6215342888e249f03207c42887a7057e0ef40ea80f31f013b16714854d1d893e0621a881f10462144415873b10163df46338f7f896e144a7bec02b00d53cfe22c8f4b1e4e10d479f8c651c3617441de881d1042208c427884310561da43b0880b0a2214c40e981d502c603cc6b780bd005604941ae80ca9e633cc46648f6f805e3bfa798cf2b1e623dbc0c88f749ef7113c7bcc5491eef185c24a4f7599aa05246b84f7384ea0ef415f4f319e563dbc0c081910ba220947988811192a1d340474f718c3609bc4694f6f88b23ccc66a8f2d18d13cae7958e0c9ebb04e47b54f2b9e56049c1578f5d027205440428da31edb11447b5c0971ecf026c01d826a9ebb049c6d383c11eba060470e8f67010a1de43d381b5057e09d4721805101f631a2752cea50ba13d767ae8da69ed30afc3d38f6790a23c6a7b2c459086a186c24a85310a8e14446d24f2b88b23cac6648f2d1dfe174462e8005103a01444278e8f0f2a3d8e13a825a9e573d6c77c83c11e56)) (q (ReplayFast.packedGroup 6 0x28ac0df8361141528a622c854d0c363eda3cac6b10ba11aae23085190a563dbc3558c710e7a31e2355c6ab19c633a439ec5351fc91aae7968efd0d5238e2295c4591ef50fae15783c30d52283c5188a2907d61bac1a08a2c8a3310d428c852b1c6d146622c8fa68913042c23185190912350c68581591e95122628c81b9055e122409c86ab02aa05647f38ce28d5704e46da81611fce32a2244c1b90912042c23085190e7a0f0415786ab0a623f9471b8f8507de18bc3ca4f8588a2116430d8493085a0abc7e08c708d571cf415786ab07de18bc1e08fdd0f2b0f047f08e388d57116422884950c363d2c71b4489821611840dc85190e7a122429883c108b23f94671808f0e8e21443bc81bb037a0604799810118e1122608584610a3206e439e879508b2122424a861b0d56204441285d10d521ac471c44898216118428c81b90e7a0f041578f8507de241c2448fd28d571d34406808f19c61aac6744fd384de28227c2c10b08c214640dc87951edf0abc7b84f6d8da60a842fc4f4b8a6e3f923cace371dfa339a39ec4591b6a36ec7f285310e7a114424a861b0a6a36f239ecefd1951146628c8151055e06e428c81391fce056c65445198372042c2308463055e1cf42a383ef1fde14646858d4b07821aa430b8f6e8a331184157854707de3fbc22787951fce05ac29185191e96185c7f14f61810a3d827a5c08508b236f47c283c30d5206047b08a568f2b0abc2a383ef1fa61e52245c48b0a323db23cac08508b232a46de86a90ba23cb440e8825187a213c40880510f2a1d34059809104ea3d2a7f7cfd31b751cf6085846308c206e439e844f1eef11647bb4f859a9e36f47ab86a91f093fb61e186a91e553eb63a388510e763fa239ec44f055e11646a48dbb010a0f047d68ce709221cf40c08fed1b023dae0b58f6a9fdb3e3c2168c768e7b021479980b5016231dc13a804101f61cf27d6c3c11a921164047874d0e8e204442887ab0e761de47f681811f593fb615f8275010a3ccc05b8c7700823fae0148fe9820201aa7f3c45101063daa7f2c4350d62269a7e9c3c11fa53f8e1e089069fc31aa44854fdd8d62242a7d7c4590c2e114424a4fa3921a241437589088d5710d43558e918a7a1442245c48b010a3a447b0cf6101693e0635486b11a8d122e2458e909efb113421684029e97001412d4ec59d8a17427a0c3c1057d06e6085845b03723842786c6a70ba2208c415880b1e1714d428841b98216118c22d81b91a7d14ae3588f80837306e4085845b055e14ac7858f0d032235e43c0814d1c593c2e0dc852b0216116c15784351e1a06040c88d790f0238b43588f0a9e1b06e429580850216116c22c8f4b016202d400e801504ea3cfc7168f0d1af1206642588189e1b1ac4752452b8372042c22d852b030206446bc8cdd029210d4786452b8216116c7a0852a9e8b056c0af8cda9e83056c66e47ad8f9e1eb24d2c1d3039e0cfc1f5452b88b23ccc085845b18da14ac085845b037226947168cdd0d623cb2790c7690e31269622d8f21010a116466e8be317ce3cb404786a30d521d3471a88110a961eac15f8275016e016c02c861507ae1c843698f8a8a57042c0dc808508b6116479989a508b631b41e183bd08b6337471a8f2d0052152c04786a306c21d143a4884f10861da43b08f411af2059c27b852b0d86074425780b901e603327a0c4351f453c8622d8ea788c238ca3cbc4a10c951cf615f87a70f52214442187970e7a096c002806a9073185441c49ab8d020c8a4d3cf450ba120e6340871c8373042c22d81b91c21207e41c862a8373042c231845b08b210d40dc89a71c5a34fc6d786b102b20f042e8881f1046214441587790f4e1f2c40583750a260bb4753818113553a9e1e080831e4e31b415f82c104ea089c11680b71bbe005400f89b18af60822091c349086a048a38cc719024926b61a48c28935703240da49a9869235f24d3c1b90216116c4d2ce2d1dfa33720dccea70372155a49dc10111251c66006825e8373042c7538f4108b636bc0a8845b1b5e0f042318d3f17ce11847198531055e3df40c08719037213cc28c8517098a26a44d289a70e2a133c4d547198e361c641d683e9061e0cfc0d084cb02d626b449f84d7136106e62988daf08ae020c22c80fd037235e40b589a91276112c08985e31ea906e67ab80fd0ed23c840dc4f7d8782116c2318d3f08b23c9c6368049020206f43be882b0e7e3df27a0c5311e813dbe4d4852314ad3d06231845b08b2337469f8daf02aa0f047a6874d0e8e204442887ab0ef20afc0dd8f3d84ea06047c9412386e6048c72787c68edf3d5c3b78f4110561e6a753c10b08c6116c7538f6f1a7e174440f88510f4e1de422d8daf02a20f0422c8f3d03020afc0da82751eaa04046364f3d8782020c79e4f6f9d4e174441288110e9a042c7a6c45b19ba3c946d74ea78216118c22d8d3f1d4e1a8c085845b08ae36bc7ee83c117ce2f8c2308e33010611647b781811f5e13dc6bc8f4d1eaa3e3c6364f6f88b6115c1e08be717c61184719808308b23dbc7d74fdf8ada173a7eec139027e14b427b8d789edf13dc7b78d789d4f042c231845b1a7e042c22986a308c2116c22c8435010a38cc66e8be317ce36bc1e08f250e9a20443d582bf04ea3e4c0c08faf09ee3a9c6bc4fdb90561cfa7ecc4b70a1d) (ReplayFast.packedGroup 6 0x3cca790c057084600e47344f1d884601ea78dc0ff1e1b00a47614ec5807e114c25e857d8afa10223d5c4f50f553a9e2b68e71885e3b52733c43b088214a25d6c08503221b0c0e9801d01820f4c1f080af14570a54191482d902220b24d3c5750af2192a467c0cd0ec31d844218749012122f6239829d0bed20961f0879c8ed3013c1fa873b0ea61f74035806d014a029c20780db0746083c3b4479d80a61e7240dc3d305360b5a3cec05506451e0604184571e391dbe3a280908ed33c4403583330f6d0ae601582b888cf020c22b817108cd1d3e07f87f900d61d0e3e787428e8f00bc045867f8e9e1f3c3fc847c87af022c3a388510e760ae607f806a8103094403fc07f002a0202124c44f0a8e1252106c0491e2107b608085370379048e0248fe8816b02d44d38e1082170c1c3158e670f7502d6085860f016a183471a40b58216183c72081ed0572116405982af17c62f9c05a818103223b5c6bc820d0f0238b40a68123056a1dba106c4590bfa2f8c7388d79055e33741378149041a048a05acbe717c6116405980850bfa0abc05a80b104ea0a8400e801500b20f5c191867f0f023cfc7168d791ce205347958349056e22f4464824904d519fe5f182af04de235c46587ed041b0adc46488b906ba0cdc4634205841a006410242b983da042c3078e4108b21a8c15c854b016617f45f18be70cfe065c0ca8f8a8167021402d829f016519fe04280b501620a7c15080591f1507b6085860f1c8211640f682b90ed236bc71683c102b219fc40d8181024620947aa879c904b06640cd8be717c60a7c05683230f3a00d4129842f00f5206e7168159078211647938c6d103638b232fc65f0d8919fe6d78159086a19fc7a64123824635e23e5c4a309f91e7640d8c6c8b13066419142b98d6238b20f6c10b0c1e021415781ed03020ae47538daf0b1236bc1e08181055e33747a681550e8e21443bc8f750a6209bc46b88cb075a233a15cc1ed0302042c3078e41010a0abc7538daf0572162622b85891ed635e22c4c151078211647c78f57145631b215cc6a3030216220f6c10b0c1e021422c80b1003a1e747538daf07820ae40f6816b0d851e7622c80850162016402880150216183c72080b505420a7c13a85fd1d4e2f8c5f38daf18da0c8c1e0879d08ae025c0b580fb1af239c41a488f9067e22423cec2af1e9a09bc3a688cb10220cd43ce8bad118d1eae279864a857310d46bc813f06920dcc3e587c71056213c3cd8f2083db36bc1e082af08b233747a68f9302aa1d3413a881104de20943d5879d0f9a096c2e982b906ea07640f6856d044e0bb41028dde9d4f042c3b4c60f1c3916266d78be717c6021422c8cdd1e9a05543a28747109e21443b487791eea14c42c48d7909ee1b3a752c00900d139c674b83590b8e3db2720cea71e3536ae1f285d29763094c1914bad86ca0972589c25d11a31cc43b848cf9142232c468852507d20cfc46784db111528ae3b88f431ea928a617880d28f830c1c3ec87c0934f183c085487b8e4236ac391476b90a21daa3becfdb0ef9206e21a853710f5201e40d88069337170c2e0855f0b2d21ee288880702022144405c779037919fe3a787cf101e2c4a1abc67f0e49072601b824b0419042e085846306ae0724697448b889a100a0e4c3570372042c23082af039204e470b8fe7199a122c405815d1c25202e22c844f0a9212540a18d6b032213dc7b0448b829e36820e4c3570372042c2308459086a385c24584510392384c405887b1e1a3862405ce1308b2114421a899b0a62269c22884590c36124c2168da1101631824cdcda11c260abc24a861b0c5e38641f7899a8393122c1578fe70f023684514854703923f5470c4a2988c23ebc70b448b88c2385c2458a28934f386435389a69453384c66682af011e1d3440888250ba21a9c7b88e188917118470b8459089e3de42454a0b8e76281e42887468917113c66684611c2e0abc22c8da1011e1d1c4288779140e14c42a38e1907de0f247c1848a940f11847bb8e16934b2eb45d8832293370f2429e86a714a1202e080811311311cf60158e708d5701242f3c02b1fd1122601f840487d701247f543578372042c23182af09120d5c1f581391fce056c64643eb88c611846a48459086a1aac6a186b10ba2208c415880b0a2612bc1f58c8d08a221ec2f343eb8ba22094408874d1e5a02441f58c1e8d571524227846308c23ddc6a445e788c63e042e888231056202c39e84351efe351a28cc44d1ec90fae0138f7c86af12240dc810b08c20abc22c83eb027214642f38fe706ae064404286ab1c8601444cd81451931266e0a48c2d1b061aa479646ab832209d40ad8ce919321aa475243578272021405a80b1054200744d285490a5604bc09882e709f60d5a2f3c139010a056c6738451012e00540a280b10322360228cc139010a0abc22c85191fce21ec21e844f0a560644098801d016114ae2958ce3029a3262295c14902c235fa28cc139010a056c67384511c810fae0dc84890216118428c852b055e11641f584511fce058c43d85e71f5d1a6e34d86d88bcf021422c853103823f9405a8e391afe09d47f643eb88c214642958085055e116435580511e6602cc0c08197032209bc514862f1336179c50386a907d607044ce4a079c7233a46c186b11d89266e1378a071336))) (q (q (ReplayFast.packedGroup 6 0x431e86380cca19314b429486610d26192a863c00700d539ee1468e7b1fc943160b58096a00f01442118471200d430e4be90c18ada398a749ce93079542fe25084bea17b3adc73150bb851a3f947268e5a9eaf010c7ab50b98056010c7f4873b0e721dac7298f569faf3f5c03c50b7885e3cd2266c4cd081d42d62178402a16706147c250b182d63fca810c3f5009e061439490208acf00f422a867c844308842b381e6843b105c10e8418a15f180c76750ad81de132a5d8c23f176128ae0588a2b1d1d42ae28780cd21531d9c40750a783b239ba515c3b7145542962bd8ec8a1470604058509fa13e048a850c44b026a1a7c7ce509f8e7642765038faea13700a4839d073024542661a687c58f8a18aa84bc30b0341412e0a7904b1fd1425602c805b064516260cd85889ecf13ac0c281211ece06da7d6c0431f59408e275818520460482849c0b90199424600f8208a11f1cdc3c78234a11b097c72e808e9f5712dc7d5508b9c9a02a2844c1b7210f3d443ab508581fa41ea841c0610645420608988849eaf06147ab80a4a0ff02f4066507d81f641ee08988949cab013c2318185027a029472a808aa0f314bc09a907787661fb283ac1011f6d41ce39d9071940e3b6a837c8791fd13be62378ef8a0db09ec80e506b806a025a834c7310e5d419e363874aa0cb164c20d476d9f4a1db282bc65d20ad418e23980b31dae3cca7d3c4731f4d41863338302a0bf104413a905d8afe17da82dc27b1cb61d4c5038e60a0b339fc7f2c1db1fc9415e19d8682a0ab008c10342ff86760bfa829c191016d414627c864aa09f3dfc14e80b3032e065476b824f07c20b5a751c1431d45413602483d7805205741eb504b9416022a7bccf190e8a394c7bc50498e621d92823c4731e4d411672a8e5aa05b00e481648578e9a1d143988e5310ad410e01881db012239747375041909e1d4c503808ea07f1c9c3b7503d845a03fc037503b866e19a417f50398d221b7234ec3b50d3a1b727bcc4651ef140de3dc8306a06b02c402c8322a06712842634ff188ca3fc243fc66910fd3f4e7e988049ca3041c72850319e12022a817c4a5018940b6211805700f140ae765872ea05302f40a38120a04f03a40768024a04b394c05250239e1e1d5c05250218ea60292055c0ab1c9a096a80fc6a70c1a175280ec1db04b5406e2c78414a03315b480bc42112f94056393873900d9404e2b68404a02303d4034500f84ea029a806c03303f23f14069500b80ae0092804c6a70c1a1742803c40300f2401674c8416a00309ec80090038ea6029a800ce7f04f63e2c3f14fff83b61ccc3f54f5384f639ec7a94ffd8f7a20727facff504b53fee3de88050a1d3fe625784029fef1d9c4134ff58f3e1faa7f9c455007a025a7f8c0431cf93fbe13882d88aef07942bb4fed8fb2108400a84069fd7015c3ec4fe784a20b5a7f2c28d04b53f8e238805d04ea02da7f0c1e300493f761f3861d05ad0416082823a9fb700e478ec0571e393f4e72784eb1fa604827eac7bb10c139860ae8e609fa7003c3de4fc1896e14523f0c4110bbe20b43f04fb7808601aa412c3d310493ebe014808a9f4f0a747474f8f849e0b5a7c5c01104b53e1602180a49f0711bc20b45778aee162e2c5856a9eff0a747bec4731f253de60218f77851a029a7bac043014d3dc6238805d016d3dbe21184169edb281c7b5c02f01193d860468001014d3d4e13d825c9e9b1a741da8f9c9e970a1c72d4f43800e029279fc2870bc13be62c784189dcb01743ec424d885201fa11dc23b049a0c8a769c04f081d3906238805d016125e602187451ca6029a42ec27b10af029c42ac00904b521462298ed4909f09ec72d484b8086210e13d80a68c6f021c31b421d80a20872420c13b1f1d20fe22d847c907b11cc7b0483b88e63db2415c5c71ea520a63378ed28cfb020c4bc44d989be13622c2c66f0b09161e33785868cd719ac33e46cd8cda1b32365c66d0d9510361fa840c88230fd420842f385ba0bca207c3f5081d1fb617387ec902739043ffc45b1df11f662378ee48f8b1f643e247cf90961ffa3ddc84b0f751cce3e787328f3f1f3c3cf478d8f9e1e323b9c7cf0ee51d9e3e787668eb71f3c3ad47e390a21f8a394c8510e511e1642887848fcf204c3f3481f90ae207a40ac85710a9204642b881489e3217427847a190ba1e823e6c8110f991ff641587fc8e57210c39547fb90861fea3efc8430fbd1ef642787bc8e4f213c3934803909e20a2315c8410c55200641f862a8fff20ec31547e9907a18aa278c7ff09e11f9e40184f08fcb200427844398fce10e23f1c7e508711efe3f484388f7b1f8c21c43078f7e0c1a3ddc7bd060d1cb63dd830680271cb400947298e52004a399c73300251cbe39780128e571cac00947278e4e004a796c163012e10f40984e5b88c6396a441c4a911051b0e04386c29d1b19d47464133810e04ca097c087025d04d60438134826f021c09b40af810a02ba0ffc08503fd02de04280b686b30b9c1ac46dd8cea1b7236bc6750dad04c604381308137020c04d409d8106027204ac08301291b6e33a86da818b0bac06242ff85ca0bfa2cbc6770b2d079e17481e6816302140584e43810a390a04cc0830131025e04180969c7b19e471e44c58cf21312263c679098d132e33c84ca816711cc0594f2b88da) (ReplayFast.packedGroup 6 0xd2421c87bf1e1e1cc438c4fd780a23f5c79551fd88a219f2090c4eb028204828fdc155012147e6307847f1f86173a8fbc53f08f547d6226841f0801359e6b38584a3e7012420851f18d4617328f7c3c923a5427e0148157213d47b607784c6a3d7064472051e9889a107c20151e780f2105c76cc0e71db140c62889031101d479606184aca39f150408091cf0905478e0ab918aa1db43b412f51e1884212228efc45120d541960309064a107017c84151dd88aa100a8edc34b02154766021904a890314fc24051d7807a10228eac0470e6d474e2a181bc8feb1fd423d4ebd9d7a022a8e8c2f11271473e88d8070a39b01742388416a03711bc80d51cb86360c2c08851c98086117c7fdcffb00d5471e00a9090a38b0a740ff81810a8206da8e1c45d0c1211f28e0c0291d8146fe2298408a37b06040ff51bb88b646e62a0847aa36f008c10451b5830a3e1421a81209da7118c76951b388be11ea7ddcfbb0e9146c60ad8090a35f114c20051ad8a3e198435f51ab87761b6a8d4c45702ea02728d0c2e705ca46821abc6b906ad069e07181a6a34f03940708024a34b117c05351a38086012458851a182e60f7c35d8390a2c7010c0278c0494c719a41544a618d0a458c3598975902a217a18cc3990562083c18c496f92de29844b884d312e9298626b84d514cd25be530896f09be298a054c45f0151467e22f847ca19f193c867519d8cee19d42f94a75809e010c6294a73805a29c6021806c94df017c20c4977857e06e4770911289b70afc87e8e5a89b325dc26c84db09aa134453944db94e2136c53a44d989ba136426b8a6ea3371e7403e519988d6186c247518d896e46328cbc45d0f794656307847ea32715b420351918fe2447a892d12508fd463e30185d0a31b05748c5ce611d06143a8c4c7f108f9461e0278410a30b0edc152518388a2025a8c0c53308f542e609d90b8a2ff04f40475171940e394c8b8808aa2fb114424940ed81da038c03c517b88da12428bcc17504ca026a779cef3012145de0b386c2843b00e4211821ca00f00e4803502989d640a28bac191016145ce75d847ea2e30004052516f82ba022a8b6c049081d3d5e07d813b017a03343ae8e531c9e3d5a18cc32d06311a562398f54879f0844119421f804a3bd410f8322863308d418c83ce8d271a4c34a844a8d970d1408843a5874a1b2a8b5c2a1032e3e4a8b4c4530895459e02e916588e23a3a8b1c6850d9545861ce83cca2bf113476a515d8c1e20fa8adc45f08fa449c05351598d221b628abc469084a10042018599002a10628aac0310119445e88b883ea0f3098c04e504f8a72181423c4c198f7a306233ec03b0cf9359e0ef821504b51e4e3c987b498bb41e40984c518c32413a5d6c16717592a960b384f70a5112e67088d6722aa12e462e466b80b225fa25ccc5108b615048ab8c030972317c25b815301fa1504628847b1dbe1fc43f987671f222f543fd9159036e06f428a84e301aa0e6c32983310dee19ac74f83ca89730fd422d854122ae300c07e847b0fe21fbc3fc875f1cfe1f8c3ed8f9122b22a9425c5159807a000c0198c450af6098c1228409012a0814257813905da033a552c0091fe604e40b581b7184e046e08d825e89730fd420784c3098212e47f94aa181721b0a25cc75f01fa2a94550813902d606dc0de8c27030e02f42778729019a032c0f081df09720c9c085515788f641c683887f0a2ab359c70691451c21454e22d914f8a8200ac8a751518a82453e7fd8fe8a29b3c2476f514b805245260ab808aa28f21e40915145805644ce22d91038a82048c7fdd11b08f5359e70891032266359c62e8c3507ea235462f8ff30a6612dc09c8163184e13ac7fd513d868e42ae27b81349acf44cc708913d1b3a23540158e0b1fe614cc25b813902c603fc8558d66a27b44cc70891032279450e351852ca15713ac05e90aaa27b01243a7913ca28321e415c513f80920ae289ecda108f614cc46a8e12a04b409439c513b8ce616ea899d13318c140fe0ed903ea27300bc0a180bd01161d143a487db1f4a44de20784cd09aa0332899ce0d1c22440c8995135807e15ec20451339c223334898c02b22613c4e78980d0a2630234895ca0722561fc423d512f8976192a895c0490e8a1d243ed887922551d3e015874ea25b03fc066512b80d61354207512987ce0b62893c75b0ff144963de87eea24702f42758ffea04302f48105121830a029288fc53b08f51e363c68826a23b1fbc23c511b8e861fe2825c029209544660ed81f4a22f1f7c3f94fc79f8e145288ac5cf1f8620fa889c7f708f94446014910f8b9e4436725808ca21700a4884c83f220f3aec046510589d61f8a881c45b1c1941be015906ea2033db43f850ff8a0611e287ece530f49157e2b1855f004a220c20d50fb8672043287cce5321c543de2318f52a1eb100c20b90f38976131a878c4211e69399673281f4a1df15b44be50ed873e1e8a875c22705a543a623087e2a1cf001c034484d8f822132872c563043e079a871c04f08c60292870cf27076e3d5286fc01d026943762378f96a1b70a1c054425984f6096286cc27b04b541de09a90770261087623880570439431601a90c4a1af003412d4e7d88ca39f286ac4572189434e353853d0a29434672990cca19f0cac33550cd851a396a865c31f0549)) (q (ReplayFast.packedGroup 6 0x1b94944455f8c72157a81fc031207d40862319020a04705048114f6782823d9a7b0c45f1ec1422e146908aa3f7116c88f50f7809e43da827c45d209d3cfe3018f3e9cd310c47344b4780ae2d1a12cc02d04b1068e19581a28ee300443b851dd805247ea7abc02b1ead455e2269156a3af113495b5187873a4a2a8bcc463230d45ae22b91788137114404d4b2188e645aa531c45724d124ce01e91dc926311548eb44c98672298a073c0e7099115de2e28576910719e44414125824a2c82486c931121a1bdc49952e588d2109c24952e389ee059c29652e187920afa96fc7f125bb15048d95221849601fa80bc181026d220644085f2979b11a42138256824b049457982df05c24b72399c7330ff12ede7d2877a97431b1c0094b898ece1fe2092c12512f5025601e8094957703ec065412585c60b7c17082dd024a2e845db8abb008648845798263171200b412f87990f0e1cac0fb83f50ada405c5e6522185be0b84014808d24421d325dbc12517420b7c1708bb715e64b7612f873125b71d347b5515f88463b52776c42d22bd2fa616f82e104bd2ede16f82e105ba098c5c4825f06e21e643c38b6b806607da1b8c56d08aa39c212cc2e105ba3bb2092c2590e621d341b88001024a02345794125824a0dc40218abb008209ec12c87310eb2396c5e687f7168e2fa4307847c968f00d4234842708a2106424985a300f504961b880431576000412c879b1e1e1cc43a68f5904f60abc04f82a7086a117c0468be915e604948ef437184b21cc43ac879905c60b84421837108661caa1b8c2590e621d64421843508be2fa41b88af3006212245c4437184b21e6c7ac8f0f04f60abc04f82a7024a477c0158aba824b0b8c16f82dd0272049446e8b4706fe058c5db8b6b07820dc212cc2df05c2096296cc45b23e54b5e27b816d0a5d08ee0b2834f032604ba082c23b00f2041403d423b80aa014c728823b00fd4b563af80cca5a716b424952d1889e39da795cf2b230a48a232cc6830c6219642cb85bca59f10c4128807f0c4a00e4226915f2596122c94792b70cca01544cd92cd868a1a0a75dd2571d7649b2965c039085e39a2964c7f1258f117c8c052c58a824922961c469082d479e01a805708d2109c8f3485d8fde394c3f88e7f10b94b068cb911ca57f04c422080b0a1431e1c3cc43b387664282863c8530d653ea62358fa88e873b7c3a18767218d41fe09d907ea57b09ac4bd52bb805a4ae6116922ea56f11a420f8492a56b01a400481f49f2f115473b45178976145c7cb52b388ba180423e448988561222898c45b226143ae13a90ea891315ec24452b1882a29bc819461f8c3e395a957c56d08014ab621084b8a55703ec0898888a55345043a447f59d021fd2953ce11229b14cc730815d096e4532952c0390846100a951c22d008600b4836806ca54339fc12d529f88be447a836c73b1cfe41b294ec549092d4a6e0219259a4b239f294cc4a10989070e22680511e5600e4216917b038601e2947c61f085a113472b45fb8e9a17d6765878b0e62173c0ed91190566096a221c5fb088617d20d1d28f0346433a7f0c0611fc14a5e0ae815b18bd4a562f585f108954a4e34486b290fb021c041887ca52308542ec8584a4ff0e8493f528f8c9e0bca676cd03069233b2815c1db2056173a946c3b90db54a2e37386cd8d0a1b328d6c3f32359448e0199122a5131a141ce87af1d561b32943ce8504b94a163598815108d422e232908b1fc948de23292369c8b39140fb528388fe1fc43f78a071ca63d82940c6bb0a5949fe34686cc809b012c02687ba86770eb41f642fd8676197417e505f88c6417a93ec27505ad3a763348e9ca4f73f0c2e852799d561e3a93bc87900d149d61d88e96a4e718242414f2d8322058c7968097003a10ec05840ed80f603b45d8527186860c8a937c38507dd49b60ab808ea4d70af419682bea4d305d4843526782d60272932c53308fd498e0ed8e6e8d7b1af43255261845a0b0292fc12f1f260d3c15251d5808a475292ec04500d1496e02e8024a1fb3fc414390fca4b345043aa4841828a06141e080fb1081494642190fda1fa0af2843c03b24a1210642081b5210e3e1292bc53b08fd49561de838ea4a700ec1338098a4a3099c04e524f82262552917c049245e20fa926c33905f5492e43c8fd0a49303f40db524783ce009291bd237014d491602b807a8f9302f43af876b0f92032c0d5c11f03560dc2921c0f303794876275921ca4830a748b3523fa0e2120a91ec7fb0fe50626025818901494096812806a9eef01047bb523b8086179a0ddc181077a06ea91cc6f3149548de3ac882d0bc120be3cf882ea46b11a42138057083148ce7f28e5d1cc148c617888f6a45f446c036522d907e41be83787f2a4570e643d1522980a2390a913c0351c91489639c8e531eed488e1438e879d0e023a3b8c437001e48741a4877124431cc412f521f82de099404a521d86920534092521b88ae43120c7c0c1031e04c290cc33705f5485e0b78094a42b017477c5213a2e63982773c47d1dce120a908c039080d483e3588ef2a41b0ce4087520b842248262ad8586a40f0e1c3174f1588e60a7478a520588ba180423f52038a8204048e44489889a1222900c45d08f947fe43086cca0bf013c72987db20be029a17cc207040a079417c864a8873) (ReplayFast.packedGroup 6 0x476e17881db00661d943ae878b0e621c9c0fb81f1203a097c05f80bb0ade15c4114822f0516476aa09c15f28231ac428a540f8cc60c0a0e1c1c31fad50363c685cea0932894824825e9713150407e847917122892a05cedb140e1fc48dd540980723bd2a03c031012150162a88912a80711e43f88e7f203950063fb8f46a7cb4f940464fd7807210b47eb53ff8c0211740189106944b00cc0a893fe937f28044df81ef14494ffe17880caa7fb01449654fef87ce188c7f753fb85e207da9f2ca0727c941c683891b89c8b056c1788e45012123467e19392823f234408f53dd806e4f729fcc0d50f131b1c3c453f788ba339a9fad24d00fd4fce0a18d68a78706449e141d787ce152c0eb53f1826e04c40b28f9c9cbb397480e53818d764e0235ec6b70d794fbe0b69318a51314ec94453ed8a7a38b29f5c36b13393d0e8b9808c84830cfc0864237848208dc1914121830a3d0c09053e989d6144a961c057084e4b0a033c1f1000e019c06542ad861a0c2c15646378c6e04c2895c45b22554f9e22e8d488cb3125c9ef844f0a8e39dc32c899aa70f117c8d9938701494f963f891b8a7c73eb404553e188c63832875d19f0bfa43aa9c3c531270d43ae53890eb1ee94e7e1a2810ca6934e7c7e18480853715fc9a44297852e0a6a96fca0725bd4f7e33b86730b814f7617282e904054eee1ee93baa48b109c922429b85360c8a9edc059075a4f529ecce5b0bb245e2169c24f05a54f5689d93d49cdb39b4341865b0a5d4f5e4bf82d6a7ab4dac10440db81b601aa9e9c531092d4dae172936aa7a321e483a505584c205b482a86c2a79f076c12f53cd931a022a112c05b04494f2e1a493c984be003408f4fa3a0e24aca79dc60b1e7524863648fa30dda1bcc49053c787ce188c7f3539da73a3f9a9e2c191026d4f0e0b281cca783172422553bf89fa112a9dec4e5026d4eee122862305b10e3e351838ea73f1aa49cf42f584c20bd29dcc7f725650b3e1ed82ce8be7163c80d8a6f0be6220426386410db14ede353939ea76b015c20d53b38c821afa9d8c5ff0b994ebe2a4844f0a594eb60ad8e10a04b010c81253ab8cea110a9d4c14319ed3c4678c8a071e214e9e2ff93a0a74b182c9cb53a38fb613329d0c6a91dfd4e7e2ff85d0a73b0b4c1ed82709417282c7db539b8fe23adc9ca538d87b64e329ccc6730cea1c8a9cbc45f220d4e2e313938ea713188c237858f271629bc9c4824ea72b18042e853938c02173a9c8c28d10ad4e2e311938aa71f153424b485790ae02329c6c26105b1483e0b0920ea71711bc2c78ef90b8229bc030868106464e2614d86d308854e1e0c081d082930d240a492870edd3c46021873b0ea63c447ba822724f94666227854723314e1602e84169d231a9c74853838c420922336c66d0cde176a9c0c4f702da14b27cdc44f0a8e3e6a794c60b1e514dfe300867e9f7708b47dd9154a6fb482c8c385dc9e2700340ec8f12a6f704f40db537980a239629bbc349250d091e028824720c51fb61d4837b0fd94bbe0b384f725dd4dd60ae93738d4e3bca9b8c1431d9d4dbe27b8136a6db11742ef534b817e02f49a5536b866a0c8a466c26d1199396601b8e58a42f00ec90b52bf80ba11c420c8223a2ce088c8c24f2da57e3cb29b4c0ff028e033299cc3e50ba94afe00a80170322058c95f511d8a664ce4300845d2239485e1339216a6cf09f40ed8ff497632ec4728807ea6cb1ac40a68510a6c706448bb53618d761c929afc8830839091e01b8107048d4d767e185d4887313ac21c535b87560a9246cc13f01f60bc446c5359878636ca9abc6b1100d4d560a880cc8d1f1a3c9a5535388c21ef29a8c3c1262703f4989534f875e1b6a9a6c6011c093b8e22b816b09ee3b8c297534b8fce20029a4c27508854d1e225869f06b138261e08e08a68b089c1045343827e06f28dec04123794d062998482a67f163c20e533d903e205c414533b8712082299cc4eb232d4b0629984eb2581432e18d90caa66f3a1412d533586d6068a589cb13023d4cce0608024a6630f240d1532f85ca0ba4104532d8a763802995c00302414ca60ba826aa5c30bc44ff46118c224b82993c31f061a0432992c27520394bc6275814d087129962a88a649fc706047f1527988e24bc21e7d279079d4c6e275931aa6471e342e94807837a201c28a532184fa178260cc60318314ad643c92b4a63f076c3de878303ed4c7600680d2a6370504287531981c60304361526788ae499a98bc4eb24ae465c3f7531582d613dc297531382a206f2112c59104494c4698882c09def1ac477b53119d6e1e9a987c13f08714c361e08349057e4a1c3d2530b82d64c2627b8132a30b39048c29166a60f09f42ef5305875a0fa2981c3c905814c060428051006e3bd297fc2991f260eb416a5055802e415297ec2e505d2082a97dc15502c236b297cd01d1bb94bde0ff92f5803a04da515c05b14554bce02e8e41032a28aa978c6770cf2017420e52ef832204ca302c15d02b6367a240c45d0c0a1202976c299032e02ba883d10708f936a622e845b1b514bae29c8dbca5d311848b642f584820bd2973c4eb1af14a2e17582e702694a262a28e38a4d3059c0c886c3003a02c2123c24700ed414627d9050a06b45cc045467f811a117433f42f585ea081276bced7206944ee33b913a8dcb)))) (q (q (q (ReplayFast.packedGroup 6 0xc5ca048087033a096c05088628eaf021ca04412182422bbc0418757116a21aca1b8083006a402c5e4845f1ca602940c0803517e214ec1fa929f10da1fc45ea8eb708aa4c7a9fdc26327b94c7e04c826516661ac454885d325f312bc962c56d12614a7e17382eb1f0b04dc27287bc90d71d5c5f88aef0eae3fcc45a808308be190c31a830905d20c5c1758f8502d20424362886b00824c7a435ce5305ce0bac0528181026e139455b8bb30d6203ec43587bc9f0b0484549804320de4a7a45ac7570e721fbc45a929f24762ac245ac75715de10bc31a8649243922c60ed887d80664fea436d29f168105ee132817a8eaf2bbc09092931685048622f875710da2bac09087ef253d21b61898317022a06744364871806a402a436c13b030a045444e8a2902f521a622f91048eaf0c4c18b8115033a21a48b58457010606141738757006a22d433e900b06922dd45d481db006640823abc18508be21b41a48aa31f0a1d5c7a8886f82764b12436c185287121a61898317022a06740c282e710d22b6c1a488b490d304ec4348313062e04540ce8185113921a61898317022a06740c2830910d222c497c8a8a90d30c2418b82e510da1504438887d10de04340648868916322c41308acd03b600cc8108adf00ae5022458c185116150e617388b48243394c7278120a86f0104a04543586260c5c17382eb034a04baa19d2df1db543e687c8744a86300a4901542f89aa11eaa16c2f101fe2582a08c083007a3bd418a83170ada25f4217842100c548c6358923093630ba417289b0a1d700a422f87450e92281c72988790fe243aa9eec24327b943fe87f8b66a70b04e40ae814316c2465c59451c58842473287fcb9b270a43fc02e84770fb214bc5fa50ffa82243fc56f8edb029e03ec825874b00823d44a1691c5179d50b623b852ea1ff5044577845b21fd50469fe8a8b28162a9a9c2cb9b270a3e9c00a829d22ce4ff4321863506120c5c084856708aa25ec132941121aa2adc5d98bf10d8a03ec358889aa8230b9c172941101f6223c448942b05e20d24595542b88ee12e2a08c2e705ca2a4c54b8aa327370bc41a488eca70b021423b82e905d62fd40098bc900ba4c7e01e8024a5f3042497ac0fb110d3af60178ebca0170ba4175900aa52705ac8cb528b88b60124837911ea49b00ac901524780a25022916c16d232d487625f8932a3e3194c949519789ee4a2a86bce4f243941ee02e8471010a4e1420c88830b26491a7f1d1551f47392c9c94e838016465a6a8c81d100a173c287856d095e101a548c159282114be009852f15223e8c66a4d4d8842259a297c52f15224ff47d18c0a92e325c44b986230aad14be54880fb00ba11c430093fd08424e1420c857f0a8248146a687f10fee04e475b882d26da09d47b880ef0226131c25384a10a5e15444b8452f88a614bc8f891ae9a9b180490287f70ff23e4441681b71fc64db2620d0d701992a46548924c974312fc7644a919522004c70e4b898aea15e48974a91884203ec9fe907a92cf15eca14478d83de4e4a3c1cecb0fee499217dce830a2906ae300911480271e0ca1581ab25ea4ff40098a291862180420585d7186a0bc49a48c410c460bea009c1ab0f0650ac97a897b1b1e4ff413280131fe604e46d081db005a0bc43c6856d126212bc6da86b1272a208c7408ee90a291e369c986c78f1a07da009cff304ca012430083f5027205ac08986c71a9a02f407f80128d8f00b4024860107ea102c2eb82f10a0203fc9a486c71aa125963f892b28f074bd40d5942b0f0618043cd896512ce28a6132897a92cf4ff4300879b18c218043cd846112ce2abc5598b8892cf180429d86b1273611e24b2d3fd18951e6e024922c85f70bec47a4783a5ea3fcc97a81ab28561e0c300916b08ae118420593fd055e04e40b592b30fe21fdc75b875f105a19b462580330f3602f42e7856d126212e42578a288f3713fc6138a9117111e0e81581ab835636ba280c1db0f3506aea1592f527fa06ac7f9897b027209946368e1107ea377c17880fb00560124230840b0bae076c5d082e3285a03542578933126216ac2ce856d0226154417d896712ca4c7c0fb89630bb21e0c2808e8525f150b6024846107ea1d748ed87db0cde47ca0d5d42b25ea4ff48b58ff3285a06ac623542d82d638446ef80fb005601241fa81db174202f46bc542b8ace4bd697a8cdd25ea509c9265429807e114c20254278092509607f91c0a5eb508c97a94252057012481585e6a84b508c9fe941f17f9440e1a98136a1ff00a48814ef382ba00bc7308ef30e8a281c3de87f121fd508e017937ea77709849dd542180524dfa9b0c3dd26c147c62b691f0a09f413c7e193b6a83f0124a0ec2b92057446c95946c78c460bec4b34013805a076c815872900261cec363806f03de032a17dc3030cce0bf418182fb066e16ec318830d0b2d4bd69fe8c0a9713180423083f50a822e2423c87f11d6e43a49ca93930d0e1abc2b7934aa49b4ff46364f5983b6407412f8275068e4bd405b4f0fa25602323cdc0bd06921cac3cc93ce835704e48b5816b1c2230a417880bd06924f3c3cc879b1f4a3c3c7ac81ab14492e865d08a24918f231c926888aa837174c0fb8365279d50661a493cea0e700b483953b18d4e4ec2a0bc26502d2026aa0ac625092524d649a924d1329) (ReplayFast.packedGroup 6 0x174238841891cf001473748e38fee480246ed127219922e6020900e916b021417482eb24b520a60b391968f6b2ea45bb80c9166d1b968ea87d0871b0b9c1728265071918f647d88f306ca248a308c4550bdb058c83541b385ce0bac0d9441188b6442420885fd20b9179631a86490af6178e25f8930871b0f6c1c640678012019a0d9c165025d06c67a482bc81930b9c172939a815303fc7dd40a181522234308910101420324308860f0152470c241883f08fa3b9c0d88f4716a906c622c80850626192418b805d22ce390477a8275004e023477f874d1d963b842e7926b057e0af4328863d0bca10742f685e308962d9c0d08e3d036606c409688848bdb0b9c17288fd11ea24941ae82f310521ee43da45e585ce0b942f285ed11fa23d4496835d0dc918f601f8a3c819318f405480c901420abc46e9167061207a418a82550c22455450387f10c1e20fc45a826d1171237644680a88c7b18448aa874d0e624c92308c0a1055e184418a8313054a02a444680c90142183c0548ac91516459c3cd8ade8c230324050860f01522b24239861122ce3a3c56f80510f362a2a308c0c90142183c1578ac905ce0b9413a86110c7a2b34136901d1d0a20743d285d11e820afc351925515b518f606480a10152021418983090c7a0c5c175803f043e457402e8ade8c230ba417287f10fee3adc73f8ee10b9e407415e856d159a089c01f82088153032405080a90c2209ec56146118c222c0c46e87f1140e023c8bf8139286a2bf246ec0a10c22183c7a38b0291b720fc5884611814209ec05443878fe21fbc5038e531ec102a6050860f01920284157831506260a8c462826f11ca184477087f711c61b7c24188e706b6028415788c505ce237417288db061214ec05488df070e3ad447488eb23e206be4ba927e8153239c3d28e530f4e281c06481b1035e023c0548ac291c7184447387a7140e0284157831506260a8c18483f111be238c5a448e78f4a394c3d38a0701922b247b08b0291c7032405083c90362023c57d461181420abc064831506260a8c47288c504de0c5c15f82bd044e238c5a488e70c2214ec5838bf3245a0672473c0a1055e032418a83130546231413682e905ca2b245818b6f08be1c0c42b88e7004e16a41044b4981422d341e48b4916052d360508b271693117c42e847e91c711dc05082af01920c5418982a305ca236c462826f06b609b40f488e524d60afc30a86290dbe068c473870d0e121c5447488eb11c6194c372c6e505e523be13e88ee960f0afc0d788b280eb09f45fa407380ea01cc0124a95886a495a481c4b10f9d23be13d8b22911b0214923488986d2272a219c45f10ba45720d6c60f0f35032622a80c924a6028415780c902420c541898317035a01441518889033a10cc5a68b07165609ec0c288b2886706b40198432911305a4a1a4433814204840288863008210cc588845f04f6210c438ce4d203910ce05084551d4e116c30785f5222506b6064812110e210cc0d6888916c106b609080a1055e0324438843306120c5412a81ad156222260ba8ff2835b028418b8309021206b2438c317061204240508b4d152e03ec307887100ba1e6c5bb4871855e0c541898b07054609ec446443386120c5405082af04aa04841898433152a08b4016860f245e2d5402e82a310e22c0a219c4331fe521b6307922e88670c5c184810901420c54157825501920484020813902d206b454981db09d602f4019860f086610847688aa70fe20fd422d87e28867183c29d803d12fa35442b68727086647e20d6c22d02022222064c121014211dc43680c90c1e06b4431805103722c3c42e92dc835b0284064860f024201040d68ba900ba2c3c13d915a835b0284157897b04d60324551860f10da00f417482e5222a45742b687f3041221e4113807102022a8a064c0a110da0abc189830907d2190c31a831705ca0f040d68ff311de24143628525120604240648892965309ec46f41ad814221b41e082af06260c241f486430c6a06b4362890585ce0b9447cc8ef11f20d9448541ad8242014405083c106260c2418b82e705ca4a4c0ce810d1fe623bc47c88b711260d940d6890b0a46241251ecabd045a2e2a45acaa7045a2dda438c27b117521b65a880a1055e0c4c18483e9024201044368b4d10e22d5402e8b0308be2c0c157831506260b941518f5304f6237c1ae88da90e3183c01e82e905ce0b9488a915d0ada1fc43fb897d04123adc77082270b6e1744160836b06c228f2436c1210142183c45a80a116a2183c43885d110421e1c7f9813905e221b40068b6a90e31ac44388b60916b5044028805d152a4aec5aa4871a5262ca4050860f02423fcc09c8033017a21b4a08805100ba2a5495c8b5490db0bc4019803d08aa173c4108fa50f0e034c80684af045a24cc2178a9490d741a412f46c78d8e174a050cb9b21fe2d9c0508b1a90c7020c4384121810600f477a40a188be04840508185027a4b743f891710fdd028609080a107ea013c431943110d62a4a431c12125be218a435c45f05ce0baca1a8139011e1d1472980a503023e12050c0a1024250c455b40a1824202843a2886390c650d409c808e90c7455459593dd04c23c94599475785ce0bac9b740a19ca6117c05080a717921d5c1468feb16911d5e02b8756814301040048e850626)) (q (ReplayFast.packedGroup 6 0x31842a0810100e221e43f98b4894173fcc09c80a31c22318446a87431c2521b6116886c9103116c7fd4743805614cc07f874290cb3ff473146279d723d2a30fc4311ced0f5e44082a28147028c70b8177889a10ac73b40a381460f5c666844d0856187c4118e8102ee3864310849282ef0f5c6668933095e05dc709844d0d4e12447f9853102721452051c3d7199a028c236846b08d234bc70b8e0d1e961d4c75b861f814610ac86143d7814605dc70983d718c200a430f846d08d634bc70b8ff10ea6281c8b7461f87ae3184051861f09123ee46e7854d1f7604046d0461f885638640bb8e130c5e1a9c48d45fb879238621ebc44d014610b476a856d0912373c8aa80310bf5028e6f880a30912373a051c865199a00c40bb8e13014636840ab80910e8a1f6c72983d70c4e11348eb8e0d0856124c30f846d1c2e34bc9ec891690cb10ac1eb862723ae383422884930c3e11b470b90bb1a5d0f5e0bb8e131c321a9c0518da10a7a18bc0f4886508a20f5c0a98515101a3b2c9db8e170856187a432c27111ad0f5e0bb84b71c25028e0bb8e1307ae33348fe8dcf141634bc7f9813902c635ac2758b071c3218bc3538f0b09d6203440287311c9e407481480a310ca1ef2583c42b2715282e1eb8ccd23fa373c0ed8f2d1ad602f49fe8c6108da00cc0bb8e13096e4da43b2875d0e62393c12d8f3d20510f5e1eb863188da18942268126884f191431884be87af00bc0bb8e1302ba34bc25b83d71c1a109c63080ff14163982213c1771c26109c9c58e190d4e14d417d809087af05dc7098d2f076631841eb844d085a50521ebcd2f02ee384c5da84691c1a0ecc630842d27164b3a1d9c04f07ad05de1d98d6b02ee36845838c6108ce33340a18549089e10b476a84970ada17f47674f5388563ea27a0c469083e095a583cb071a5e05dc6d08549076635ac7928e170856122446a84971b9e33342fe8625028637c411692229e4b11ac7bd4b0782ee36843bbc549089e10ac8bd456588ca436a2b0c3c90202474a0bbc3b31ad605dc697818501fa04ec2b281b70a6202f4227856108b211ac2348e171c1a294c02787530eaa281c75b875f0fbe13347ab80cd1db631840198ccd085a3b546e7856d23fa398c6f84565830a04ec05e81a90ef21ddc503876b1ca646d48718c611c1a3b6c8f38ccc8ac30ecc6b581771a5e113c7b290b918c105de0bb8ccd08da113c7f9842b09221266290893282ef0ecc6b581a9011205dc09d81a901fa3f5c84043b3885615946d083b320fa31821d9c08709ee12648b483b3089e2ed45d981c3007210b490d8d2f080633349f084bd097600bc7ca93911c2d1266215846b1c2e15946d084991dda15b490d8ccd029e3b3c2fe85ff1c32151c24b4499a10a36821d9c3b3083e113c04384f708d2112c2b08417002a47a429084988ac3158400a805f21e647a22b0c883089e021c27b846908960ecc0b5841f199a04e42b081370d3e2c1c263831b1f392c1e2508b0723ea151c2b68e191df23b3c2ff8e168ac315946d083b302d633345d98bb5083e158463080fd0272060407784c7160e14c40db909d0ef12c1e2508469089e455c2474561889e021c27b8469089600e402b856121ea105c34f80c101de04da1d9cbb51766113c04384f708d2112c20f8b070d3e158400b83b30d85158620f844f080a47a43328561225d2c1e27b8133026a005c00e80e921e9159627b8087089e2ed45d9854902ce14a40c784bb098e2c1c234841f22d210542b290c8960f3c7469793e102ce13dc22785490a5a1a8c0c78ff3199a00bc5838c611dda10b42b684970bfa44342e64b07805e019407f90250302073c58381d29e3b11b49344ef388623b46310938e950f4cec1034a83802e007403d41a7876e069a00cc01f003201ea52dd04522a9295e46182a48de30eac1db81d48dd31b8c5418a8714ad1b8e37486f10dc6296a543c7010dda2a1a52bc6e90dc2295a543c6f7150d3af637086eb14a13ad618b8649098d3a6e0a18ebc9c7b053c74d8eda9927435c4024bf584f6215a3a1c4b70e852fce02b84190b3e01ea5b7c6030f292dae089888696c3217423e4b558c1e495c5a8c7f1169b3adc3ca4b498c1e120a583c33f021d2c0e7a881ec959311748c04a8186b21a849a34a5d82d2421a529c18521c51e4e047874d1d96174a382c6f7266908ce179879304651bfe337855b26791bbe37f86ef149e1bc454046ef8dde1c1452e46ff8e021bfc3748a529527038c07280b092eb332c0a38c92924b1b84485412981d204a481748c39d1e0edc05848bf806e424403e44a988e24bca075c4a901d6031245dc03b20f11e7e32d86828ee7230c45f82b511751c663b9879f0e31248e018939691f7445c96c48f391e62e1447ac03f048a26c2479c8f30bfa182c58d8031011a281c3f891b30e9a1cc40f480890142407413a88f511f6248c1ed827121d5248e018808d0e9a1cc450387f123661d14729901d04ea028404481e911ea23ec76180430e9221e4538822701e64e1c168827102e646cc2998bf091f702840ed825f157e14cc558882923422a4c1a48aa291eb09449ce48f380624e5c4798a8f284245548848b230e9a281c5888ecb0fe210843ec85cf1dce005480948f380624e5c050803904a23c7458883f508b63bcc58b845310523a9c9b88afc91d7) (ReplayFast.packedGroup 6 0x443276ac45f1da9444e1d5821e94c31b845304a2b864228aa833c15d1cc2419c06a510d80a202ba293c4f70a4d216e42d927ea1ff057c70850f5875a06824bac4570cf9078e0f182068a5714ac4ba815d27e525d62958974a1d7004c61b50db88ca4e4286bc43b083108f6234823c8d1b1ac43c9421b80b60a5405742178436085a1d2c68d1d5609f41d250c9805612dc9b450c3883e47a429084909c2f00a470b509d80921d3a74dd1391d353ed68a581571f693f1e22f885d232921a622f81852046029400788690ea53e2e73f87e304fa3e2a549c47300a202cc03c807b11862a4c9384217842e00922b1c56300491ba6374897c8feb14cc3fa85149f4714ec7e3911e9cdb3e8c0474341868239b20fcc02d00d107ce0fc800503e518fe3b58e7f279516e62b181e68ad33adc2e9448583ce191431f8569277d104e236844a847b11ac24285c30b7208f42cb40f19106009420980f10995424603281108e331c644135075a81a4462407c719101d1df60a08f67030a000c0db877d20e9421e3fb9180a10b06447994e13817a13ac0158e12a0fb435c3ae50798bfa417a831c5cf103a3a147f2505d91a24812822c1530e8522060248880a07b00ac9e88808a07303f483f502f809e448a810c3f903ba1c9a150c2a103fd280e27d84f9134d27f625284a302690da61b48a0f06de27f21b4c36d06d2280a419c819106540561dc9038a02703ec9aa4e9f9d3e433a4e2c399072e2712807c057084600e4816807b1d32167c9da500787ea012480a5005845a29c27abc45520d539ce0168e728dd311447ab46c98d921ba275ec6ed1d793ff61b291f0847306a40094225847208927fdc1a91dd13f6629d92ea895349e42544fd787ea43a279fc4651e7d0e360b7838c936300fc4d84fbb82aa4e1210ec88d04392d6600a90d492ef02845ac476988c61da228ec47712ed145e28e85168f9305443e442f9a65e0be27d6c69908953e160b191829eaf11a4475859909253bc6116802922aa391c3a4800924ed3b5e226861e9cef14dc8c54e179f5a452a709c4b71c1a42a49b44e0d8a663f626f8d0b704d5373e01c857b0496101c102887f1e0d36860b18ff29ab73fcc697c1390e853336015853301fe47225dac73905712ece021828d23492c8623980b316423b5a43bc60126d919fe1fa93528823281c3f89340870f356c9fe8cf286e3281c96440a3870e384c1b88ccd01464a9a1c3c0a31c2219fc697845f06e2333420883871c1a10bc4b38dcf005e455483891090e8a3684307860b1ca637c470c8e5b04ea4f1a1c3c411070e3fac70b47eb80a23bc4831467f88224ff46f88e77014638443f58e1310ee281c3f88ee70cfd21de20883871c2e0dc46668bb5176645546e7824724da36823f5c41127fa37c473b83871c2e0dc46668bb517661fac3f88a0722aa373c1238f568fd7104422980a31c2219fe41f90071c190e1e0518e1106e23334208867f1be24ff4697845d070e028c3008e10870f11f414683868cff028c708845d06e2333420886090fd60fd4217867f0062373c4b38e1308fa1fc45038eb721d2023c284918e8cff028c70883710cfe33323f5c4111c1a35ac1b88ccd0822383421180570146384430482af08ba373c139915500621d345038f091dfe3b2c3f89393240a15b48af92110876114c20c84171c263a642818f070fd6168c43b4d6b8846015c125857b1e0e457c908843b200919fe304867e86e310441b88d2f014611547088d6b27fa37c43048f7b885e39c47b2cf8d0b5a245a1b8c0a31c2235ac22e83711be22174959437192f635ac20880a31c22098c6e78fe51d0a20741b893929ad735ac85b84109ad7373c2088f651ad634ba7b2d3fd257935ae0518e111c2e10447f58e0d08b60fd40278f651b4218442338d6b2246384a7b2ce17035210447f58e0d085e028c7088ff303b600cc8108d6b02d6384c29d94049ec300b481e4f579db63682539c22d14e53c5e143915a9dab11f488d8fb6941710849c4441198c2028c7088a0b1daa34bc22a8ccd00523d5c22a8ccd0052104470b80a326fe3842208c455199a00a476a8d2f0086028c708845f087e10ec04687451ca6029c13a84111e2e3832208c029082202327abcdf11e7b183c9cb4ed59daa385c21f843b0146384422a8ccd00523cf46f88fa7053a010402e808d1c1a10463a287db08213cf60518e11005202343078a070fe23b9a169cfa700b20a7430c92ff05a53b5676a84551999399601491069417282c6f88c610146384479e860b0c02386470b8f571a5e39941f38da12862333433e8dcf1e2300b49014e6598c2282c6f880a31c223cf43008e170bfa3d5c697845f1cca3c446664e6598c2028c5058df11e7a17f470886011c2e3d5c697804308be19f46e792ad03b625f42b68e65044e0b5c13a8871014d39960168e6514e13d5e14e9167097119ae7d380b30cd53cf60518e11141637c46308f3d1c2e4acc3f88a071d6e3d5c6e7867d1e3233327abca0b014645542e78ccd0ada4ab44be4f3d941637c40518619255a245a505cc611416333473b80a31c2200a40468745140e394c3f8883f1c1a108476a8e170fb248540208d2f1e17117c4214ed5814650847084e778146183c7084a0b814638446308a0b1b4239dc1168dcf1e6a10840d68e0c9cef282c6d080a31c22))) (q (q (ReplayFast.packedGroup 6 0x19b472982871e7e39f415f926b0d0a0e7402691fe86cf00dc99743638ab6205c199c8110ae506be1f882c1173606bc4d88a3d06660d8c015822d26fe2b321b1ca9727fe2a2a199c5e501410b065cd81af05822aac116833285833ca41f88b9b17d60c54189809f05560d8c5ed82c1066726c45bd42c188ca0a1c04f831306120c5c0f480330582119c9498977021a2cf40ce80fd030a2512160c09f05820cca1b1c3f117d62e6c27f8465050e027c4d88b7b00660b045de83331e96178c3a9856d21790cc679e89328583218c42b8ae485773b2c47141af973644541f885fd0c8618d41728be3014206bc198835b057607a4160827302e21b147ae836323a61c5c38d81c505e227444e784df12950d8e7ae91f113a62792160c2e705ca26e44db835d06ca26ec8f889d285770d9c09c80a1058209f415d89b115990aee1ad86430c6a05c43628f5d05761e9c75b87950b9e2e042b6840e8583023c3a68ecb1dc217448a082c086630cc41b1827d06cf26c45c5436381420cc41b183df02de0b9c17281e904fa2bd4136802f071e3bfa1b1c27d17710cc6198836313622dd21b1c331014206a436f831506260f7c15282e705ca271c4da89c513860c9c1c583cd13921f5432987b305e50cc60508315062607a4198816f054a09b44da43319d162ee456d845d006600f4090804124a22c3c44688b5154648bc5d441af835e0b9c172888906c61c5c4e9833106ca0d9c4c4433185ce0b944e5836f131506be36f82e705ca0cc40d789d71396262c38587170e261c6c4ef89db13ba2764342864f219e142c94241af8662028436f83f10bfa0e5c28281af074a0e7c1d082bb0f4e39fc36e89e30e1627da36ed01d0345141636f87130e0e1c344f3885b13c50e9619883f101420e5c36f82e705ca06bc282832b219e068c42288470f220e944dd89e5072221ca1d2c6df07e217f41ef870b17720e944fc887313810e961d292631e920aea282c6df13c614144fa870b10a627dc75586cc835f1b7c38b870913ce06bc36e450593c61c4c28246dd8dbe1c5c38a91f113c214cc7fe45058dbe278c4c889f50e363ff428589f0872f0b944e683df072d0cc605081a907e20b9c17283bd0a0a272c1988391072f2ee418a831305ca09f415289c286630e5c36f87070e1a27544e8833124020f32282c3bd014206a436f83270dba0e5c1e687d50fa21f4c3d988490f863aac40a90cf0a0a1c1c38692228a0b1b7c1f8831506260c2418b82e705ca0e445dc845d0a0a26947fe919710ea264c599811718311416282868910e60d340a389868a0b21d44c989f518321c5428289f290e7194c17981e904d51b761de80a103520fc418a831306120c5c17382e513163a7c4ee83910dba2ee44d2845d10e51b761de82e7014206a474f89dd064e1b7c36e870913be461c75691608dbb152c32183130db921ce17388730bfa142c28491249d3f0c9c36f87070e1a277c4ed8e9f22c1488e93f89f6a4033ab493f488985ce0b94900835f1111480617382e513120d744c546dd8dba1c7a8f8c7170e1a27924e9c6df05ce0b94385871313f227744e989f510b7216c86751d385ce0b944e6836513ad3d7617382e51eba450617382e506c20dac4e5511587e218a275cc5cf1d72210a885c41f12f940be23385e29e7b18d43248467097d3ca64468b149e1739348d24e658ada3bb25c9c03f265d2e3e4138f091ed512668ef8519085a12622f1c6350c92178a5b0c3f508c640ba474c7710871236e0b78ff2881f00ec99743f18bfa186430b88db0c2a103c47483f0964f117c5b048e9814218642f2c8d51fe625ec0b785e504d50fc62fe86190c2e185446d840f17262fbc555812100820fc45ed9009228220821f8caab17de2e4c1898309062e235408883f112ee0f2449d440f881e2f8c4748afb15aa2b0c54580431e16394c3f78f2891d323a45858a9d151f117c73248e9964e23a40148f19140e1fc48ae8f3d162123a65478aa7009e23a2593c7d9008223a478c8a070fe2399422f8f29164d23a6547845f04f6210c5fa8753000a4a82207c5d71dca103c5728bbd284e2aaa207c2db11d22b7c5448a8b07ea116c02488fb107e1fc43f791151d6e39fc3f187db1ace156c2e88687081e205c328849d103d23a64748b8f154e2f4e0179108971f3c6450387f122ba3ca45e948e9971e442c54e48db91b6092c4d848db8c2a185c30c85fd11b622344744b1782de09aa474c8e91c0e2c2c5c9845f0142119c5ca86a70a7249ec23f48e99fd623a252dc8f706ba23fa474c31506260a8c52d80a108ce23a45938b11162e116c8cfc53920123f0c8ca48e98c8618d405084670d7e467c5e9827b178a1a9c474519f90e23f1c5c685391701296e5de8a5b16f5236e7f586170c3217f401c88db17262ef45bd888d14b721c458a48db94b6236c04280511de9236e7b58a070fe2467c46d51c98a7e381a52dcad515be2b344468ac310e309ec438884e86672b945de8b7b14b62c52118c7d9002a108480d843f0b8e100c20284a1134d03668ad8ed5245e1fbc10783331ca608c4052878f0746036439b51b59cfe076c3f18729023a097a7dbc04308be1cec3ee87f11f6e50bc20751a18b5a16ac00c517f8286358a8b8c181221945be306860b1bf544e631d84bea237394c3ae5067805e419a88bc3ad0756) (ReplayFast.packedGroup 6 0x118c08481db04ea096c0558ff50f32060439581b302322cf2097d3fd035d042612880752739035e01c8075085a475c24580750c6a0c54184864904a2196425f4063956e04245cd842b01ae113403a86470c6a0c541848317025e4e2c24b91d709261a0c2a48063088a08f477a83ff17e212dc487412f82122e6c06b80c9062e0c4c0d28b67025e452c29b874b1d0212dc0ab82e705d6143c27284eb026e2d0a097c317062606945f88757168642e458d410b89d64632084cb9b11ea2e145cd80c903562f8c47a810b014204245a1808d0e9a1cc4416812f17920174238916708423e9c20c827507ca0aee2bf8876825f03243a687310e8a116c1fa81db04be1ef455b811d022e012481f410985ce0bac0848191088204bc7c9813904ea397404841af91e603220d5cb9b019223cc5f1419d817a4322090c2f1111d042e0148031152d042617382eb278903260858aef0c6a192401e8455024203240848097033a06ac29084be835701d418a8317092e1254216846d00c5067621584028213115401e86430c6a0b9c1728109071a23542b380971c222f6c3628b7b02c61ac41788b3d069228fa084c977033a4ff44bd8aab0ace09945bd8e1103b600b40848b3d0692097c3cc8fa511b104267088aab12ee190c31a8309062e0b949498bdb0d8a042435880fb05e225a20cec0c902420c5418b806327f62dec4bd81db04ca38440ce929317b6178c358803305e215b4363419d962a25dc189831705ce0b9459e819d030a0d2417889b2819301d40d5897b04c609948eb8bdb16f6384494980c9167906ae01e84550132098c132864309fe18d4362807505ca475c708923116f5042e31a86490142042c577803d08aa0e3446a80970272058c0d781ab16222f145d48b3708be23a20d7c0a1007a115404b81630ace0e3445a87b4824f1cec15c411b88b60fd4052c0bd03b63ffc8da872b0ea61e6408d80a48217042c01e8aee8217042c47a8aef010a3bd402080a108aa3c7c04b8bf1027202841c68f2d1686049c22d83f52245049e22d83f516ea10e4595410b8816028418a831715de0484031842f0661035e226846d024e01d603a80d70c4a0ba431181af05b62f8c9fe80a108ba0aec166810a85b701d406b83130c860fc431186d705ce0b94210916711d60b1416382c30b4216644de8a0513fe282450e8a1b142e07bc1ae86ed03450b3601e8121071a3cb446a88b500822ea459b8bc516ee1dc489142bb81424ff41fa82bb157e2e340249421005a2bec1c68f2d1c3214045a542bb87ea02849fe831506260c2418b904f05762e04558802d00925084575838d1e5a26942808b40857702849fe88d5156e508457741af91ea01d2085cadf28422a9a06bc0750c4a035c17480750c8618d417382e5162a042c57282bb05860b341328e11051a188c5f786c10d5206ba15dc0d7021625ec572410b81ae2c5408582e900ea17f414682bb16f63f94398874d22a90aee12193dd06ce09842b68e110b9e20744138e851e12096c12e80050692483c0488b3d17b620a47dd412d92f23c62085c2e901ae04b458a810b15ca3de455541af946e28cc1ae8a34821701d431280750ace035c5bd80d7162a0ba42328121008239ea06bc0d705d2028403a85fd11e6042c2b682bb2725042e0858acd007e2e4c16592fc821723542f140d780ea23cc0d782e90bfa035c08580a111aa18d432481ab88424872085c5fd05d201d4561862315f6416479740d7862a0b6c18b806302422a2c5618a8915be06ac01691a3107e23ec1fa922f0ae215bc3f88211045e07ac8ad8ed51d6e43a4394829101ae4e54343849f021506be03a81af11e601d479083f1062a191c2cb82e90c6a0c243118251085e1a0c57d85bf090215b446842e987e20e3c1748abc871f0fc40968beb00ea17f41c78af51e321d3450387310fe220fc5e788f307cb22d48b3803f04ea40745c5438f87e201d40968beb01420e345dc86430c6a0b9c172862317ee1b0435488d711ee23fc166835d12090ba61f8812d17d601d444688f315ea06be01a80a1205e11542d58f3d080504b6312807587e20e3c1f2812d035e0c4c18a82a52452390c00a85fd15de2adc18a8313054a3c643a68ecb1dc2173c2b6807505d20b9446282bd268a09b2096c1af071e11b404283f10c8e190c18a8313062e114415285c91c863e4c2098015230604b427e8f1f034113f61c781af08da0c4c1f88315054a3e4c7218015230604b4321864909f90f961f881af071e141456a8451174611b47f981390c4210ac7038933092212bc2988521172a1a9c9db83e50a2914161c781af07e20c541898505054a48a2282c5050bfa444454e4505871e22340d786211c0e15b42fe8a9d005211342158401095e4dd49d08b95014648b459780ff017a050c46744df9e32392c731438f835e10ac1f88313062a0aac1c788e0881f399473143a5886223821d0d1df162e489a1cbc26d11890e3e4778ba3051a2c2a160c28708ca49420d7c315035e0c242d685b70582095431a864912ce2e82160c6350c92214425f9210835f0fc42fe8b9b058206bc1c7888d1646117c23e885d16450e3e050888d085e4acc3f88a071cfe0e3a026c45d103a200c33688270f5a394c1438f3f1cfa0afc935839d1d06013434591fe871f26c41988f6b159a3f94561436f88ba)) (q (ReplayFast.packedGroup 6 0xbc0a1809086fb0df443f490f90f239ca0b1c16302611b8e1878fb284670ca411942b5856a1b8a482c38b0c5d23fe28187bc91ef180466348f584fa0a3469148ef8056404a471c0331c8908669fe821886a305cc1a848e1828e384a42dc6df10b5236601793a68a470e2c29148cf8af6478214fc46d22e9089614f82248be310b42f844a7894e47b2030c46f00c1019e00080668be711bc2f948c585c64d2a444c601262d21d6017937490e74f7c4cd4863885e373a42dc4771db9215e0a98faa90a700ac55d452f835214ba424c02d11b120a64148bac908f0dfc7a64337866e0aa2172c32705c91da60148f19140e1da2422c4630c9d1d1e3078746908713ac33f48359ca61f6c9ec48338cd20c0a413d1fb0fe6206e43c923a902b00340f84811844e03cc03b420182de460a0fec1fd040200923f0c30f1d511ed602b8f6e86d317ac70c836913324fac49a47b3942a284c2698a1a8f5b13ac0a38e0c8f233d2c89391c28e1731cc60e8fa718ad181630281510e151dde12885c08eaf24cc4be84af0ada4ce428942c18c060b0414380011d111cae22d84e1247a11ea38dceb720111c5e23087e08e2b0ef42fe82b70ee51c4e13380948e23180c02693948c0b1814385815f194d1c360a98cc28e171c2c0a7815319951c2e3028ca08e13021c02993328def0eb41d58f928a47148c388862e87d3149474a433d838a3cc2164c33d05920fa2371c399079517662ec92911066184a11ac2110469195684a80b6846719540f782328daf294c88d907e8d0b3ac4982465d806246c2196c399041e0cb4847464f84f62fd4002800104b639344214219a452086479546479d9a45521b2c365132917c601c848a8bd7193c32344f584fa39bc15e83b783b24d120d3c45f1e85050e0a1865d034e30b21c3ca7914f61bdc52643518a964a020d3c6d7034e050c6bc41d786a20e420d3c13902b6050c017814f1a9e1a1427a82af00c6069c0eb838702862d1427a82af00c6069c34281390072114c21787070a3e100a1c3c2af070e4e9470c41d78a96075c35d83e703a6041c2f583b7278d17ae59a879d2595069e09c815b0286053c6a7868509ea1b8c2f5854b03a6075c9fe81a7278d17ae0a18d8302b6050c0a78d4f0d0a13d4371802f0be217aa371c3db014517c60a1814f1a9e13d41578063005e19cc29f85f100721b2621785728be34ff43848ebe8bd71b242f593fd0e1214fc9468fe70bfa3d0a2f5c2510c320b5c40d88350bd617c434d91688d9324343648619121a248429886e327fa3d0c384c45f08ba33ea27ad17f0d0a00bc2298e710ada13d22afd17322a913d6307910e8893114c95284bb097a457c02b84230072110422484f50d8e402c2af864a8e0f114c01c842f1ce2100c2ba857909761eac35e852c81db00e421780ec8daf057436b81431afd1b5e0a1865d185a113c0a781431a9e15240ad81390862187c8bd82570882399c9d78d810862125c31280750dae3bb425d856d0aea145c0518b310d791b5e6798aff0d6e2e24776465d9e361972363c6790cee105232ec65d028635e4342814f0286353c2a486c70dae33c436ec6250856125a36bc685029e050c3bb8d4e8d8f5094342865d029e050c6a781390082012436393a91ade459413a8d4d0fb235546bd822d0c063a2a363c049005e02343a68ecb089e1524215917b1f522bfc57e8cf519f615ac8a1918e8d0b050c342465d82861974342c15d1afd15ae22984f309ea269c20084bd0882111c3d5858d0ad6007c20c465d805e050c32e937f1b01197607f8143005e3b0c04691c12256010432e80a90d0a021423987d9166e2ce46a9803f1d8a15ec2bb91bf0d171eac25d8f9522d11a163ec8cf48cbb358c7d38cf88cb70c3c18581a48c9f193c50786e11419193e37686e71459191e5188a110dee28ba321c5ad00f518d63078b268bcb05a413280948bc71a4c79c409d88ae02722dbc3ad034902be9b18191003a02ba2d0c44d080116560169132814b00cc05245738c32094440d81ae8ab7117c1468857000a0004785825a8a3712bc95745179cc620744138e531e1239f4000808c8a1708b421c45059f924652280c16d2155092630d824889fb230c0d0406180c2165420c44958a663f2423c448188e60cc20d8c1b124c511163f88e7f24c510e630190fc88270a1c307881d104e3b2c02688030f5a1fdc79f82bf0de648121ffc4211df2406c02f903287e31d34398926287db076c178887d00664fe21f2c5331d7d0ebe8d3810c871f10bc4b3438d8e9e11f21b3c04328390cee1ee871c8663148428d85250d9d0b4e23982d282f725ec0bd8ff2862f12f428b4313889a10ac202430991ce023217fc6b120610bce14e822508e618641228fa71f260b5c00a801f27b50bae01d809685d30ebc34d42e787da0cec1d4813285cb194c1b582f285b7196c96642178072085c78342cd8cba0bfa095c12b06a908f63589394836725ec9948ff2835f06bc02a8053176106be03c807b047e39420d5c45f08ba323a097c0bd1ecd0426122820481af0a34018885680c72e6c03180ab8192035c097802f007223d4217825116f601fc05580f31c220bc40ad80910e923e9406580d5001a12bc8c98e448157032406b812f11ea2dec128842f005e4ff458a808906120c5c9658f2100fe01045de810d07ea) (ReplayFast.packedGroup 6 0x281c3f8874d0f163b2c22d88b123ee174c6818ebf1a1e1a8c29883dd0da21c8208cc02f011a281c3f88119258e36d208cc45b07ca342206dc8af281e2292036c42f04a200e42bd820724220824130887e801727d421789f100da11dc171800b13ee036c4b38119229a27fa08cc45b1a1a27e46848601138e188c68182611431036e08c80db19fd27fe2ad8db693f33434684904f1a1d0466027845b07ea27e401891550e9a1d140ed87311ca61c9c12f87bd21c602e408c834709ca060409b8d4e93f3156c6c849f793e201b423b82e3001632ac4e98c7e93eb27c4036847705c6002c5fe8c110ab630fa4f8c9f11b31279e4f39221049615ec02990fb238d27c64f189e4803300e4217857b0496279c91080190036471c19c83ae93cf10bc72c49e5801632a2281c45b07ea498c9b387311d0a1fdc40e91950a064e524f1c60f17a527867ec8db893bf1fc4184ca071cfe0c224edd14d1a11272e19681f08f1348649fa429ba26e11e2076ce850fb6407414d9178801703b4036800b08ae272c33e916b13b61e2461b49db807a43546a7916b08ae19f41fa845b13b6277c02780a51b1d277e6818ced19fe076c753825f13bb428445849db88b60fd46088c31009e02924e5c00b1336272a4ecc30311e1272e076806d182218d461949958c123c5a3c4cd8908663672005c8c500161e244ca86b11fe604e422a842f1ce224cc2b684af0ba6208c74085330a292656005897b04ca028a3c4c97b04ca159c6cf8d8d08670bc47f9813908aa09442178e7100fe24cc2b680f3095e22c43c480d480173fcc22a899508be10cc6c98da51396494c0b48d891a9e076c13d84eb1fea002c80044339fe611544ca89cb24a605a46a784331b2e27465b08d86932b23140768d0908aa25ec4e8856704ca33fc68181db1d4e1ac44ca85d293a303b446289d11a01275e22b816b018631724eac4bd0af224c24e9d0cd224e4aca4e8c45501da3414684845b1d4e14cc8fc47ad8fe22f543d6484f909e273e72987ef258d2736358875691fb0d2405e81db006621aa076c06d01da4ff461e40ed91fa3fcc09c88c5208e1a540c0827501da486c0ba8d4f014627061a489c0823f047c12f40ed91fa2314823818108e643840288ff3139605a46a780ed2052393c40287ac81db02845b280ec939723146f8897a938f1e0c3ca49c58c1e1f8c8c449c1817a2c4a47ecda9118a23f46d349b78ee24bc247ec8fd133742dc0d948fd9b323fcc4bd8dbb11fa05a46f848fd8c1e0fd46a792c11b6923160368c3c905709d48b846ffa4c61b4e39893b885e715ec179468fa64622c2335c51501fe0d2e404818d9f4a035208dc29d0c3216cc78a844305ae171c3358f8681bf037c8c0406d9b4e27140168f0f00da32a206dcd0d27fe31fa036c9b700da00f43ba806d1b4e271406d84ff031a046c1a5458b8d6a41dc25d80231f2a192c4d3858a8237076c016804908b60fd45b4811b1f6d0eb630586a924f620fa1a5c457136e0abc032942a831b012422d83f503b6340c58284ff005a0ae439d811b9cfe266c3f1872904be15c42b7834b1189036e0368457136e271c30c808301423dfc7d3829d08e6005402c8b59012e068418e83ad07760cc416b84430b3e24c2036c9b7138e27146d3804908b60fd406d806d0bca353c0c6802d0092046a06fc02d00920fd406f418da2463422036c6d300da063206fc7ef05c21fbc06f87db0cde4b62036c5d70d1e2704016804907ea1fbc170806c8d1f076c5af8b63005a012422d83f51f6e39fc4cd87e30e52097c2b8856f093e0474347418d88b62d4c6cf8b4f03191b4e2eb845b1a122c0437f8d0281b726dc4e38619138a369c14e89cb01b604ac1cfc677275504ae14e8473105602844e482651f4e016430c84770da5036e15785d70c32027c14e8f7f014227241328ff30256036c305845b1b722db437f40db805a012422d83f5107e48bc47d88e511fa1fbc3f98229045e19bc170839f0fb621e43d180db22d9272e4db89c7014227241328ff302721d0c6cf49c99f4e0054239861905a6026421f919c938f369c024941d1b751dd613291a88dff4604036c02d0092116c1fa87f10fde1fcc3f1899b0fb621e427384e90ae24b6437f806c874700b4787418da302037e016804908b60fd43f887ef0fe6394c3ed88791cb6438c96c916d00da08541d180df045e1eec3ba87e309d606324e2cda7138a44c465440d98092116c30080d9256527164db85671b1d270e0248e530fb6469414d92d89383116c8c049bd89e612ec8f249b7936e36624ddc74f22b926e60ed90ed203926de6d3887b8c1e21ea4dac879227d26ce8a68c9e936300ac4d2c53301fe220243dc0490e9e20fa369c66b05ae093c369855110f5266e0ed8eb70f0a39fca0d4999851a3c2c7f2499590421e1c43e49938026369a171d3fd21d630fa0d8c27d045a06c2170c2e105c61c9a19bc669066d264604580a30e920bc4471898b9f4a4c723cbc6650f2d262696192351dda17c42cf8e990499261e244826a92f3108447589698b1a41ea4a5c551123d251625b8a90926b1a9c3058935095e17444118ecb1d021fdc54a850c926b182c498856d26ba3cea497ca4b1492134c52346e78dce1bb449740d581aa000c06746d9809e118c81180031ca914a625d85288d371a6c7d686d89243))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30bc52e8c628b0315047d884af0cfa07a462b80fd26a2138c62f8713027206f499880d48983150443f847a8347068c2714445a0de120a095c00b0a82116c0958121088a11ec3f987fb0fde1f6c2608cb908a616546058039085e100c2578c8d22f215fc07e84e30cf6160430c87768b0311dc66289130c1e22242ab44c18016150422d812b02421114050808508e6114c65c84c1007210bc73893fd080615b42ba85790d1647e456c44c18b2a302a222c00b02560484673860108b6150423d87f7105a19b43f987fb0fde1f6c72987f11d6e0fd42d98445009e294c76991791fae13042c0865f08a618042a084ff007210bc73884030ada12bc2e686870fce00cc07e82e109c61934400465f8b2a2512222c477088a004c6464445998a002c22d8541088a11ea2d9c5b313a632022d9c4530a8216cc1d68bfe8b6711dc2978caf0377116c2a0847b0fe239fc4739132824304ac00580a1024206ec2d9803d25ba16543f887ef0ebe394c52990e303021f1445587750cbd22ae96e87ef1ca6438c0c08a53007a115c4ea842f1ce224cc2b68575097622ac5cf8d630c96499c4ff930a91574b743f88eb70c1e173a3e2cc2d02d6140c36189f9014516ce22b92dd0fde1fcc729887914a6355c0b5923b20d6312a0ddc7c5037627c4005854108b611ec3f8875f085e24cc2578457006603f483f90c519f106ee00587c50b2a307c2a0845b08f61fe47c887f10b2a02844ea8473007a115c041845b07ea2ae43f184e508963e5425d91bf126615b42d585b323f206ec62c47c5801602843e2842f1a362e1c08c47c58a82116c23d87f310f244fc625472b8ed639fc9e4457196b23e9a090c12b1156274c455800b08ae281409043ada40a1fc475b828b9d4e4e4a090c00b1156282401e859508ee044c1d680fd0516004c4ea87750242305a145c0fd0066116c3008541240a1fdc416866d0fe239fc3af8eb715362754506835b279e407482e93950d120a2c2b6856f0ae224c4257907f0e560d3426087c4941b028c090c30302412826455800b08ae40ac6258a059ce215b44fac54120b922ae00580a1115627d42ca8c7713ca21c4502921b22d610cc6b64a05806a115c5d28d651ce210bc96e816b24ce24cc3f784bb1ca6269c8718181261227fe1a9826a93cb279496e49f9817203f451249f5a5ba00f43f78e5314a643546ac48ab801627d42ca8c7713f210bc2a0813b1266244c29088aa93f327c490d8cfa93ef0abc0d949f588b6002c68e854108f61fcc43c86ab189a27c69fe81b290db00b443649e5a24e294a462c2091c0e0f1405142c9a22e0b22095c00b08ee04ac4628cb90aa2165429d8c0b085e244a4e7c9cf1cb5276e358856891ef183c47b4945a1763032462c12b19c5222630a891690fb3adc11e8e7f1fae4f3c80e905d09d2139c145856f0ae242621d6c60f24c61cc4a004297a73e21ca095c2970256002c29d84770759204601a80511eaa3c9c13a8181057a20440db483986a6269a1d6c42f28090a5e095800b075a0a5c4388e011fe605ec0b4865f8866028a14bc4551ce215b42178933010602845c1887d1b8a0944965897b00a601540bd8265140622242fe860b0c0237a46f3897f05ae4a5414b883907e6197a444c5cf1d961fdc96e487d809e116c206c60f1d710eb6095800b014210341d64827801a21f2206c42f08aa39c420688271a4a25ec13284331a59209e9fe8f65172e180408c8e02881b1154738856d08b615048fc43ad9a324ff46e2860f08aa3dea095c00b075a04ac413840d0a06002c29d845b01461ac40ac91b31f461fc425792c50ad11d9e358803d08aa24cc2028507895e15b46d58a908a0705a47f9440d809e21a461642338a7612dc07e8edf0ece0352095c00b075a14ec22d83f5251604ac44492050fe23adc1198503081a305460785e5047a305a206c47700263162119c53b240a1fdc4168ee10fe239fc3af8eb70c02116c23b8c130026310c5aa8153260e3f5c13e85cf1cde17442c182bd000a0034283823301a504ae005845b118a10340959190927f0a741cf412b825631da49ac6b11e6d04ae5ea853b08b60fd449a91050256305460785e5128a305a095cab918b204ac63c440d88b6183c0058b550a7646543f887ef0fb639fc1fa81db04be0b7c49f866f0ce210324e5c11301fa226249fce7f1d6e076c2e785d1203a1f8c12f91050ade15c4352827909ce4262462c53b18262a6462688c5188604ac49a8c4e918b054c29d845b232a1fc45aa8c450c1e0fd449a9105189e308c30a8169022603f449f41bb853a3dfc7f9813903760b5a1d6c00b075a3794462859525ba2abc55982af08b61fc43f787f90f0a394c7c88a531cb6062461585e518be150407e815105e2076c01989cb037923162ca887118ad0eb600583ad0016165463843ad88ee31245c18d19118a004c4bd8de704ca04ac6e683ad1bd123160d68dc491630f049a1487f809241ba390c2f101a917ee07e80d487cb00cc81c4209878217ea08cc0351525002e0058da681db166c738400b93e2002c30c88c5085e4ff44f280ed0af6259c738843b087e276c82f87451ed503b64f8800b118a279430c93fd085e09449ef803908b60284017808d0e8a281c3f8811908a62144201856d0976269c6c7820923ee36f436880ec85c702e48554209811a) (ReplayFast.packedGroup 6 0x114c027845b1b8e2e7c01889a70f563afc74d93a50a62358c70381670305103627682df08a639c40028cc508b6013c2b6840c89db13bc27685fb006245548958c588bf7310c5b98b710ed113b627684ef8c6a001466242df89de0b7c2768e008b5f0d1c05c93bc89df453416f44ed88b6193a177c26d14310b7e0028cc5000a213c4388cb684271c6c3f8420586e245520c3c45b0e8d03260b5845705d5001606490b10009060e35a852c8193022420581a31b420012052c04f0e9d0016052845705be19f40528205000a032416f803b0f020284205800b19e2060c6b286010f3642dc6124183966200ec22b8083024311cc067cec50aee15ec34584088193013c20582df007602943c0800b22a60b7c05284570cfa00141028c25216e0b7a002c0c9228a001406480a508ae19f42fd4005819206a40528089081600145318120800b0b7c10280a3019204ec2d780a508b60fd433380cf261e0d2427784ed000a381495987f10fde18fc4159286800b0d2409d8b0d161234a495987f10fde3adc73f863f250e4e549c9825f030e060c10986af0aba001431587c905de1f02067c1a90816033a333c2050146032409d80bd0b5e116c62c83490cce1a54823827503022c4a333c5d7161a2c248dc834902761fc43f78e7f0c7e4a1c12f81870306084c00287a305de1f222fdc1a90112102c09045af93ca0322119c1db10d5032620580c900150816052845b08160324005860f08fa1fe47c8879b040a102c00580890256298c85b8233184d081606480a5081602240958a630146102c005860f040916ae7cc935085bf102c06480890241081607e85411e8e3e6445840c991aa0296044840b0346029485b80c91bca02947f9816f03d2115410280a2837707a407ac2af03c9029601e80c903760abc90f85671bca3fcc09c80c908b600cc2d58049014a35a417882b901fe1cec39c88810ebe1f6c26680d4814b0124019845b07ea02f40ed91b5014a21ac803872f0e761fc416f8349045e08a4398806b25662ebc07a89b88b5700cc1fa8c2b18be02f40ed834904be21ac3698041009e1c2a0ddc0c90376358443d8c2a837700f422a80c9017a06ec6388049005621ec6e29217014605142bd85fb081106ee2d588db037516ae46d803303d202f422d8c5718be183c0a282f108fa1fc43af80d3019612bc49889330af216ac2d7830309ba290a2fdc2b901fe12bc7df41bb8056012405e83f503b606ea222c3671c0506ee39780a30e620d2412f40c98cce05ec33384450cf600f490f93fd0ace0224064845508b60fd42fd89d30f5a10cc59686c903751eb659a86c91ad919ee333803d243e159c2228ff302721eb433d874318451eb63a18c268cf700f47f9813908aa116c358868f0ada102425787f48ccf19ec044840b03461eb42229217216e199c05147ad888a485c85b845b0c1e11f44e387f3136a309a3bbc15f0e851c1629d800a8d5700cc0af82f1102a0bc4806467b8112102c0f281a28ccf057c3a18c248bf733bc1028cf2893b199c498444588b60b363d69180840b39c421782f10af227620f2c8db2579078e8358139040906ee05192f11ab1033e22d800b08ae00ec531857b1f6212bc0678263048a22ec084820703c604e417682cd03ca165c2dd85fd08fa1fc43af85fa819f15ec531803b08ae3ec425781e9001643548a284450c024acc3f887f31d6e1d7c3fd80a302a2127461280bd0a8203f40dd80cf0ba21c14271449d82a21272222cc5b18c60f0430781510889160604e852112a912761e081ba888b3d1c0ddc7f91f2215047e541a3825600640d141ad84de218a0d1c00b035a116c88f812b0376068c60587f310f21aac00541ad825606ec67181a3801606b42bd8931095e07a40d142058ff23e443fb8ee108e620420d6c00b0ace15ec49884af216e11542eb81e908b61114307847d0fe21fcc3fc8eb70ebe1fec7c885d1035a150407e80bd0276138c0678705037906b622281ad14ba0812222d14518ad081622d83f50c1e11f43f887f91d6e1f8c7c885d10b9e1a1c1028c5f046715049a8420588b611f43f787db0fe239fc47d916d1ace127440c87e4835b30ac0d68d60837704ac00581bb088a19ec3bb853b0b02002c29d812b251615ec606824b0f8a054c3f38ccf04c2081417682328fcf10bc2bd9211095e054c22d86b11f451f167e38cc68eef197c33dcc8f205600645fc465f93a633922d9c5b30b2b4be4548458191ba4812222c45b001611542bd8fb1095e111402785810a7621a488f87f10fe62f5443c8a9113a642dc22a85e70b29160685b89d3228a31ca222c57b08aa3ec425790b708b6002c222853b223e1fc45ea8a9108aa3fcc92981390e86305a222d0b71a8a40ac60e41bb8256002c23b8445037614ec9458ce7002648143f8803f198a302c2bd8580888b002c22281e9096e068a222c00b088a42dc63844459c6e18047fd80490889160621780510496484403e84af01e6197a0ddc12b0b02002c23b8ce50a5e330c01f857b0376302421780510496484403e84af01e6259432fc75f1cfe39bc2e6c0051e2506ee23b852f0376330a2c0c4550b02002a2d9c6b10b9916060f4845b0af642dc7d884af0a8211ec3f887f30ff21d7c3fd8f91228a16040d1c54108b611ec3f88bd515221fcc3fd815301fa434c0d182328b2b)) (q (ReplayFast.packedGroup 6 0x37c1c78187000a162c0524187830e0012083c9e30009039e2bd824b1f1206b2052d14d1a4901b652b8e8e800b029404f81a301ce001403680a50346041c9268c0c83470b340d140a5820e068c06f8005014a08d464740a585be041c03681a9000a116c23b84c101490b7e002810711ee037c0d1806d071e1e6c6054107834601b406f845b05be013c1c7914f020d0b7e0d1845301be00fc03681a901420014277808508e62bc406742cf8a823f1a123c08508a600fc09041a3881601b40d481a2814b004c16c406d848e01245da824708b60b3c23d85310a12001441f85fd0c1633a4205800b014a0f9c1ab806d01be15dc57882df055e018c4e186d10c9612ec01f857b237d142616f82cf0a110b7e052806d0bae102c005800505be3232167d09d048f037c123838f020d091e22d800501be102c00580a5048e013c08382430c56338c674860b22b6271c13a82cf014518ae052806d0816002c7ee82751cb6394c3f78509800a4b1c6714247814a0abc03180df00da102c0058005048e302a052c0050c561424052915d1989142628480df000a19bc1c78c008cdf18d4315c0050c56012433789bb190519be315850901be114c01f806d000a021484e915d17362b64090462b8a12037c002862b071e2fe2315c0df000a18ac9808a8a8c5701b4284840b0016037c0028247010a114c01f8a8d0241091e6468af1048d14262848049000a26c44dd8cc28a130014662863501be0014646858b181501b6036862a859b0e3c06f40d989d64d92036c0d9059a01b406f8235871e039e95987f310f244fc284406d81b20b3406f80e70a12007e965842f003e01b404040e781b20b340738ccd0469142600289d317f10b369fe867081b3102c00582cd01b2037c4b3842f283e19ca06cc2cd000a0364339842f0a12274c6414509a5661fbc72987f11d6e001447b845b07ea3d2c645911d0f2a31f46428165054e271413e85d10a12267a06cc005059a037c0f488f711f619bc3648ad3190600ac06c46c9859a01244ca80e68ce700145fc879118010b3616680df12ce10bc338d2b3213a041a166c0df0b16001447b83f508b6507c166465f82ca165e1a98132859b4acc3f88e7f1d6e3024600911d0f2a2fec601819102ca3e2c13e84e5059a09722c5c42f26f1039e01580e689a7005c8db44b1896a12c440f42dd895e0f9216ccc0d27fa323a095cc4d27fa347206fc00505b2037c65c40e7800a269464540df85ba039c20582d9025606a4002845b09a6037c67144d385ba039c016804908160b64095800508b60fd407f82b903b6409439d8729030202e405e917719310e562a5845302ce13dc552852d06a2162a18cc54f123d0b7e157806307290b7616e82df055e102c16c812b00c6001418c839595e23144673431985b213ba16ed41f01cf039c00282d905be102c0958bff27fa3204027825115962b3c56882af00c610bc96585731182209465d89010c024acc8ad87ef065a1f6c2618ed2859b0d1c09940e785be0b6407393fd020f001460540e785b20014605842f05be102c16c812b04a206a41578005010223040738573020e08d429992c7139e244c3f887ef03963adc3ed89011da60c6433884c3276e2bcc1964235800a197a083c00508b6322c5608ac5191e14cc166872e81cf102c16c812b05be0204083825111820abc031800508a600e4965857310a2100c02a856d0aea0c04073859711e2244448a82dd065219c42618211046a1e3c39b8395020a19cc57c891909a6417216cd40b05b1199e00b907685b30b6489882df0816002c625842f0ae62f4c3008dea8747056c05142d985b20e8c37f914d0816002c385913118e117ee0de80f3233514e629c860b034d0e8e16c82df074617ec8a693fd18e117ee8a680310816307421793ff0d9235142b9800a89ab186433342d985b2102c2fd42d985b2114c027803108b6023475f870b22621d143a487db1f4a3b4c9d284cd09aa31e474d871b185a028c27b83508e370bc40ad80d48e170b7c1288031000a116c04691070e8a17f47298e5b04ea4e722b9c619055e018c128803927be15ca16cc2df05b20e8c9fe82af00c61c2c55c8c508e174ff49ff8c768ccf0a741cf8c5085b30b7c1d18c1f0cce17f41578063000a102c1288453007210bc9658851080602049ef857300aa20942bc857510e60b643d582db06a209c2333c03122110b7e16f86670e16001438d8cc315ae2b4c6578cc707ea14cc88e872fa56621f43f8471b800a331c38d941f18011c6e2298005198e39c42b688d125651c2e33382df2846381237fc0310d93116c9f246af85e2231a2c2c5850b9d19ee028867a8ccf278c33382df0dfe18aa33dc8c3035d18e633484be8c57001467342df8c7219ec16f845b081618ac8988c588d2b00e4217867c85bf19ec16f8d268cfb114c23980850806101425e85750d1518ae039862a8cf7278c31c463b88b6460460e463985be0014662840b025600142778073197200144368c0a80e711cc0428039085e01448428f33111a1fac0ca80b300f201ec31c863b018a079c0394667800a32e231fc42f1fbe2142277c00519190ade11382b7248601f2276c8ff0ba11036368912e85bf0b7c27684ef081918ae838800a89df10bc2298039080639c420589e309de17eea05800a89df12ec5cd85750af2) (ReplayFast.packedGroup 6 0x2f9c5f18ee51c3a1a5411240a59bfa038405288db04ee377c71680f118da11544678e1d009215ec7d884af01461ac415b8d3f08c638b4083802b01fe0ae4812873b03022f543af8513019a139497380b902c50ade70e83f501463cb405a92f11af109de0f481e481b30364266851281e342dc21786111fe6377c4998d7925ce04e40b784af014600cc05e82f10d62034e06990a90a2502967168dfd1b5e03c4636827701461ac41e0815906ea377c11680a5056e38cc301931116dd02966368e2d1b5e37f41e0815906ea377c016822d1a7e0294538437588aa15ec7d884af0a6e040440342b79dca38740248159078202947b042779bfa03c46368279056e377c13b8e330657180c0d842b798da36bc71682670aa20404089853712a909e66368daf1a7e140c85c8d7884ef38b40788c6d005a08b46d78be117ca3b9470e80491ec21cec3a0873f0a6e04043c28e7f0ffa076c2fa901d03e215b413c8277126212bc27084e309860cac42690ce81e342dc6ef84551ce215b40788e3302331e6c73140f1a16e377c2178be717c63fac08c80e39c3a21c469f40e19c5a03840718e331bfa180c66e82b718da3c643a687450e921cc472988791fe234fc04282cd1bbe00fc89f8e1d0842473447590a701e10b361168e8b04ea08348b38e1c856f37f43018cdd0f2e07b62c583ea81c737f466e80e31a7e1dcc030cbe717c6163c237806081c73b940398e1d209a31b2070c0e11c5a37f466e8daf24da1d347658b6f1c22398c2b686030e623b840ab80e31bbe00fc46988ad071213d2071ce2d1bfa33746d78157208503867168cdd1bfa36bc936874b1ea2055c07080a30782038c00c81ed18d9038e6fe8daf01460f047168cdd02ae49b43a687cd0d620dd41788dde81c338cc66e8dfd17ce2f8c07080e31a7e193c42284591c3a163c030c2310842018416641ff9fd61dca071ce2d1b5e49b43a58e811ea21d2443c81571dca38740ff8ddf01c615ec01f8daf1c5a092c028842f1d92154425785370a2a0adc2e589ee83ff3b9470e8e2d1b5e49b43a58f510e9a055c0ff8225a0e631b20ffc7311b5e014480e827503fe060411240e19c6638d407083eb84da234a112c537249103867168cdd1bfa36bc936874d0e623b840ab803f0af6038469f88ad21b209ec0ec82bd044e2a1a070ce2d19ba37f46d7926d0e9221e43a68ecb1dca38742e886a301c2038e1f58c6c81c30894239857b007e38b46d7926d0e9a3b840ab8be717c639c41258051085e10f421f807d0b86101c41d85510d0212bc29b8f7306460dc451389af108e038c070813725cd1e6e40e8e8524c51e5e69f878f88ca193a2bec6c51d2a15f23b9c8451c391c5622a92528e07053c0a98ce48c0f050c672814719350c2630383c904fa0c247a746c984fa1b22379d26319651bbe0028c528d931b249314357845a0d5a375c031034d1b2641785e08ce71bbc36486730e061bcc54246738d921bbc52c86eb14a916d60b2813285631dcc15887150f1d0ac648382b111c9111e33985b51d2d0ba622382e8835b42dc0d644f389e6275a039c58b00e515ce2178572863f19e43cb4315862a0c7a1c9c45b124d037e0f480de86df180c1b7436987260da2196c2b10659120604284808ad710842b5421780aa085a18fc31f14550a8e19082a28f23249c70e431d838e01fa151c31d05460e7a3c7c2b311bd18e631c84d28ed3002c6d1474f9d2e1bb2350c91d0d423af491c46a194d629a43708a668a8b1a842a293ed1b5d1a863508e348a8b15147ec8db48e8f06440984737a65a3662380c929125a1b84495435f914223241af88ca8c6f18dc75981308df33d1470846f5a1060092371c6e304810e1e1c386f514fe1c0452846f58df61be437a8a4e8e5f0ac444f4729921a1b9c49289088e3b0eec34d470b8c82131a37fc91b12321b8448e42a183360a82376c8f914b60d841b588ec8da341440984365933a0d944cb46c98dde29f453c86ed14991a8694489e08ce71a847ce467184f6346a337c53b187918ee1dd91588c57321c6668cd289fb13f4058448584421072010c021090917de2d8871c8aef03f409745098c82031225ac4b5120513be178865d11c6262c3a444c186a60e42174c44105d217e2206c0bd01fe43247de807087af00c472a40c7818e1c9a1b8c1571ced0d5e13d925085bf0c7c1868055018a087a166c3d70bed08d63b69028830f384446293591b29041e0af8e2c814b2c0c39f4005800a44c40c380051ed6001411a883f0c1617f406f82df1d8a041c04f82cd11e600fc05287451ca61f6c72d9179157231e413a857f0af615dc221840d237d0b7e11a8107014a4b1c63842cd814a08d441f860f18b1041e0838187814a08d49598c76820f029460f82cd020e037c0428473030e1fc441f85fd08a60abc031803f048a15ec89d80ce859b029422d823508f64acc16f82cd0a6631ca16fc0a50c750b3611a845b08f6041c1578063014a102c2998ab518a246ec00542358fe2061e7b68004820f037c01f80a508b6041c50387f1107e11ec959860f18b62a7c60a8063010a14cc62b84530241041e7b58004814b037c00f80df000a0294083838f0af639c421d843f005e05742c58d250ab602348848e0320f21d12052c0df030e0e3c0528e01000a00bc1b8808a83473e9417680d4814b))) (q (q (ReplayFast.packedGroup 6 0x19dc20d459b9dc220b4729804a8b1703f444345659d72207400493368abf0bb442944f59fe2449c93944ef80aa21ca271c6351a691386237933e899b099c927439182d6119c074835321be01f2074c16b06a64c2c855839101d216da111c05d08e24614111935f1fc112060ba8f5688b34d4470544398c5a44e2214c3f525e102965f980a4846308c42f94411a20246521f5d351005e4f321d3c855057108d611a819c87471a741c8439585e237720c9c193069e16d215dc2bb19b50cf688b833c81e3108c078438d8a423fca1bac1010226225a1b7c15123a10cde13986ae859f0404089826d11150b362a58453006215b42ba85790f560d44708827306060bc40f688e30cba280400493a30e890b061168f9e8577193c69e427981f63bc211fcbb701a9081632d8eb280f310bc4be90b7010600e40288f8d00f208fc12985b9075d07b60ad84ee834f21c464440ed885e069c12681ed1d321ed49da843b01d907b601c92a5080e10ec2cd8f04834f015c21785b10b4a435c73841958f22193a03ec4c9066e01f20b8c45f00860e320b1c45f0c9d03c622980f110a102a601c8057084640b476c8f82814b3a649084061938e028a02fc061014a00146fb805f034e349c0028df7084200f422a822518b2100c1ff83671c09017e052806100be33140548d27198a00146fb8421122e180470287d907fe00547f684030af6114c6e382051c0102a60028df70842473402e87d91c0a11c45cf819527fe371a052c0a500be235403080a500be02a40f6860f000a058c3078cd518d22a3c69b40a980c2017c05281ed000a114c0b8842124f235348e68eb50ad609e46748ded015231e213cc60f058105c666a8bc9179631a40b882470152375a0f6c60f000a114c217838f1ce215b40f6827908923fac15d82c119d2145c71d42c186a209cc50c42bb9a9632346a48351074639b213cc60f19aa34dc4918dd6844b11540c140a5814a017c0308279044a00141c98e211a6e217496342799e5a09dc15b800504f10ade01e8421116a25f449991cd0aea0fcc18f42799c4231a44708d7084ef25ec46d8df0814b029403082258842183c48b41959d6a15ec76484a1098e0c3c18d819521961952052c061014a183c0028cd51c4231a42088f18814b0184052821d1ad63fac214822508be183c13b8cb91bca37ac2998287250509de3078277050e09e477791550a2e0b043a6856d044e20b415d85bc84f3117c30786eb08fe2bb4071c7f701c61fba13bcce71c6e14cc37542258c1e350c6468d491a361174299855e814b0184307800519aa07b41c9864f1a6d017e030805f014a089413b8d9918b200146fb8457173e020c05089d5084215ac49981130976040486e934d12e509de1128d99000a37dc7f58e0508ae2812112ce01044a349c13b8ccd18b109de0028df708523fac70286010e6e2992112c21103ff00146fb40a583fe018405286351a1502960308225014a07fc02f82770c1e272a13bcfeb08ae39c42b682cf13ea3522112c1ff00c2001431a8d3683ff017c03081ff007a266c112847100ba10846a6896908310896050800b000a2f2c3078c69239e3d1c11687f71bae3b8453182470146382471341ff80c2017c0ff821188aa11c4210805d08321634467803d20f507fe30780050016388429d894a80bf018402f8d99198a07fc6938211000a37dc66284531a9a060c6e38c590062480a108c0051bee3664700845f1d7618047028feb286231620ffc0051bee069e02e87d901c1060e73880f1a01e4a92071c7111dc220b41b7405f80c2183c05280e3000a017c078817102c7108448b40f188a600e41c7842f1ce2100c80780f080bf0014229860f02c6060c21087d92036005402f90f30805060e002800b1a6e3354a188c6882c70e3c7f58dd7001634dc66a80310a82069a071c60f01c6058c00280e102e3389c66a942118d1058e1c78163000a03c20b1c453085e00e47388575071e41ea078c7ff0016375c66a85410abd038e04284530c1e02842398ee5000a2f2c4698f031bae00fc06740e188424afa052c0610c1e1544774891e8097180c14384650a2e0b0473e8f3f1e96159493585df0422482c02583a7206d01866fe8e35014a018401e80e11e3e119c69f8c6d0086236c07192591c65038e0518171012a00f478f8d3f13aa37f45f38be3072a35e413583491a9a43dc70e40e180c237f46d780e11c66180c4cd816281c336bc01e808308a637f45f38be301c231b407881211bbe08b407140f198da36bc01e8dfd1a7e09e486a80a3108235e2071c02d17ce2f8c7728e1d07ea012409181db0e761ce439387851cfe02e488c825f0ada0d1c4988481017a42ac6bc40e1a16e27c47f580e31bbd01866fe8cdd01c2152c0788ddf00c238cc301818318da3c641168749087221e41668d3e8307114c5f38be3007210bc73884030ada15d42bc84bb1d9e1eac3258139030503c66a6838f1c3a509c636406181c237f466e80f118da3c643a4890f1c3a3b9403040f18062114c5f38be3007210bc73884030ada15d42bc84af0f560e541a88143132103866fe8cdd08a636bc0788ddf22aa03843a68e331d96180c731856d1ce2058e0898c6d01f62262078cd4d071e387484d8c6c81c336bc01891550e9221e40708d3f01e2401463640f19b5e03840ff8d3e81c3) (ReplayFast.packedGroup 6 0xd448a6836c8043459c14a91eb1c8211c402e808508aa00f42b38ff3004200940758129239a10742ce893086db339c6d088e11b0106360c68798867b0cf46b9435180c613521a5cccd069508c623784210d8e08c21a5cd5b0696018c8a68005190e2b1c118c6190842282c118434ba29a323a0adc15b12690cf64db8e0e85df26dc6e542df91c200f422a8cf319de1ac4178868f0ada102425785330cd50b3698d90a920fd0b2621083ff126509de0a9834b15210876697809483af13aca0c87310ee21efa0d3c043133105ce25b896c82b70d244074073940e1fc4564404b80a20b2419e80768003075c03a8001085e012c073845310a215e42ba85a9043a18a403981ff03ae000402580e700ea114c21788510af215d42d4821d0c5237f4039c07508a610bc428857500e615e42d4821d02e6236c0ad8393000a069c2088fc7190d069e00285310a7e2f5c383415b80e6236c0d3815b19a1069e039838f11b609dc0d38cb4857713240e54277885e00bc428856d0bfa443a10ec3df0d760d442a5871f0cea1eaa109c0050ee5058e421874481cf012c00088db04260714109804b03fe075c073804b04260e4c2fe800502c63bac9098d3482c7058c109c00111b6337400088db03ae039c02582bb1bfa056c82d8d3e838b001466a40e7885e00e403a805101cd065619082de82b7065469941078f7a1dba000c03903ae0004028810708a610bc3218e70820f0004028803903ae01d421780e780f616b47388407087610e433d40d9800a334a026c129004900060258001014600e4026846708a610bc1c78e71080615b425780e7000a32fc3f28dc0809b0004051842f01b2013485b897d12661e242bc83f30d8a1f8a026c0010146013406ccd231bf637cc0278463020e33047f98611027203646af41078ff6075a073ccc10fca370a026c1d70bfa00146fa80a3000a3bf465f40018002012e0eb8fdb0b4616b4782843b22bd00060eb85fd085e039c31481070002012c23388510ada1fd40028c8702b63b3a025c1d701ce18a408380010bfa06e413b87f5092a322c647853316de3f0c23d40018dbe10bc01c85fd000a00042338453071e2144201856d095e013428b804b1c1d01360028cd715ba01349c9404b8a2e1f946ec40018dbe17f40dc842f007201d40008ff3216e25f449987890b5a15e42d4843907e601fc18e81af0d8a071438f83b50dda028a000c0050002383c5d38e0b01c64992000c0050002335c56e8cd301c62b22000c0050eda1f04711804b0002023c1b68e7c820f34fc70881d701ce17f40dc842f020e119c1c7885104e615e418187fd005e084c388808c842710bc1c7885108ce075c31487fd00ea15b428b8bed0599041e70881d7085e17f408382130c2238b435892e70ead084e07382131c361bac668421381ce38441098cdf0c4e336a109ce110dd62f745ec8e2f1e96166c1b6808e81cf075c2fe81b9085e185407382ef0426119c42887f50ada075c30a85fd000a321c10e8d3a842718bc3fa842f0bfa084c7f9861112fa04e42d6845b1f0201fc18e853f078607145284213892a322c6488533042611e224ac0050eda34d2177c0e703ae18542fe842f000a0bbc233838f0f36386424a8cc88f3700e42298403095e21442b68467000a1fac3cd8cd88fd700143f5821d8d5208723f5c7e51bb50bbe0eb85fd0372185400282ef1c32467c70542ef83ae18543f5842f04ee0bba3f5c0050eda1254712462d805e18b2073ce11085e00e40eb80e708ce114c1c78851080609cc2b68579095e0c0c3f587fda5c232d23f5ce110c2a17f4017808d0e9a3b2c2ea86a903da378a073c7fd03ae185413b8cdb01ce1faa3fec1d701120aec70887fb8bfa3bf23fac0051a550bbe00282ef19b11fae708862f04e61ac446b47e78b363daa3f2c02f03d91f8e0028df5246237023e6c55b1b911f26153826d13f51f16178815b01951f06046804b8e8a394c3a6882d1dc22f0c02546f3811a166e3a6859b0e890c663f88e7f0de508765c785d483af10bc02f86df03ae092c2bd90a50b86415c16d88be83af07940eb8cc50632114c02f87c103ae1f1410e87c9092a34423e4d15f0ada182c32347c58f82075c0ff43198f82075c02f860b00be1b7c8e483188f83075c6fe47ada2aa1e8e3a58e8102ba3f023cdc53f000a2b8456f803910a215b482e8cd70fd61e5e1c991f885df00e40028cd315be2b8482782ef0fd6335a282c45f19190bbe002919f08be321a0ebc42f00be183417741cb82e600e42298403097621442ba8707134e1af40e581d7035d125601793a488b714146a38cfd1a7613ac25b845b0c1e1252282c45f000a38946ba8533096e14123c8c0051a6918b6257862c8a0b13ac282404b978e012a3b9c1631a691db63078efc8097012c711473f817a324c289442988c610a206cc6b107ea13ac88287bd0fba201406c42cd859a3782388c7451ca61d344168ee11c3e2eec5df804a8dd738440b086eb011d0db614386030ea61d6475b8ee1231e0db415f46eb8dd6387c4228d408c4f189c5b746eb8e9a3b2c5b742bb9bf6386c69e846305751a060028e228cef117c9f3464f93be49ca316c56d03d917ce0028cd88bbf43e40474445888a34922decee518b516d60028cbe814b40b402b84230072060c21d80a5082d16c63b68ea28837)) (q (ReplayFast.packedGroup 6 0x1478d8cbe863f114c3ec8421002a0ffc20142b79bf24ffc6e040db8196008400280db1a42320c6a68d2927fe344206dc0210196036c0028d4d043b0d9c6fc40db81b61f340218005031e26646fc418f8842233206dc367198d032e01080111c010086065802103cd01360ed8fe5006641a2010c0630462036c0318011019600842b3842112fa15b4499804d007a1dd417a88d5022627d46318c4d02a20bc42a080fd12c6148449c404d91aa30fc61884210c0201344be8c110ada418a010c231004231cc61d811b8a82087208bc18510dd00866398da111b600846158c5f183a0a349bb881d0842063a06dc0630462018c00880cb18e2045c06d942318ed036e5fc8c0d08ee0c7c06d41178196302c2ad8c768197004408b80cb06be018c15b835111aa002c01e877500c6044c08d81010a820cc4131857b0b0224c2198c45505ea0d6208dc619007a020c239829d073e3fcc33e83311262167408d4359800a0d7468a43518f2211dc26a800b1dd20d4215bc359056d0d7e0a280cb822e0044065897b04ca159c01e82b711aa435400282f506be354c0518dd906921b4c12f800928390d7e22a835d801603ec23b8113111e0bc425c42f5860612f424e418fa1de4e4a065c1170442045c008818f05ea23540058005007a1dd41ac8d391a5611742a08101000646e43f887f90056054475b875f1f22032a1acc8d5249a002a17ac791000a0d9c711423d9fee03520c7c1170022063a0d3c185211242ca065c0cb05ea06f20c7c18f007a1dd43c084211e6a27541818113034e0d640159203047a34721acc03d0f02180423b8541020225c20d3c03d0eea1e040d383671b75069e67f942d1a05063e03184211e6a25f42b6818f1ff641740d342f586d64e5211ec02d0202480c4b082f11a61069e6a28f111bcd063e2108f35034e36840c741a79a1236dc0d38d8c831f10844be85790aea24cc79a803d0106236c11e8d2d06ce385208bc11705ea0a740c7806309aa0d6400585410202412c8de8e3c86b3045c77282f5822e051417a82f7800a34da17acf1b031d0ade0028e20831f063c08b429b85e225320c7c1c5028b018c118411780220adc17a8117000a5084713411788ee045c00580050a5e335a08bc2f719ce114c08b803f0af609147d8818f028a33520c7c4f702ce4d8c0c8818f20aa134c9068e9d03990516257804907ea091422e8c99005603fc05e8145014609849dd820719d2076439991f6828b02f40a29349019a33a43ae862307ce49f49bb411799aa32e43008af108ba045c41480af0a6209d4a014117805a01241fa8c99017a076c8da8fff10d61c9c3ee87f1022e1d7414d42f799c600a4002937f1c450bd615b801100c60bdc210831f05e90d2e80e8cb8863f1084475858d08e2021493c856b22d24734254830f0e16172217bce372842338a17ac11301fe225216fc00506ce335a15bc2b700520b7c9bf8d4885bf3c6c15bcc8d06ce339a14ac67908350a26954813182863eba008c13100223162098c01102620a2415b8005052a23846ae42959e5a0a5215bc005229a32fa0adc14109d6056a001c003000e4542098c01105123b9409841658b720092098c4ff056e0b7c27f82b702621d0c8bf8cc4826310848e6847100ba0644829877701460594865813085bf11dc27f87370aa2044c44b8101136504c644184c709f204c2144c011199a349a10ed01920b907f630a805e80c311dc2fe860b00bd0046008806103cd052e0a588e883cf001463440eb940e1dac995914881b714bc5fe40618022018c030823118ed01860308a2900c2036c22e80a3136e30b206dcda108ba108449984af0c0219bc23f87f117aa504c6304061a29a302a008c0eb00c2004411080eb0022018403180db08ee018c030801103ce13fc2a88ee9022603fc44b41e789520c3c2eb916700ba471426386450c823904253888304ea11c4042845d0b92112c0f388eb0afe21dc416908683cf0c341fe83fb004a0bd40f340db81b613fc302874282fb3e7434f844681b747ac02e92ed1d2e12a41f0808509fe14ac0be80a31152229c187835f06ba0d8445280db115e0bdc0fe85090d890046008828904ca0872144c011199a0a2482287771a050a2601e84551b4225ec131809702720b7a11ec30307e60c7c21c84bf0d8a0d6483284a50dda16e41e983e10de90046030840b00220d9c64640118c021174014808d1dfe413c3a68745140e1ab43528ecb105a1cc43f8866d17d211fc276801107f20fdc12d825f0f9e1fa414488610f7249fc2c385da80c311dc1a5823d00260db446d806086db0db4030c60108ba01821b6c23d0696018c03984770026180422e83f507b613fc23b8eef15e2120c89287ef09ca13ac3ed8c9925b206440b293c30cbe15fc0e98747031e043c1a183450a9e030c31189a70b7508f60398cd512f60994300845d0f06115423b823d09710d2e039860108ba0db400592570fe23adc5ea80050e0a0d2c64385b31a56140c4708cf48697180422e836d00160d2c92b436d88ba00141b38c871b42236c67a89b71a550bbe6598da111b60bbc6a9434ba24e2eca039c0731cc103ae1a580eb06ea0db48a6904519560886210804d91d601740428455007a159c4998097044201347204375869649041b6c34b01d60a521a8c55106e90a56822800a81d7) (ReplayFast.packedGroup 6 0x1c1465f860924e61fc43fb8eb71cfe20b40ef40db814a01cc0f4847700064ff4000807908ee000c0008705197e0c649394073814a01cc34080a500e61e442ad80a500e6079c002800308ee039c06d8cd283cf0294039800503ce01cc10980a50016001470582231bea0f0400282231bea0a1c304851c8447001406dc56701b63752109c073014a1e4434080a500e600141118df50516084c669428b88aa00145e1800308260a2a111c0a5000a28a40f3c55b19a5038e258872c80e70294071800b000611dc073800500e634e422f81e719ae184446d833c83cf001400181e7003e37620f3c45f000a000c01891550a721d147158e53259622e49e3407388ba001405280e30016000c23b80e700e6022430888db0ace0bbc3698fe5279e33d41a48d2a831f1ac417884eb006602f425b80d280e70014052818f00e6321a0c7c533014a038c005800308ee039c90287ef1ca6180422e8003259601040538275278e413c002921319b1038e0c7853b014a00140718df91f8e34e2071c53b01c611541d6800281c7180422e8005014a038c75d8c8681c7063c052853b240a180422e8ebb000a32fc56e904f01c5063e0c781e6842310bc3b341e7800a0294713418f814a079c300818e83cf0bdc002855b19a906e61de83d507c617ea0c7c97b04ca117429d800508fe1fc45ea8eb7031e16cc695418f88ba14ec23f87ef1ca6000c22e8f772595035e06b8d8e814b029400140118a6600420b8ce851aa100462a08ca68007004400181e6802305c40088003183d038613d85650b9d033e22984c7094e14a2008c6350021000e0c78003019e038418f81c481c3063c00180e1000a18ac008818f0006038428280cf056e46543f88eb70c1e0ffc7ef8fec81c300140c78003019e3b9466a40cf8006063c00280cf01c20b7c64340e181c235340678003031e00446468ce71dde13d2070c0110c1e063c00193f7019e32346738cb900860a1c1169250819f063c001800501c23352050cf8b0fe1000e067800301420e4c00880050c1e0abc23b81b908fa1fc475b821114c60d6431a85d10d52017c30a8d3a8423000c05083930022183c0dc847d0fe23adc002835f06a21e5490b83588373000c0508011000a183c69b83571bad033e00180a107260044002860f019e07a423e87f10fee3adc73f882d0c6a077c69c40cf800602841c98011000a183c1b0847d0fde1fcc72988791fe20b0468a40a1884224cc1ff8003084243c433b897d0ada0044307847d0fe21fcc75b88791cc635245398dea800708442398083002200143078477007a115477282230af63ec4257833111aa298c3b480a10372033c23e8bab0fe2000c3af88ee866308447728011000a183c23b82b70662236c0dc80a306ba3882198c4770aa2004400282111dca1da415b83310ff23e441118101208a133422c422384223b9400882af03ca001423b87690022001430791cf045a375a108c2110ffe0044307822308fa1fdc41687f11cfe3adc008800503d21ffc30781df000a389a111c21100220abc11181e500150d8e1f984bf0b92128c2254361802200143078d391bb20d5e021845f06ad088e00880050c1e3d1c8e787f10fee08b475b8e7f105a376422e81df8b9e17443288e6f260e077c111435f80220014271435d8022183c5a8919486b3004431a8d2a86a31c1400884771fe604e422a80050ed2183c2bd9253126206e42578b551dbe34ac3ad884a831f0044014808d140e1fc4044818f0c1e0abc23b83310a7e017c1a886150ffe11f21a8c0051c510cc65a48010856f0044157847710b607f476e418f80223c6450387f10c1e0adc157818e856f3b9c467422386c648220b8c05d0fb2038600882af01c102de86580b682434394012411f8c323e3a08dc349030a1cac3a991210012001c08f40d188ae13dc0b590d50cce14b2065d0a3036d008602e84711c8213f40778485204d004601080cb0dde032c01080110b7a0482008c02101961bbc01080110196315c06888d5023630ca090c0210196004462b8453000a314c46780cb0042004462b800518a60c7c01080cb18b6310c60a80db8da63f92068c0d10042032c0028c5301b6175c2de40db8042032c0028c5301c2034601080cb0022315c0028c53063e0084065800518a6004462b845318b6233c01080cb182a117c60080d71885032e01080630196021406d8455007a03440b88ee5000a2e4409081b282e300840688011019600147728df481a3036c065802102e200f478f800501a2088c6fc800b08ba298c051815101f600ac2bd89312372000c25792d50fe1088e87880d1800a00f478f82231bf200146e0800b020200b422e80050c024acc00187f10fe63adc3af887900e21e3442980d1027612bc7718d5c844700f44bc417181b600840088170843b00f4042822282e300146fa8455119e380c0028df5084225f40f2856d13ea365a06dc0db0042032c77281fe81b7008406d8005197e50846fc40db81b635340658021000a038415b8cbe81b700440108cc3019600146fa802922ce09d4046874d0e921cc443c83a68197008406580db043a05c4002835082e301840b8421d800a08741988d20843b001410e83319a9a06ca06dc0cb0042004406d8005059237d206dc02100221112065c021000a032c06d833106a30c7c6904331863e)))) (q (q (q (ReplayFast.packedGroup 6 0xcf60018c288677000c6b743318006357a18cc0031c3d0bde0018e1c85df000c63242df8006374a16cc00319a10b2e0018e1a8583000c6f942bb80062f0215bc00318d50a560018c388517000c62a427380062ab211fc0031bbd088e0018dc28427000c6f141ff8006311a0fbc0031b1507ce0018ddc83db000c65a41e7800637820f1c00316fd07160018cc08373000c57441ab8006341a0b2c0031a7d04ae0018d16824b000c69e411f800634ca08bc003183503660018c8881a7000c69140ab8006322403a80a5180d01d605584310a92125c3128075179a17c47768489253216b42d4807f0992119c0698af10395034e13987b28157000c2338c89000600042338ae515d2114c01c801f085e39c465a8081080615b426481cb03923842052c04308ca489415c40a188a200d491392e50596491203ec44f08d200f48618ff2803703cc00d4073805e0522030c54b03a5004625b941280170bc427580bd01a5001625a88608007029423b800300220004005800500c21504307923e80c300440ff4005800a071423b800300220004005860f00c211542a0800300e6078c7a3406188aa11dc00180110002002c2a08e710ada1e5a002c47700060044000806100fa001403c8d2080fb00442da406180c250cc03e4061814a028403e854108be0044030847f0fe23adc22a82250005028603e8541000a00447e38cbe80fb11dc00180110002002c05480728023000c0398feb00064ff417b800300e63fac008401b830a4dea00cc00d10ad0046008807d2866002a008c00300e600440558005046228a466a40118006004403e8018802301f400d8011000602ac039845520d6020c01c842f04a2186473892cb1cd601fc0bd93df1406014c1d783451c7e170416b85ef0bd2112a008c07d003600440398271000602ac01c8231085e094430c800b01b202849ef86b1022e0014659811f024a15b42e182fd0e1e26fa092c6b102b2276c2e98779103a06e4742932505a1047e358815902fe267208bc0d90e0a11dc317855914f6182c2f940df896e0bc407e8276814332c406f8cc880fb000c2b980728037000c0558073085e094430c93df08a639c42bc8039080615d42b992cb1cd601fc00d8053075e1a2c1858345067e17042f7811e80e701f405080050006084c03984531ce215b40c18477000600040058df90c1e03c60a78ece814303c40508003042601cc002848119ad02860398003071e000c109807308a600e4050842f1ce2100c2b684af000a060c0d540a180fa11dc001800100e600e4229842f080612bc00280a100f2084c0928d0d1a523474698854126a20bc408b4125800601cc2298e71007210bc201807d095e15b4109812b0146117c09280fd02a20fb2095c45f000601f423b800100e6114c738856d0426366c30780e0824b11dc00180011b2237246e885410b56465208bc0fd02a208fa050c003042601cc229822280fb01cc001838f000600e40398125042607b400280ab27fa114c032842f1ce2100c25784bb03e601f46868d39164a04ac8aa814f0a8211244d3803101fa1d2471e8fa5030241fc0668cfb0172440a03ec073042604940f680030072114c002842f080612bc0f980ab03ee015c03e8251049a03cc73884bb052a269c08b802f22aa1d249d28fa5051617f40f38dbf05b6053c05085c1019a36142c980b9010e0592145d1550e9a3b2c001863f00e508967ef8e70822f00bc22f8d91029e150405090351ab2182c08b8dee83ef01cc001803908a610bc20184bb095e39c4109800b17a200bc4d3854101fa028471e8d73030205b41a9930883e701cc001803908a6084c0928775000a088a0f6c125000602ac1098073000a0e3c2298039085e060c201808117a20aea092c00327fa084c039845305160014092822520d6486c0058d391c1e04e46b9845f023504960398003071e0a2c109800300e6114c01c842f1ce2100c2b684af024a028c001803900e6114c20184af042600bc0f68dea835737643f28e0e824b000c9fe812500ca0b646558af7197606ac667854101fa0544178803301aa1d943ae8fa50f16394c3bd81f703e606249898009065a4692145c00300e60e3c039800308ce084c2298039000a088c21781831ce2100c707862d1bb1088e0c18cd684270014109404d817a0132109c21301e201cc00184531ce215b423b8003000227d4005421381e201cc109800b0006114c1c784671ce2000c2b693fd04463f8c2ad8d148447000c965804127fa321c4cc8cb2842701cc0018453140903c600180f100e5079e229915f254a12ec2118057052a269c35a8039071e01f41ee80ed26c20cec29083a2839327747f241178d6a0f740b684c0814341fc5db811680e702940508681000a01cc0e4800308ee4ff4000807883930294001807327fa02846fa8cd308ee000c000800b0a82193a050c0050142029423b800300e64ff4000800b1bf2072403c8cd68393183c79140a1800a0294001807327fa1804050845d08ee000400581e71d7607220f3c00300e64ff4050805112f606b413541c988ee000c000800b197e2d5466440a1800a0294039800301424ff4300845d08ee0004382921281b715ec0e440a180e6029406d845d08ee000c9fe80010e0a079c22a8ff324a605a46e08d5324e613ac05041e788ba11dc00193fd0002) (ReplayFast.packedGroup 6 0x22c73087451ca648cc1118ff103fd022e0f983ed0a160ada026c2af00c6071c01783ab011648cc02640bb896e146c3a48fa5092a03fc1da404d8756071c01782af00c6022c27e8251090a10bc96580391fb62a0c020810505960fd405d823b009a0d5a05dc251090623647f783de81170abc23281f30892116c0ae84b702c607fc02180ff0116419c3a287491ca621e47d28f7500d203341478291065202ec3db416384a2078c21780391fb606bc54182df07d208ec1ae816312410fa6128848311b2483c10985fd04e244a20e3c3ab03da0fa400081c703890fa6035851703da0fa4128847f037210bc01c8fdb150606bc16c823b16c2106a1f4c4b7085e0204079849507d21d9228dc4f5280d13f67bc82b6892b13d4390848284e709cc24a86f305150dbe32e874d0e921e2c7d2871b0a360dba1d5c075072b00bc86d436f904e0dba03fc2510862113c312839500fe125c1d58549264d0dbe01887c4823705ac0d4848302360aa40a882f1078214cc4d14353a3be05d42188b4708ae06a473885f1071a4a6424b86210b5223141f7892e855305ac241811b06dd0a5e073806b00aa029a08dc4570606198c3349314814f06a4053807d822601f2074c16b252610ac49984bb007a0c4c2ba89d5134e1af41a993090cb60aa4074407d885624cc01e831300fa13f2053c03d08ca175c0538ff321aa05d4241811b050e0f04153852d052d046e14590b90661029e01e90d5007a1dd424184650a3a0a3480e87310eb2046c0538043067914ce98c82408a5b0d6c0d4818511661a1446f405588ae06a42eb842f1ce224cc2968b4723be489c02a838d02ea4a6424b86210b522314937892e8a5b014c1c984571ce215b4070c60308ca0382029c42f126600d422b8083035241ac1288a29259639ac90d87890a4a01fc02984828a570a3449b4297867a010c14b43af876a42e41ac405380a60ebc71f830b0e9d0a6e07e829a8a3b0d7485c81fe80d701ac671441988d21064958801523d103662b6831280d70364244806a859f151c9c0406b81b2039c28e806b03520b3c605413f830a326208dc13f023501ae646806b181606a408981010a53109444a406b997218948b181a90856044c6058101005a01ac4b98739106a335228ec0d90a3a32346628431050e175c3e4451d81b2113c07381a90bae10c41ca862504a201fc99383ab90e60d1432c40d981ce03641d584450a3a00ac6a682d9219a1d44091451d81b2145e22281ed008614262328e7a87570e3c1d545058ebe39fc2e6825a8757039c1d580d8831b0544178818d1fc90fa63988fe4875707b423f81b908a610bc01c8e71080615b42bc857509761eac32581c92116120c0c08185083605b42cb4297814e206c3aa41c78a161112073c075052e039c0e38d090756365c2448d8d0a1630ec8ef9227168e36941fa804f130e05a40268d4e875747f46c6803d062625ec2b682650392367a0e3c075052e039c0e38d43091200f418988db20c237941d583e8898711a495b859908290fa6700850b18e10eae01e842b09160c4c2bc84bf0c92236c7f983f307d210e477981af1c02028c71c828705e20f0c3548a33075629020e3c075052e071c073431d8c4a477c2188251063a125a0e3c62508563fcc9c58497038e020463880ff12e60ae62ff8e3881cf04941b382b901ce159c0f9842111b625f4261848285730d9c09282b901cf0fb4073929b056d0ae6165804f07ea236c2b38da1090607cc47e8356852f338c03ac075052e0ae403e83d289b708b40fb44c38ada072215cc29709860ae426d8113085624cc4be84fd871a4a6424b85a912dd136e15c842b23be05d401a80830bae24cc4be838d0a4a125c31085a9234216b41f7807f075e0c2c36d86a11b79130e14b82b9073b18942158497071b0e3449940558c4a00d412880551cd10ae60d5876909fa0ae41ba860303560a1c02787170b063d2c91b87530eb21d5475b8ee10fbe3b4c2618459088e25f42b685d509b649ac8c3839d1fa90ae61fa804f0a0a0ae414a4505806a25d43ba81f72436120c47e8d4e89fb06ac3b4842f052a013c15cc2b921a21ce21cac62525c90a5e63f841d08560a5c2348f9b195a17fc4c48bfd02264a6c07f89730c4a327a14bcca3083a122485d8c9c815710ac12886252596015603f805500a60a5a03ac8d5015601d41ca8489191a302c662850b19710e562a486dc8007000c1ca44f580061be20c3c003030d13b600192e689c7000c4d644cd800623d2264c0030bb1130600190fe8973000c9d644b180064bea254c0031351129e0018b3e893b000c59d449580062aa2242c00317bd120e0018e1088ff000c572447d80062b8a23dc00319bd11e60018ae688ef000c5f1446780062f9222fc00317c111760018db088b7000c5bc445980062d5a224c00316f9111e0018b5a888b000c603441d8006329220dc003192d104e0018ce08823000c5f643fd80062f9a1fdc00316b90fe6001861287ef000c6ff43ed800637ea1f1c00319b50f860018bda87bf000c71843dd800638b21edc00319b90f560018e3487a7000c6d743b5800631b21d6c0031c650e9e0018c6e8747000c7174393800637f21bac0031b290db60018db286cf000c6d64361800633da1afc0031af50d760018d5486b3000c6bc4357800635da1a8c0031af9)) (q (ReplayFast.packedGroup 6 0x6c0538edb0e923e940708e5506b1038616f833b05960f942298ff8814f08c40f383a306be3b6c2298749254a3e9416e401b84a200bc032808909fe14dc0ab914902f21d143a4874b1ca63e947a88e8100363fac30c80a707ea118c02786d91cb60b840c484a706ba03f425b8857037a1454006832d1c8e172c4c740a78a6e15dc19d401b800e006c1af402580aa018c012408381fa1aba012c039005e10bc1288083004a029c30c93df011a1d1472980e105ee438c0c083dd08a621440b68403261212ec41c40e189060f7411f845304ed029e017800703ce0c641d180fd029e3b6c2ef84530e920604201836f1f4a12bc24180cd02da2a82012c251085e021c01c802f000e015c118824d074603cc993814f1db6114c4288749254a16e47d284af21260092041c00701060bdc01791490e8a394c87181810e923e943a687310a6e08fc8c6885703b616bc12f40a5800e0eb2041c2310759006e0c280070a6e1b6407583190ef2006c1264055a3b20ed200fc4ff0a6e05fc0db837f202d001e00f800700aa027c05280e70112082c04140a5820a029485b801f000e01540528105014e479c8ef922704d605a46a780e109d61194776856d10ca0fd46d340e193a2364a053c0a5000e041402a801f014e42dc08240a786ea180c0fb92631d0a115440e8224814b007c02a80a51879020e20e8375088e11643f3406b89fe055c3864055820a015401e83130ada03840418105000e0d4c03580071c0101ae00381050106477c2f884af0a6e115401e846500d6056c05181691ac5020e082801f022603f401e80a5000e11942eb809f091210ac18980a7188624cc2b68c57095e14dc0a9823d02b630940b482a70a55015614682f90bae0a1c08284550106001c00f809f216e10bc7388055126619942ba8551097e1284076847506c503b621783ab01da4ed44b7859905560ae42a18a3885f302941da428d800e0e4a082c1050912001c2eb809f051a0be2155d32705560c6c7574105800e02941ca8105050e027c00f85d7085e279c17c4395800e0e540e241418282055c20d42f9854e0e5a082c105088908f605186b102be0bc411e85d2855b0dbc0514297820214dc7da429598d23954616427781fa0dba003c395000d09ce2418537207a0042084c48304c615ec4988109095e0bb413b42618a6e00ac00880df1012451c16f4243a0c20c0c3348930800f029400341ff8282069a0c6c899112a123444b415b828206147e9931a81b744143a9912080d71ac42178e710a0e100a003c0070912001c03580db0ace111206dc243006e13fc00f809f0bae159c20e81b90a6e12dc07e8153085e15ec8528e7104e60fcc146843b087a056c13082f901b6128417687b501aa0b64868875c82b713fc1f9841d02a6120c0bf8e950d62056c4d0894108360ab4993863683073bdc008406b813e159c0354007852e001c0c1801f181600f44bd82650856189418984970ada14c40c68c4b0393037c051418d986a07246184183803e175c026c44d030602aa003c297003e001c0ff8445052a03f429b84b7009a0634241404d852a140c097833c800f007c0038a2909060134108c537042101365148483086607da003c09f009a07b4019828d203a1e647d28857000e142214bc01f013e039c0358297084a114425e8c49007a25ec07e826518be07247e2818c897b175c050c0a10155109603581f3056e28a4219848283af06741ac416fa4c608fa04dc16f04ca026a00fc09f0352007c04480e703ae00f446d8ff31f0a04e42158313126615b42578ed1084911fe4118e810021116e2a4844f091d109605186b10ba6208c74085150a2614d42758d8283af10940eb929b07691126116823e875717f430682b883af0e4c212809f0352007c04480e708ca0abc0eb801f0ace236c1d54425803e027c0d4808901ce13fc04185d708aa060c23a842f1ce224cc2bc84218aea0d8a20cc15f06950eae241809f035202240738da109820eac01e84550086119435885d30ada25f42048421095e26dc1ae849d094e0cec07f82f107ea0fa68ed80d4875720744108e851f4a3f940ce835c83af0a2c4bd8da111b6098c19e848303ae07fa00fc1a9013e007a1c8c4fb0721077e30181de80430214010404b870a012a1abc03f0af90d2e015912c865310942614315911a1a5216dc41f08310ae6157805e85230c3418a428f897a1a2a139c4a50c71082e244804c840f1a4c35f4163840e40ec1054105805e09ca00fc395009a1224026801f038a000494d8444803f007c22280ff00d612dc122857b007e1114021828d08ca141480140d789f6197a007c6b102be144c40288090f7a3e9400780cc809b0134082846501ad0416654804d820a01340b1878f009a04140b1828f1ef23162147ceed1de615b47038dc70bfe191a0b1c06b1972058c662850b181508ee2a68fb882c73bb4779856d198a33a414393b1103a3a141a5410582c601341d58104838f1c8c80a8724820b11342eb81c70c4a10ac95b938b092e020408283b31c52078e2ff8874820b12dc0828c78838f1894215938b0572245a0b1c3ab009a01ac312842b092e4e2c25b8ce9020b17fc3538a5f235a29b2040c989085a17c401c938b010239a4312825105b613ba045d3e9067901361d5804d03ee0d9c919841c809b0eac0e3804d0002) (ReplayFast.packedGroup 6 0x1c04a813d01fa04bc8ef91e7027203b409f40e5813e0254003860702f2067c082889c804b02a40978095002200940b491df01fa044c157809f054e001c71b815304f624da012c0fd026600941c2888b026600941bc80950152021c097809f022638fc10280c101ca04dc2268eed0be200e422086650ac60d8a09fc0071c4d009604a812f015204fc07e800702d6339c0128e3682d710b444a413f8266001c04a80a9002204f4043812f055e027c08982ab040a113477685f1085a199421384bf09f2129409b83830d3a0d8c09f8553122504fe09f8487122504fe2fb82b0827b14dc71b4133800e0254054870301fa420404f9435015204bc0998eed0be2199421c8427097e12943684133a86a021c32d82051dda17c421680390cca10e425f84a513fa085c1a781a523361e7438481fb0b7102a6054812f026605d48ef8113000e025407e809f033e041444340a9825e056c099817500220abc04f80a90fc216dc98586c306ee005c8d440a98022001c04a813314c604bc0ba91df01fa056c05483c9022604f2054cdef015231ea09ec2af013e0a9c13d895c8267001c04a813301fa04f41de813e826704f4097844f012a0044157800709ee05b40ad87e10682090407e87e102da13dc27f835b013e4d3c2db813306ee0dec4ab894312b2256c326818b14c104f609e8007012a03f4008809f033e0414157809f110e0aac13d88b2827f04fc08281b50ef2281c7b58ce6827f053c09d8c9a827b04bc04a8011000e027c07e813d0792056c675814f027d056e22782ce827f05b4157888527de0aac08688a306861cba09ec095002203f4157809f11260aac594405782b214dc07e84b700ad04be00380950759046e5ea86b10b2a15a2075c5430c1a0632054c043005608b48368068812b0254054811301fa05dc074c551112e031e29b83dc8153025400880a901d63fac22a80fd07ba0bdc29b8153096e015c063812f06b1031e2418a5d10e208fa054c0111dae02a407482f6812b05dc04a8113002203f408d86150aae031c44b411b8572183444c40e9908a0f6a04ac095089e187a04ac011012a115c7f580fd1ce210bc4ea838f0aea24cc25784bb01d20d6411f82f700661b5a074c03501fa027c94983fd047e192c08d86b70721025600882af085e0e3c466405787824d5a027c3c90d4e201a008c04f0022006e0038e048023013c02b801118b242e46b14011809e00441c9846b0036027c04a8a630c2e0a8c074409582d63a845cd809504d63b145cf845709ee112c2e2828f09e63e5202bc01b0022015c235849880af013c1c94011809e0044662405381fa02f4824404f80a6013c00d8007013e015c08990b1033e001c06d92f5020b06146c040db800e31da02bc0a10759014e027801100fd013e00d804f00ae036c4ba805281b7015c027801b21620eba063c54307a9015e00d839d009f013c9478104809f00441ed801101fa044c00d809f009e015c20f819f027e251a02bc0110036015c60290b91929015e231844f08563ea42988c0b1932040409d81a6809f013c244842b04e203f44a7404f809e051466a404f809e0fd40b6922d08d6021c22784f708961714244842b1972302c578810100560a3c91d81db127a25b406387388037006c700801b0726006c02b80db000e3814075c42d08a211ac72b80eb0a31036e00d8057000e044c07e80db1c090426349835681b700f4244842b05920c4c4998a750ada12bc6fb83f508c6036c6e38d6302a608f40b4893c80af006c008800702ee331a00dc01100ae006c08483e30ace28a4241843303e5042600380e1251e339200dc057003604f408440df8a6e037c11f413d94520844241410980ae006c082c01107b503b684490e281c34a3c050405780ae00440bb80071c6e001c03f91fd007a39241328537039237aa03fc00719cd015e0088057002205141ed82f707ba0ed42318537020207fc1ac85e500fe120a02bc007074e11ec02b83a280ff042413040578a6e040400380570efa0d7a02bc5e504e50156227861f00fd006e947804c8023006c244801b0022038402a80ed251e3a84031809f020a4a3c2f8844d08d6185c02b82a3062d04162f884af251e3fac09e8537020904f66e283d71be9041609e84eb231503b69478d6280ab0044076810500aa3162082c01101c203b40318055046200bc14a40eda3b230b2075c61b0aa50386008801b01c217c4257800701fa00bc76d87491f4a41fc6c040e1800e360485c8c7680ab04f401493e28023006c02a801101c1015e2188fa880233bb42f88665251e11ac0318087013e004427b916909763e5430b82a2802300449478e0080233bb42f88665251e1134031808709fe10e4213905100ae00442f884af02ae14dc776856d00ca49b41b887450e9610d47298f51031237dc6e38b99173a396c07e8ec7065a06f2070c0550036001c0268e0480ab0154244801a80ab01540bb801a80ab006c012800701fa10ac02a8113014e05b463b8deb03b6053c021908d10ce0d1c171903e814f001c71b4055889a001c1568dea804b001c70b8c768037006c02a8025071e0f7202bc42300ae11bc20b92a509424372012c01b002307a40ab853701fa3b6c25b90670e963d4474081bd036e00448698515064e0b940c587b080370e4c02a8063004a00e40178007085e))) (q (q (ReplayFast.packedGroup 6 0x1fe24d849f019901ce34384f1218d019e0b783ac8033058417f400382ca00061ee80010006088400c8f2d001e159c2f280df09050066000800300320004001822127fa003c46d8567090613043588067067a0d7c24e84a706760d7407f84b707ea012417883e880cf13ac25b873e803306a40bd40038002000c0398067001e0064014914b0e9221e4091852f063101ce20e852f08f5019e238805d0002019c29b815700fa03f4039406780ce000203ed3fd0a5e0e9a039d14b0e963d44065406780060f4a00cd3fd074e004c177400f93261172005c3d3075a08e417b40058a6e397a001d3fd0006002c8f5819107b60ed4409815d096e00a406b8005012213943a4819300ce4fc2005c3db27fa0ed4276800b05ee075c3ae867f0759002e72081810015000e00191eb07b64ff41da881309ea120c157802901221d343a287491d961cc43ed8fa5075a0bdc25b88d906961ac43ca800d0ba647cc264825a801713b40eb85b106b1000e24193fd0006111403e841a8007000c409814b06b1000e9fe916704ea000c039833c800700a4001400585ee0fd4083400382920d62000c3dd07260004001807f000a002c0b48f5680170eb4000800300fe0f4c00286030072045429b806506b612dc0a980fd0036002c13e801903da021c28a850f0d4a10d400780d50eca3b8441682bd24d64c1c1e780a6801f09f430182ed001e1dfc0de83bf05ca1ebc3e18eab069a1b3412e882f2641021e40688090346003a00cc27d0c0600cc93180870f323a143d38fa5103a0af406a81ef0b9d002e1e9802f1ed61d343a487311f4a0064737400580fe01e41e98537000a11ec085835e800b01fc1e9803902a612dc07e80050836002c83382ed0149001607e84b7007214dc275931b231a20240d1800480ff0f4c08980fd01d1001629b814100fe106c275827d08fa11e4301808b001e108c475880d1aa215fc748851126363a1440192870bba1a94737927f03c2001203fc41b09d6180c03f81ed084605c493140a78c060afc8c385e0814b023c007874c8017410c1ae40038726000c24183d30a6e002c24180fd0782056429b811b1015002e23d847f16dd000e24184b100060dd429b86b101d9000e24180030a6e0faa001c00b08b900061ee80030002236c1ed408b88360b6427583f508c2003c3df407f883607b416c84eb07ea11849b3400f84fa180c7658ee10e62398c15e8e6f0ada0eda000c001076a003c1c940679f4a02e41a5400f875a3c643a48fa50e9a1cc425b815d00cd000e001800f07b9019e7af834a801f120c033800f07ee11ec796835f043a02d44db400f8906019c000807f038a04bc79680ff096e00ac198821d09d60b04230800e80ff120c3588b6f10463a0403f84451e5a12dc0af808a80ff120c5b788211f4a2074742807e80cf0eb41c984830017058435886031df5000e24180010006029403383a703ce11ec0158f2d0d62057c005835e814b07941f140678906019c0e28223025e3cb4016815f0d62002c19840678002079424181ed088a2dbc07f84b710423e9424a40038906000404484f50006029405d81e6800700bc1f682b703e6000c048822d01fe1d343a4878b10f23e940338068814b022427a802f09060004048874d1d962dbc05d8222810f1d7c73f8c4080ff12dc737800d083101f605e907d0339013e0b491de80871a9c3c9401b8a7a013a008c4830c5e0fbc09b890a800f006c0218087002201f401e8f850402001a03ec455007a442c8f48579217e0ca2021c1330035001e021807d000e389c05184291b01010e03e80a68037049c03f80a501b600a4021848900fa001c07f801b1e321d2443c8069045a37aa00dc07d0035036e215844d0022189494e92b700fa001c71b83b31c4d0296052807d01b501fe03e807e824f001c03e847b014a3c6c1d340a5810e029403e8989000e339c03e80071c0a211471340a5810e004403e8080810f029403ec17700f9002e25b800a80fb04f4043813f028a04f4043804300fa1c5424183dd072605e45a6812682f317f4306805e82d71b7c0fe4145826601f209fc23f25460e4a09ec07d00220abc4bd88d51b42098c0a283dd047e0d645b082f6826f1aa435883de810f004404383b482672354008412d889a3d4a076c15d096e0bec730409f8c664eca04ace610d4e14d43d140878ae6000203ec09f010e01f404a80ed008604b424481331e321d143a48e5310f204dc72d8f610ce104de7b08dd682670044096861708d610ac22d8df707663802096c00705ee0e4c233845f08c63c64786812d0e9a1d143a4810301f20a0c13f8ecb0fb621e41839179041a1ee4159858481db00440bb80ec825f000414540ed80020ed204ac07d010e00440728095063e0ffc7f6856d07260ed41ee8f190e9a3b2c80f81fd07a903964c48000812b163c16d408782ee01f478d80110ae60ed203ec17707b5015e89e825e802300440038dbb02ee00441e94025810e13dc2254011804a004404a807d00ae029a012c025014501f609780e501da01f2082c0fd112503b60088095004a039490d80a307820abc003809f033e041445b86e30b150396076809501ca001c8ec8c7681db025403f40e5825e009404a8011000e028c67381511312410471340a980ae028a012c0a9004a001c04a80fd01ca027c0cf810516d6) (ReplayFast.packedGroup 6 0x298c04e8189027202f446791350af604342578163069601240ec875d07ea1c9a02bc04b00ae034c0278077022e041c46a813f01f600f43ba848305e207a417a8113111d01de02580a480af180c027804b0362041a025c42b21de019c08c804a806700cc11680fb21ce3f3a025c04d009606a402b84ff00ee028c02b808300cd01de2f2817a80cf122408d404b809600f47c2806709120492033c04f009600f47c2815f00ce505c195814a80cf012c01e8f8500ae050435880768097015c033808f09fe01e402588db014501e60bd814a8097015c0a686b109d600f4215831300f224cc2b685fd095e4f4c025408f832a353c8fe809b030a067c041c6b1007a01de06c868e80cf015c24480670c0601dc0518b6f10421e1c7d28451009e020c0c9803d045a1aaa041c057028e063a03cc42b0ead01de0c28165029a13ac21589cc80cf1224301804f11b6057c092803d062608b4016856d20e9015e033804f00ae12240b040578112039c02b848900ce05bc21581010c0606a40278113031a25cc2a186210241019e02b804f02660cac026405794520e74027808901ce06a408991fd048600dc08f817102020bc42158960809f175c0658057019601dc85b804f0c06032c21680670275015e18e80a0809f06a406591df168e015c032842d126625f402780370a4212ec0ba839d092e131403b86210b5249bc104892e809f032c216804f12fa15b403c404f8352032c070842d02de14dc3b380a3009e035c0ca40799cc6207474292630235019e06591df0272114404488db0bda039c05186b10eae13ac0bc4057a44e032a025cdab0a19006e1da80cb010a03b400d804b08e6223402b806707fa0092033c14f01da12bc017808f0e9a1d243a587311f4a3d4407e80cd001a019c0c080c7036d019e0658f631ef9015e0d4808901be03b4257808f0e923e9407e802f20fe0d62012c28f08a61714012404b876a000c0258067003603f40a7802f01da12bc048874d0e921cc47d280cd0172003402b4067876a032c9fe801b011203b425781a901be019c1da81a90036022406f80828097006c1da81390096120c001816d00f2020e07e802f01da12bc048874d0e921cc47d2907f019a3d7c1af407981964ff407684af00cf0cc407e802f0ec241fa00dc3b50096120c00d800309020f6a00dc3b501da12bc06593fd0352019c0dc81c501fa0c541f18153003605ac209406780f2032a029c0670725012e1da804b00a608fa03ed2790575014e1ad80cb27fa01440d6404b86b606a40f4804b076a000c06580ed27fa014423983f310663a5413588c312f63e740ac817f06c9012e0d48053019603b49fe807d2436036c01a84570a4a0264025835b03d203b441980cb0dda0d5493a910c80fb032c9fe835b03d209a41ad81e90105014e02981db00fa11140aa908d0382138a03ec05306b607a413581a902260bd414d405383b601f419e84e300a501f627b810703d20d6c0d480fd02260aa40a882f10066111403e8271012211cc4a6874d05fa0c0c4198731021618cc8f68f58838307a41ad81a901fa044c154833682b305540ac83e2800f1e5427587188007001c00141b5800e48aa0d5c0071631069e0038b1a834b001c61041a3800e2c720d0c0070525067e0038cf2832b001c6784193800e303a0c5c00719e906260038360830b001c6774179800e33e20b8c0071a5905be0038d1082cb001c6894161800e304a0afc0071821052e0038d008293001c6464145800e35220a0c0071a0504fe00381aa827b001c69b413b800e342a099c007183d04be0038d428257001c6a54129800e3482093c007025504960038cfe8243001c68f411f800e346208dc0071a35045e0038124822b001c58f410d800e047a083c007022d034e00380d281db001c07680cb111a00e4028800308e610bc2018407087e2a4c083807a8217042c4a98a2309ba287a085c10b12a2135c510410b89a2133c4ab41078b5a4672076c03908a642d2074c6bb25ae068206fc0df0286107206fc13b0286106a06dc45720d5035e29b80fd006612dc16640a5800e13fc05240cb800e059205dc037074502d61af8013067500168a5874b1ea20012045c3d30a5e0eb2040c60300ef070c026c0071a4d00de003803700ee013469281c307d9013603b85d7000e4ff40928081009901de003803718ae307431882b6806f001c2eb808b000602ec02880b5006e0abc2eb846d2452230c86582a5010a014423688c324520c84186821f043201dc0869085089a0654320864509564f0205dc007024a0abc2eb82a704fa0e9205ac0070c060abc2eb80b5024a02ec15383a1244e477c13e8d0904d60e1447288df0c420f246a340b580a202d4236843100723bb422692d300f502ee00381251a32322c8aa874d1d96103a05ac007014b175c001408b8c06001c15b80a51812114460e846d055e175c01e8ff312f6022c21583130f4e45ec24985a9016a148c31080bb18ea09d47c981c1235649bc394408b81160ada05dc007057e307402e8c6708c2029460482b7002a460c7248451017612243648c488177001c60e82b708da10ac18984930b52188448286e718e902d60038c1d056e11b40528c090162390c042803d09123fcc215848b062604a409040a5814a31241f89154814b122415b408b9cfe498c043c4891891)) (q (ReplayFast.packedGroup 6 0xc6c0cc865480f300142c4865480eb001403e8013127e1042033c2d705aa08dc1384055838e4e644d5404d800a01640cc80b0809718c4002404783860012022ce4122ce060413a89c080330214002c019025e00140bb80ca807715b42fa4005828a00ec0a48005008a032c4c48eed0ada10b476785ff0c0600cc026938b01550116065813902ba477c0a440198032032c21592d0806301241444019819600c44c480370032044c07f8529019500c600c813b006200dc0a2813d009200ec825814880630514018803b029100c60a2801901963bb42b6813b029e01540408ece8033051400c806701950066022801901961524227803108d2107c247915700320114018804d01ca00dc0d4807501fe039401b822d0976032c2a4844f083e11a4247808900963a6426380470b4629ba025c41f08d2105c20a80150149011e03c8948806306a403a80310252011c25780cb0a92113c301808d1dfe1d343a486a31d963e949718e630316050c2b680bd1dda0d2c01b4047819610ac2a4844f154a46bc0a1856d215d0116065842b028a06a403a840b019615240d38115091201142f88eed00723da494e81af1de64a642d4830b013a25bc18088d90396028a022d427006d0066065862501b2032a002c1a3000a13fc0338002800b0514025814903c601fc01b804b029200a404d91490e9a3b2c0d580471cea15bc0d5809b005245243a58e810e9221e40ab8537000a3f447f4829700322a441cd8229045e011427480e2808f00dc025814900fe026c14b81490052026c8a4874910f2029c11480471eb5029e0a4809b02ae021c1cd8004810f00a48a4874b1ea21d2443c874d0f16055c043809100d208bc1e587d50fa61eec29b81b701ba029c35284e92061029e8a487452042055c05384b523c5029e21b84e70e4e07740f5881f0d5a1e4a04dc0cb025604ec583804c81230024048822f064e07c2048c6e50795021e19780f71d2501fe0a2804b029200dc0148f190c063bf477f874d0e921ab435286a71d963b843c588791f4a173c048807f04b24984116856f057a0a140d1808703e2002403481011e321d34770860324c208b43a48879005201a419782bd050a1e2c12c80911dfe1a9c77e83cd0faa03e43dd40878052026c0ab8087103e12cc05f8fce81370c9c1e687d50fa2068c3dd91d5202101fe0a286030096052401b8f190e9a3b2c2e7873100fe1574737407f828a180c0258149006e3c643a68ecb0b9e00a477f86ad066601fa048c28104560af203fc1450c06012c0a480371e321d3476585cf105a3b840148eff10be205c13e807e810f0f1c39680f724b901fe30180a7057e0af4230937c809700ec0a240378266037c96d80df009601fc01783b5010e036c01b8c5680ff037c730874d005e0ed403f8489189501fe06d8c59006f0ed422680370bea15b4215840080e74b5c0b686bd137a030c85686c2809701cc06f83b501b6012c62c8c7700fe3c7461e811301a603f4445815b04dd01fe06d8c5900e631dc30180df076a113c01b8143208601fc7674073876a01cc7928c3c80ff15b47d88c4a80e703d403980df005e053c048874b1ea23f3463c4073876a11b49c14037876a10ac01b809b01be13fc07a80e7095e04cc63b808f0c0600bc61e814f01fa3b6c77f8ecf0e8a1d243a586510ada19fc7d28f51285201fc81c80d523de312c1788072813731a41da846901ce036c099805d083e473425084c701de02da01bc04b1816039c04d803702ae30f40a18139076a036c082929708da0a7c0c8801d00b6497a04dc10701ea026c24483b4820f039c63b4105809605740a440f581b63162076c311064209549ef40e782ee0ed2070c60d2605037e0258c0a81b70ed4318813281b310ac94e40d3861231e2054c17d03360ec47c9404b80960ed431880a918b1012e0658177009502a61da848901ea036463880d3015230f2069cc3d0036114406992531895036661e801b08a20abc08980d908d609244fb82eb24a6260c93782090209036661e801b009610ac06c40d3855e07a40d980d281b3115c46a838d187a45ec00d40d3876a10ac06980371f2e0ed2069c1bb187a034c7f9816901ae30b2069c1e9055e4af2066c4af028602f41a540a181420f8a064c6570d7d0286a1382ca81070ea41bc817c8067034c6f680cd18f200ac09583d5014236f407d86311c0e08b40198e29009201a439d8a0701063b6c6744083885625f404185ad255500ce09583d50c62381c21580a11b7a034c6f680cd18f200cc3748ce8806708b407d802b029e501c3a687490f1621e47d280690066002425781f50ada47d2050c12b07aa02843188e068143032471483d50256034c6f680cd18f208b439e873b140e10ac0478e391e32028467440c987aa033463c8f41019238e2069c48907a903361ea81c302550326095805d07aa0a7c7208d83030208d2052c599062502861ea812b1c520fd47968d8309d606743ae87bd08c205dc71d409d88da04aa025c04b0349026e8218c4a81330fcc3e5408f88da095a041c46d22f9001e1a4800680f31224136407780ca044a036c4db06e9015e186806c809f0ee434d4037806e31ca01dc04b0076034c3018057024e022438a848300ee045c26680e7261a03240c4403b8096175c001804b00ae049c131804f020e00ac01d845724ce) (q (ReplayFast.packedGroup 6 0x14000842b000e11b422684930b3223ac2d48489008e16b40bb8037002a327464f8ca3195600b4116804913d2008440e88210fb621e497484d700dd00860008047006e005464f800702ee4304655401580320014003844d08da00542158579047639e404785a90026081c37f8032802b005401480070ada3c6426f874d091200842fa8d90804300142158489242a0084a138d888043001c00a8f190e9a00a401d4015802a00046cc4015800a0004226846d0856122411d8491011e381c2988e0100021a9c3d68dc6800f0014236844d0856168424986210626005472181770042001400088c31f42001a010c0050002015c3cf401d80020792009c019000a1c740278f92800f001c2df400b800209b2003c8c31e0100060028001003a4ff401b804b06b2002c0018453000e1d240098fa5047e033489a4013800a012c0ed800100160eb400e835927fa00dc014874d0e8a1cc49e7901d04ea459c17b83f5009219fc08e87268017012c00582f7001f3b94002400b800a00049fe8037003a00c2003c005003a00049fe8131006d0006025800100160f6c0038021000a00748b58483001e07dc1ae8151004a01140094025800a00741ae83490c3a3dfc10981810d520f1402a400f8c3245ac0078482804300740bd400780020f6c2fe801d06b23fcc46d88d50272120c00383dc8017159c1ed4001800a0f6c00582af00c600f478f84d50001004e00281e700260b7a005c00500ea0abc031801d0042002c14e8f7f1f4e02cc0128059064643d41dd82d70886167c2d3897c8043001400e924100ba001401e802080bb25d4000400f80ba0014030800f27fa00dc0ed834904be1e647d2884880c3001400e80b480bb0884002405586e61f1c7278e8504be4f2c0ed835c804b0c3c84b4023848e001200ec005055e012c031801d09aa000c002801d0322086c93492ef26c602bc0b3843b002e008c0608299004a0154122938d226a15ec0b184d327aa0df40e64055800a00740258f2d07b6001400e91eb26c602e4977834700964ff401b802905ee0fd40248233047d0096002801d015e4d8c00b819102ce0b1c0e680c103a64ff40878311055e018c061926908764bbc02a8005015e0b0c16293630046005c0c88167058e073406093fd021e0ce4101834501e60094977876306d1015628f8697134e102200ec00500aa0074025800a803b00148e28005003a009402585571c82066426390330c66190402e86c102da033a02ec0250096155c229852680ab0014012829d0c32015402e858f1ee21384746844280ab001400c82af0096018c14e8619073e11cc03e801d09ee00949fe806100ce110c2fc8591087e01cc03f80550b12132c2ab807902260f642f184d880ff00140398619053a009400e84f700c2019c02587ed00f3155c339803280e7001430c829d08e6009400e84f700c2019c2fc85c7087e110c1cf82af00c6195c2d28f950d82030c0b6850106820e0416840678ec618ec02a4061800a186414e8025003a012c1cf8557000a006423984f7055e018c3674055a5ee001200ec00500960004002801d00aa012c01285450aaa0abc0318473053a18641cf807d05d2018422185f90b2210fc033830b07b20cd4317848302fa18f2033c025055e018c19183d102fe0b9a030c005055e018c14e8619073e00947c3806107b2001414e8619073e0b4c1798270803b001400c8055004a0abc025806300ce11cc14e8619073e3e9c4e480b300fa1bdc174801d002a0994903936b090601cc3b1869b012604d2039c00508e615142aa85f9087e025c041863c80cf0014025800080c3001434c82af00c611cc45e86d50b2201e202ac005009600942a28555055e018c9fe80030bae11cc14e8619073e01f4033905700c201cc365805480e70014012804b00060a7430c806700c24ff42aa8545055e018c1cf847300fa415c03985d7006e040407c8459088e0d9c1b686a7147629440da820f042a27cc2d28a7680ab26044af896b12c601544c24061800a11cc064869100c101561cc836b0df60152039c037064a040c088896b064e258a033c005055e012c03180030c320a741cf847300fa00942a2855527fa019c1c38673013e456434884c723961afc33084d880cf009401940618b8e17e202ac3f9106220dc3d087d703420c1415a404d818e0f4a012c005055e012c03180250006187414e839f08e601f47d38f7f00fe066c1274025a162012c030805500c2012c1e98019000a11cc27b91690b8a114c9fe80610096044c15780630c3a0a741cf802500fa15c40268531006e03f403380810996091c03989bd04e2120c25c8f9523ba1ae43a589591ea206f41de836b05a248644a64081800a01747b882a1030203a424184b9036e26348ee4067800a012c2b883da80ab022c002404d800a0204030804b010a05b4033808908e20134002808908e20174461829122ce49e4157806300a90226005800480cf0014157806308e60a7430e80b3009a0e7c7c9897f0336019a042c005055e018c04281990336022414e861d1f4e0e7c127807e81130014042819b03320abc031808908e249e48b3829100ab25fc311805481130014025806100150216002806100963904361801d1f4e002a030c005009606441f38f7f0002059c0304081a2d6034203fc00500b64f5a03ec005061e) (ReplayFast.packedGroup 6 0x7000a0004001808100650006003800500160f84242800f000200d405d80790072011c00b4001800a002c000806b00121b7c469800d0095003e002800b0026002436f836700360f2407d88cb00a6222a004c00100120f6c008802100524dcc007401187b60574007c00507b9003600780a08017000404a83da8013000401a80390012002a002c007001a001403b80ff11160014000800d01fe01dc27f8011001607a4018835b07160e141bf83891136224c448888f0ca61a24172873510b21acc36f86fd0aae225a008c00d000a000407f807700222214038873b140e00540028f1908390046006800500ee03fc00088850022006420e94271a9a1da200cc005001a000403b80ff110a00560a783da8023004c11681ed029e01b2006c00d08a644d400e8005000e00641fe8011001a00fc25d80150a42059c0218067006e0314378805a802b001c00c80150022007c2a5851f0096017c94680430f3e1c0200fc4bb003a0014003801907fa0044006803f0086019c01b801f018a016c037802503a1007e01381ce803b114c0069135002200ec02a80510032001403e8043006e075429081cc8033001c006847707fa008a008c06111aa001c006801308ee0ff401180071026001401580ff07b600440248ec08023001400383191e321d34765882d0e620062006c007000a004c224800501fe001c46a8013001a007c02783db284e01cc18c400d800a03fc0158007002a23540098063001a3c640a187491d0e21e413a80690082015a006c00707b5001601a84530072101400b85ad007200344b38007000a00540058a18801b00040038065005e0234000800700ca006c017803508a6004c3a68039080a259c2b685f503ed00260228016800b00b43c04001800e0004002801d07a500160008007000a000c46a83d2800b0004003800511aa0fec4bb8022800b001c00a8455000200141b3804d03060032002c04f08aa001c46d8da105d60014241807f001200540098edd026e153c5228a7b09520f0c89a8a51013206fc02c4009800e0202000c00700220204003801b02020004003801b0026002403983ac801b494c2414009875a006c113803d0026180c00485e70e761d043af8e7f1dc239bc704800d03b2120c1338713040604e42af4009802600247378e850f4a38242418a6300050006003805d00ea1cec73f800080eb01c400d40738c0609f401582bd0f4e1ea473f88791d4a39ba02ec01b0892004a029c07300a5004600381a91fe625ec03a801104ce05a403a801300ba0f241ef821301ae0d4202ec1a912f63fcc02e801b035201dc49d4075835225ec7f9805d003605d424180770202004c1e0889280cb006c20e4053867e4242021c30d0616010a01bc065021d005e00b8036808f094c01b4045849600da01cc42f006d00d601c8036805b00d401b4019a4c6077a008c075002100160028018804318340094017805a01ea00ac3ab00270114003c047006e001c2b68015002e004c0808ef10912137c010800f1bd500860238037000e15b400a80170042004c0808ef1213e12246eb400581520012000c00100a501b6000806c810300040b5401980322a0203fc01902110046000801080fb00049ad405f8002017a03ccb21000901d6000818680e700043f0406f8032444a035c00122dd019e00090ca80c749a40024061a2ce001202ec00124dd016e00c821e80b320f400240579d1e001202ac05b0009014602c8004809f11cc002404b800218a2022c0010725010e00082a4807702b40024031800209ba016c0510009009e0c88004804b065c002401f88e2001200ac027085600940108013008e00dc0808017045a13fc00a80070af206a408984bf09461294206924b02a632643bd894f003e24f2013c42b0026011c01b8101004206a40898172804b00542448cb88043001400b8015091210ac00981a9008e00dc2368021004a32dc0808f9b022603ac65e40258042005467180050026005c0238037045a001c2b6801502020094070842b08da3e6c6744025805a1e9c3d48785256900860028017091210ac0098047006e001c2b68f190e921d2c43c8f51004248540129199020200a477881231bb6053c2b04025805209e40918dd48043001400b8047006e3c643a58f51000e15b426f84890856004c23680ff1de2379c0a78f9b0ac237ba00bc001000a005400384890856004c023846d002e381c7cd8fb90a623804000803701fe01ac0108fb5005245243a58f51036e0e6c2b6868d000200a48a4874910f21d343c58dc717322e740488087045207e2010c0011989005e00b80210dbe00540038013035215b40128553025900960008cc71c06055c02140178002008470280050002006421586df1736005400385790aea122400981a9008e15b4226846d0c2e485407687ab051e112c2018f9504da005c0138cc5011a12b43a684cb1d960c3c18d87e10ba61a0c34d86a30bd500860008015198a17fc003856d01e2004a00ac00500323fcc215800708da11348bd8579126614840bb84208027008400984890039004e00c800508da1134010842b22f6153400980071cf216a40478047006e005424485790b5a081c0128001197208b4662402593d227b44f586e1006500860028019089a10ac8bd846d02ee001c2bc8575004224cc1c683628043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31517 : (runProg 6 (evenMask 217) (s31517,get4 s31517 0) p31517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h47 h54 h72 h74 h85 h98 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R Z5436 u22 22),Z926,Z926⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6719,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u54 Z2862 54),(R (R Z7673 u47 47) u111 111),(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R Z193 u72 72),Z4714,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1155,Z5851,Z1155,Z1155⟩,⟨(R (R Z2036 u8 8) u36 36),Z6887,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1357 u74 74),Z6109,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2330,Z7070,Z2330,Z2330⟩,Z3282⟩,⟨⟨Z724,Z5038,Z724,Z724⟩,⟨Z1535,Z6378,Z1535,Z1535⟩,⟨Z2606,(R (R Z7390 u47 47) u111 111),Z2606,Z2606⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),(R Z5478 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6746,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2902 116),(R (R Z7782 u47 47) u111 111),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z317,(R (R (R Z4753 u8 8) u22 22) u72 72),Z317,Z317⟩,⟨Z1194,Z5985,Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z6935,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z640 u5 5),(R (R Z4886 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1391 91),Z6161,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,Z7109,Z2368,Z2368⟩,Z3314⟩,⟨⟨(R Z773 u111 111),Z5113,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1566 27),Z6485,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2678 116),(R (R Z7439 u47 47) u111 111),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨Z1026,Z5606,Z1026,Z1026⟩,⟨(R u101 Z1895 101),Z6792,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6029,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u44 Z2172 44),Z6974,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R Z3206 u118 118)⟩,⟨⟨Z675,Z4919,Z675,Z675⟩,⟨(R u91 Z1427 91),Z6270,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2453 44),Z7150,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3357⟩,⟨⟨Z807,(R Z5326 u22 22),Z807,Z807⟩,⟨Z1620,Z6572,Z1620,Z1620⟩,⟨(R u116 Z2698 116),Z7503,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,(R Z5761 u36 36),Z1132,Z1132⟩,⟨(R u37 Z1970 37),(R (R Z6834 u47 47) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6068,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7015,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3265⟩,⟨⟨Z691,(R Z4981 u36 36),Z691,Z691⟩,⟨Z1504,Z6326,Z1504,Z1504⟩,⟨(R u121 Z2519 121),Z7337,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3415⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5366,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1649,(R (R Z6609 u47 47) u111 111),Z1649,Z1649⟩,⟨(R Z2830 u53 53),Z7544,(R Z2830 u53 53),(R Z2830 u53 53)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3745,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,(R (R Z5454 u22 22) u36 36),Z933,Z933⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6725,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2869,Z7697,Z2869,Z2869⟩⟩,⟨⟨Z247,(R (R Z4735 u8 8) u72 72),Z247,Z247⟩,⟨(R u21 Z1161 21),Z5879,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2049,Z6893,Z2049,Z2049⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z612 u74 74),(R (R Z4856 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1378 91),Z6121,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2339,Z7076,Z2339,Z2339⟩,Z3295⟩,⟨⟨Z729,Z5075,Z729,Z729⟩,⟨Z1543,Z6393,Z1543,Z1543⟩,⟨(R Z2619 u52 52),Z7402,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R Z5492 u22 22),Z992,Z992⟩,⟨(R u116 Z1854 116),Z6771,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2909 u118 118),(R (R Z7790 u47 47) u111 111),(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4757 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z5997,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2106 121),(R (R Z6941 u47 47) u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u54 Z3173 54)⟩,⟨⟨Z645,(R (R Z4898 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1396 27),Z6234,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2377,Z7116,Z2377,Z2377⟩,Z3319⟩,⟨⟨Z777,Z5144,Z777,Z777⟩,⟨(R u91 Z1580 91),Z6498,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2684 116),Z7459,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1030 116),(R Z5710 u36 36),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1902 101),Z6800,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 Z475 10),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1238,Z6042,Z1238,Z1238⟩,⟨(R Z2220 u108 108),Z6983,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3211⟩,⟨⟨Z679,(R Z4937 u22 22),Z679,Z679⟩,⟨(R u21 Z1455 21),Z6286,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2476,(R (R Z7165 u47 47) u111 111),Z2476,Z2476⟩,Z3375⟩,⟨⟨Z819,Z5338,Z819,Z819⟩,⟨Z1626,(R (R Z6582 u47 47) u111 111),Z1626,Z1626⟩,⟨(R (R Z2748 u85 85) u118 118),Z7510,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩,Z3599⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4054,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1142 u85 85),(R Z5772 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1985 101),(R (R Z6851 u47 47) u111 111),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4824 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6072,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2284 37),(R (R Z7030 u47 47) u111 111),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3269⟩,⟨⟨Z705,Z4989,Z705,Z705⟩,⟨Z1512,(R (R Z6331 u47 47) u111 111),Z1512,Z1512⟩,⟨(R u121 Z2532 121),Z7347,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3441⟩,⟨⟨Z883,(R Z5379 u36 36),Z883,Z883⟩,⟨Z1653,Z6621,Z1653,Z1653⟩,⟨Z2845,Z7556,Z2845,Z2845⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z945 27),(R Z5463 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1788 u36 36),Z6733,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2879,(R (R Z7707 u47 47) u111 111),Z2879,Z2879⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4739 u8 8) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1168,Z5965,Z1168,Z1168⟩,⟨(R Z2059 u72 72),Z6900,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1382 91),Z6134,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2353 u38 38),Z7083,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3304⟩,⟨⟨Z752,Z5085,Z752,Z752⟩,⟨Z1549,Z6460,Z1549,Z1549⟩,⟨(R u116 Z2627 116),Z7409,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u52 52),(R Z5508 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1863 116),Z6779,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2932 121),Z7807,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1206,Z6006,Z1206,Z1206⟩,⟨(R u44 Z2118 44),Z6948,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u54 Z3178 54)⟩,⟨⟨Z666,(R (R Z4902 u8 8) u72 72),Z666,Z666⟩,⟨(R u27 Z1401 27),Z6248,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,Z7126,Z2435,Z2435⟩,Z3326⟩,⟨⟨Z793,Z5187,Z793,Z793⟩,⟨(R u91 Z1590 91),Z6512,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2688 116),Z7466,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1034 116),Z5736,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1935 101),Z6818,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u10 Z483 10),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1249,Z6048,Z1249,Z1249⟩,⟨(R u44 Z2227 44),Z7001,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3239⟩,⟨⟨(R u10 Z683 10),(R Z4957 u22 22),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1477,Z6306,Z1477,Z1477⟩,⟨(R (R Z2483 u108 108) u111 111),Z7306,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3382⟩,⟨⟨Z826,Z5349,Z826,Z826⟩,⟨Z1634,Z6596,Z1634,Z1634⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z7520,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4226,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5793,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z1997 101),(R (R Z6869 u47 47) u111 111),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u10 Z1324 10),(R (R Z6084 u47 47) u111 111),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2299 u47 47),Z7056,(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3273⟩,⟨⟨Z712,(R Z5014 u36 36),Z712,Z712⟩,⟨(R Z1521 u22 22),Z6353,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u54 Z2559 54),(R (R Z7365 u47 47) u111 111),(R u54 Z2559 54),(R u54 Z2559 54)⟩,Z3447⟩,⟨⟨(R Z904 u22 22),Z5400,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1657,(R (R Z6654 u47 47) u111 111),Z1657,Z1657⟩,⟨Z2852,(R (R Z7638 u47 47) u111 111),Z2852,Z2852⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),(R (R Z5469 u22 22) u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1814 u97 97),Z6739,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 Z2892 116),(R (R Z7726 u47 47) u111 111),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4747 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1182,Z5976,Z1182,Z1182⟩,⟨(R Z2063 u72 72),(R (R Z6927 u47 47) u111 111),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 Z3142 121)⟩,⟨⟨Z631,(R (R (R Z4865 u8 8) u36 36) u72 72),Z631,Z631⟩,⟨(R u91 Z1387 91),(R (R Z6149 u47 47) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2359,Z7089,Z2359,Z2359⟩,Z3309⟩,⟨⟨Z761,(R Z5091 u22 22),Z761,Z761⟩,⟨(R u27 Z1558 27),(R (R Z6473 u47 47) u111 111),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2674 116),(R (R Z7429 u47 47) u111 111),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3521⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3835,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u116 Z1019 116),Z5568,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6785,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u121 Z2936 121),(R (R Z7836 u47 47) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,(R (R (R Z4784 u8 8) u22 22) u72 72),Z406,Z406⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z6012 u47 47) u111 111),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u44 (R u10 Z2133 10) 44),(R (R Z6954 u47 47) u111 111),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,Z3196⟩,⟨⟨Z671,Z4908,Z671,Z671⟩,⟨(R u91 Z1423 91),Z6260,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2449,Z7143,Z2449,Z2449⟩,Z3351⟩,⟨⟨Z800,(R Z5315 u22 22),Z800,Z800⟩,⟨(R u91 Z1597 91),Z6526,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2694 116),Z7478,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5749,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1958,(R (R Z6824 u47 47) u111 111),Z1958,Z1958⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1253 u72 72),Z6056,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2235 44),Z7008,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3260 u111 111)⟩,⟨⟨Z687,(R Z4964 u22 22),Z687,Z687⟩,⟨(R Z1498 u85 85),Z6318,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2487 u108 108),Z7318,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3388⟩,⟨⟨Z830,Z5356,Z830,Z830⟩,⟨Z1643,Z6605,Z1643,Z1643⟩,⟨Z2813,Z7537,Z2813,Z2813⟩,Z3620⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4538,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1150 21),Z5847,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6877 u47 47) u111 111),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z4838 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1351,Z6096,Z1351,Z1351⟩,⟨(R u101 Z2320 101),(R (R Z7063 u47 47) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3278⟩,⟨⟨(R Z719 u74 74),Z5022,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1529,Z6369,Z1529,Z1529⟩,⟨(R u116 (R u98 Z2581 98) 116),(R (R Z7372 u47 47) u111 111),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3470⟩,⟨⟨(R Z909 u22 22),Z5417,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6713,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2856,Z7658,Z2856,Z2856⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,(R Z5441 u22 22),Z930,Z930⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6720,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u54 Z2863 54),Z7676,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4722,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1156,Z5869,Z1156,Z1156⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6889,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u44 Z585 44),(R (R Z4850 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1358 u74 74),Z6110,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2332,Z7071,Z2332,Z2332⟩,Z3283⟩,⟨⟨Z725,Z5039,Z725,Z725⟩,⟨Z1536,Z6380,Z1536,Z1536⟩,⟨Z2613,(R (R Z7391 u47 47) u111 111),Z2613,Z2613⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),(R Z5485 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1848 98),Z6765,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 Z2903 116),Z7785,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z320,(R (R Z4754 u8 8) u72 72),Z320,Z320⟩,⟨(R Z1195 u85 85),Z5986,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2096 121),Z6937,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3158⟩,⟨⟨(R Z642 u5 5),(R (R Z4887 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1393 91),Z6162,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2371,Z7110,Z2371,Z2371⟩,Z3315⟩,⟨⟨(R Z774 u111 111),Z5116,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u27 Z1570 27),Z6486,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2680 116),Z7453,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,Z5647,Z1027,Z1027⟩,⟨(R u101 Z1896 101),Z6794,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4795 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1231,Z6030,Z1231,Z1231⟩,⟨(R u44 Z2179 44),Z6976,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u10 Z676 10),(R Z4922 u22 22),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1428 91),(R (R Z6274 u47 47) u111 111),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2454 44),(R (R Z7158 u47 47) u111 111),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3359⟩,⟨⟨Z810,Z5327,Z810,Z810⟩,⟨Z1621,Z6577,Z1621,Z1621⟩,⟨(R u116 Z2699 116),Z7504,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3589⟩⟩,⟨⟨⟨Z139,(R (R Z3982 u8 8) u72 72),Z139,Z139⟩,⟨Z1133,(R Z5765 u36 36),Z1133,Z1133⟩,⟨(R u37 Z1971 37),Z6837,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4819 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6069,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7022 u47 47) u111 111),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3266⟩,⟨⟨Z699,Z4984,Z699,Z699⟩,⟨Z1506,Z6327,Z1506,Z1506⟩,⟨(R u121 Z2523 121),(R (R Z7338 u47 47) u111 111),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3417⟩,⟨⟨(R u65 Z859 65),Z5370,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1650,(R (R Z6610 u47 47) u111 111),Z1650,Z1650⟩,⟨Z2836,Z7545,Z2836,Z2836⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3746,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,(R Z5460 u22 22),Z934,Z934⟩,⟨Z1765,(R (R Z6726 u47 47) u111 111),Z1765,Z1765⟩,⟨(R u54 Z2873 54),Z7699,(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z4736 u8 8) u22 22) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1163 21),Z5954,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2051,Z6895,Z2051,Z2051⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4857 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1379 91),Z6122,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,(R (R Z7077 u47 47) u111 111),Z2345,Z2345⟩,Z3299⟩,⟨⟨Z732,Z5076,Z732,Z732⟩,⟨Z1546,Z6394,Z1546,Z1546⟩,⟨(R u116 Z2621 116),Z7403,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3823,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z995,(R Z5504 u22 22),Z995,Z995⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6773,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u57 Z2929 57),Z7796,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z326 u5 5),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1199,Z5998,Z1199,Z1199⟩,⟨(R u121 Z2109 121),Z6944,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3174⟩,⟨⟨Z647,(R (R Z4899 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1398 27),Z6238,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2378,Z7119,Z2378,Z2378⟩,Z3321⟩,⟨⟨Z783,Z5145,Z783,Z783⟩,⟨(R u91 Z1584 91),Z6500,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2685 116),Z7460,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1031 116),(R Z5714 u36 36),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R Z6801 u47 47) u111 111),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u10 Z480 10),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1240,Z6045,Z1240,Z1240⟩,⟨(R (R Z2221 u108 108) u111 111),Z6986,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,Z3233⟩,⟨⟨Z680,Z4939,Z680,Z680⟩,⟨(R u21 Z1456 21),Z6290,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2477,(R (R Z7166 u47 47) u111 111),Z2477,Z2477⟩,Z3376⟩,⟨⟨Z822,Z5340,Z822,Z822⟩,⟨Z1628,(R (R Z6584 u47 47) u111 111),Z1628,Z1628⟩,⟨(R u54 Z2764 54),Z7513,(R u54 Z2764 54),(R u54 Z2764 54)⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4115,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z5773 u36 36),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u101 Z1987 101),Z6857,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4825 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6078,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),Z7036,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3270⟩,⟨⟨Z706,Z5005,Z706,Z706⟩,⟨Z1513,Z6341,Z1513,Z1513⟩,⟨(R Z2537 u97 97),(R (R Z7348 u47 47) u111 111),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3443⟩,⟨⟨Z887,(R Z5380 u36 36),Z887,Z887⟩,⟨Z1654,Z6622,Z1654,Z1654⟩,⟨Z2847,(R (R Z7559 u47 47) u111 111),Z2847,Z2847⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z947 27),(R (R Z5465 u22 22) u36 36),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1811,Z6734,Z1811,Z1811⟩,⟨(R Z2884 u52 52),(R (R Z7718 u47 47) u111 111),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z293,(R (R Z4740 u8 8) u72 72),Z293,Z293⟩,⟨Z1173,Z5966,Z1173,Z1173⟩,⟨(R Z2060 u72 72),Z6921,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1383 91),Z6135,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2354 u38 38),Z7084,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3305⟩,⟨⟨Z753,Z5086,Z753,Z753⟩,⟨Z1552,Z6462,Z1552,Z1552⟩,⟨(R u116 Z2630 116),Z7425,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3828,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1013 u52 52),Z5519,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1878 37),Z6781,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2933 121),(R (R Z7810 u47 47) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4770 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1208,Z6007,Z1208,Z1208⟩,⟨(R u10 Z2124 10),Z6950,(R u10 Z2124 10),(R u10 Z2124 10)⟩,Z3181⟩,⟨⟨Z668,(R (R Z4903 u8 8) u72 72),Z668,Z668⟩,⟨(R u27 Z1402 27),Z6250,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2446 44),Z7137,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3327⟩,⟨⟨Z796,Z5235,Z796,Z796⟩,⟨(R u91 Z1591 91),(R (R Z6514 u47 47) u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2689 116),Z7467,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1035 116),Z5737,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6820,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z484 10),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1250 u72 72),Z6053,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2229 44),Z7003,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3246⟩,⟨⟨(R u10 Z684 10),(R Z4958 u22 22),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1483,Z6307,Z1483,Z1483⟩,⟨(R (R Z2484 u108 108) u111 111),Z7311,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3384⟩,⟨⟨(R Z827 u72 72),Z5350,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1640,Z6598,Z1640,Z1640⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z7531,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩,Z3615⟩⟩,⟨⟨⟨Z175,Z4267,Z175,Z175⟩,⟨(R Z1147 u118 118),Z5799,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z2000 101),Z6872,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z565,(R (R Z4831 u8 8) u72 72),Z565,Z565⟩,⟨Z1329,Z6093,Z1329,Z1329⟩,⟨(R u101 Z2307 101),Z7057,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3274⟩,⟨⟨Z713,(R Z5017 u36 36),Z713,Z713⟩,⟨(R Z1524 u22 22),Z6355,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R Z2565 u34 34) u52 52),Z7368,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3449⟩,⟨⟨(R Z905 u22 22),Z5401,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1658,Z6670,Z1658,Z1658⟩,⟨Z2853,Z7652,Z2853,Z2853⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),(R (R Z5470 u22 22) u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1815 u97 97),Z6740,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2893,Z7770,Z2893,Z2893⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4749 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1183,Z5981,Z1183,Z1183⟩,⟨(R u57 Z2070 57),Z6930,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3143 121)⟩,⟨⟨Z634,(R (R (R Z4866 u8 8) u36 36) u72 72),Z634,Z634⟩,⟨(R u91 Z1388 91),(R (R Z6150 u47 47) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2362,(R (R Z7090 u47 47) u111 111),Z2362,Z2362⟩,Z3310⟩,⟨⟨Z764,(R Z5098 u22 22),Z764,Z764⟩,⟨(R u27 Z1559 27),(R (R Z6474 u47 47) u111 111),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2675 116),Z7432,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,Z5570,Z1021,Z1021⟩,⟨(R u101 Z1889 101),Z6787,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2937 121),(R (R Z7848 u47 47) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4785 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1223 u22 22),Z6021,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u98 Z2148 98),Z6957,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3200⟩,⟨⟨(R u10 Z672 10),Z4910,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1424 91),Z6261,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2450,Z7144,Z2450,Z2450⟩,Z3352⟩,⟨⟨(R Z801 u8 8),(R Z5316 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),Z6569,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2695 116),(R (R Z7481 u47 47) u111 111),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5750,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1959 37),Z6827,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4813 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1254,Z6058,Z1254,Z1254⟩,⟨(R u44 Z2236 44),Z7010,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u10 Z688 10),(R Z4965 u22 22),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1500,Z6319,Z1500,Z1500⟩,⟨(R u57 Z2490 57),Z7332,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3390⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5360,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1646,Z6606,Z1646,Z1646⟩,⟨(R Z2827 u53 53),Z7538,(R Z2827 u53 53),(R Z2827 u53 53)⟩,Z3642⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4542,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1151 21),Z5848,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6883,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3052⟩,⟨⟨(R u10 Z576 10),(R (R Z4842 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1354 u74 74),Z6098,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2322 101),Z7066,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3279⟩,⟨⟨(R Z720 u74 74),Z5026,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1530,Z6370,Z1530,Z1530⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7375,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3471⟩,⟨⟨Z913,(R (R Z5421 u22 22) u36 36),Z913,Z913⟩,⟨(R u98 Z1750 98),Z6715,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2857,Z7661,Z2857,Z2857⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,(R (R Z5444 u22 22) u36 36),Z931,Z931⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6722,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2867,(R (R Z7680 u47 47) u111 111),Z2867,Z2867⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4733 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1157,Z5870,Z1157,Z1157⟩,⟨Z2042,Z6890,Z2042,Z2042⟩,(R u57 Z3106 57)⟩,⟨⟨Z596,(R (R Z4852 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1364 27),Z6111,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2333,Z7073,Z2333,Z2333⟩,Z3284⟩,⟨⟨Z726,Z5040,Z726,Z726⟩,⟨Z1540,(R (R Z6382 u47 47) u111 111),Z1540,Z1540⟩,⟨(R Z2616 u52 52),Z7397,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3489⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3816,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z985,(R Z5488 u22 22),Z985,Z985⟩,⟨(R u116 Z1850 116),Z6767,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2904 116),Z7786,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4755 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),Z5987,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2100 121),Z6938,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u54 Z3166 54)⟩,⟨⟨(R Z643 u5 5),(R (R Z4894 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1394,Z6164,Z1394,Z1394⟩,⟨Z2374,Z7112,Z2374,Z2374⟩,Z3316⟩,⟨⟨(R Z775 u111 111),Z5139,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u27 Z1571 27),Z6488,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2682 116),Z7455,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1028 116),Z5691,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1897 101),Z6795,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1234,Z6031,Z1234,Z1234⟩,⟨(R (R Z2217 u108 108) u111 111),(R (R Z6977 u47 47) u111 111),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u10 Z677 10),Z4923,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1430 91),(R (R Z6276 u47 47) u111 111),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2455,Z7161,Z2455,Z2455⟩,Z3372⟩,⟨⟨Z815,Z5328,Z815,Z815⟩,⟨Z1622,Z6578,Z1622,Z1622⟩,⟨(R u101 Z2738 101),Z7506,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3596⟩⟩,⟨⟨⟨Z141,(R (R Z4043 u8 8) u72 72),Z141,Z141⟩,⟨Z1135,(R Z5770 u36 36),Z1135,Z1135⟩,⟨(R u37 Z1974 37),Z6848,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4822 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6070,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z7025,Z2276,Z2276⟩,Z3267⟩,⟨⟨Z700,Z4986,Z700,Z700⟩,⟨Z1507,Z6328,Z1507,Z1507⟩,⟨(R u121 Z2525 121),Z7341,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3418⟩,⟨⟨(R u65 Z866 65),Z5371,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1651,(R (R Z6611 u47 47) u111 111),Z1651,Z1651⟩,⟨Z2839,(R (R Z7552 u47 47) u111 111),Z2839,Z2839⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3747,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z5461 u22 22),Z935,Z935⟩,⟨(R Z1786 u36 36),Z6729,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u54 Z2874 54),(R (R Z7700 u47 47) u111 111),(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4737 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1164 21),Z5956,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2054,(R (R Z6896 u47 47) u111 111),Z2054,Z2054⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4858 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1380 91),Z6123,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),Z7080,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3301⟩,⟨⟨(R Z747 u47 47),Z5077,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1547,Z6398,Z1547,Z1547⟩,⟨(R u116 Z2623 116),Z7405,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R Z5506 u22 22),Z1001,Z1001⟩,⟨(R u98 Z1857 98),(R (R Z6774 u47 47) u111 111),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2930 121),(R (R Z7803 u47 47) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z343,(R (R Z4764 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1200 u85 85),Z5999,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2112 u97 97),Z6945,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u54 Z3175 54)⟩,⟨⟨Z648,(R (R Z4900 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1399 27),Z6240,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2379,Z7122,Z2379,Z2379⟩,Z3323⟩,⟨⟨Z784,Z5168,Z784,Z784⟩,⟨(R u91 Z1585 91),Z6510,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2686 116),Z7462,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1032,Z5734,Z1032,Z1032⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6804,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z481 10),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1242,Z6046,Z1242,Z1242⟩,⟨(R u44 Z2224 44),(R (R Z6987 u47 47) u111 111),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z3234 u47 47)⟩,⟨⟨Z681,(R Z4953 u22 22),Z681,Z681⟩,⟨Z1470,Z6294,Z1470,Z1470⟩,⟨Z2481,Z7296,Z2481,Z2481⟩,Z3378⟩,⟨⟨(R Z824 u72 72),Z5341,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1629,Z6593,Z1629,Z1629⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7516,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4202,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1144 u85 85) u118 118),(R Z5784 u36 36),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u101 Z1988 101),(R (R Z6858 u47 47) u111 111),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z555 91),(R (R Z4826 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,(R (R Z6081 u47 47) u111 111),Z1307,Z1307⟩,⟨(R u37 Z2294 37),Z7053,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3271⟩,⟨⟨Z707,(R Z5012 u36 36),Z707,Z707⟩,⟨Z1516,Z6345,Z1516,Z1516⟩,⟨Z2541,Z7351,Z2541,Z2541⟩,Z3445⟩,⟨⟨Z892,(R Z5381 u36 36),Z892,Z892⟩,⟨Z1655,Z6624,Z1655,Z1655⟩,⟨Z2850,(R (R Z7560 u47 47) u111 111),Z2850,Z2850⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),(R (R Z5466 u22 22) u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1812 u97 97),Z6736,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2890 116),Z7721,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1180,Z5970,Z1180,Z1180⟩,⟨(R Z2061 u72 72),Z6923,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u121 Z3137 121)⟩,⟨⟨Z618,(R (R (R Z4863 u8 8) u36 36) u72 72),Z618,Z618⟩,⟨(R u91 Z1384 91),Z6138,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2355 u38 38),Z7086,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3307⟩,⟨⟨Z755,(R Z5089 u22 22),Z755,Z755⟩,⟨Z1553,Z6470,Z1553,Z1553⟩,⟨Z2639,Z7426,Z2639,Z2639⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u52 52),Z5530,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1879 37),Z6782,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2934 121),(R (R Z7811 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4772 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1210,Z6008,Z1210,Z1210⟩,⟨(R u44 Z2129 44),Z6951,(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3187⟩,⟨⟨Z669,(R Z4906 u22 22),Z669,Z669⟩,⟨(R u91 Z1421 91),Z6252,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),Z7139,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3339⟩,⟨⟨(R Z798 u8 8),(R Z5313 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z6516 u47 47) u111 111),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2690 116),(R (R Z7474 u47 47) u111 111),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1036,Z5747,Z1036,Z1036⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6821,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 Z485 10),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1251 u72 72),Z6054,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2230 44),(R (R Z7004 u47 47) u111 111),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3252⟩,⟨⟨Z685,(R Z4959 u22 22),Z685,Z685⟩,⟨(R Z1494 u85 85),Z6314,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2485 u111 111),Z7312,(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3385⟩,⟨⟨(R Z828 u72 72),Z5351,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1641,Z6599,Z1641,Z1641⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),Z7533,(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩,Z3616⟩⟩,⟨⟨⟨Z181,Z4307,Z181,Z181⟩,⟨Z1148,Z5820,Z1148,Z1148⟩,⟨(R Z2009 u111 111),Z6873,(R Z2009 u111 111),(R Z2009 u111 111)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z567 10),(R (R Z4834 u8 8) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1344,Z6094,Z1344,Z1344⟩,⟨(R u101 Z2310 101),Z7059,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3275⟩,⟨⟨Z717,(R Z5018 u36 36),Z717,Z717⟩,⟨(R Z1526 u22 22),Z6358,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7369,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3463⟩,⟨⟨(R Z906 u22 22),Z5415,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6682 u47 47) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2854,Z7654,Z2854,Z2854⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),(R (R Z5472 u22 22) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1817 u97 97),Z6742,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2894,(R (R Z7771 u47 47) u111 111),Z2894,Z2894⟩⟩,⟨⟨Z298,(R (R Z4751 u8 8) u72 72),Z298,Z298⟩,⟨Z1184,Z5982,Z1184,Z1184⟩,⟨(R u57 Z2076 57),Z6932,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3144 121)⟩,⟨⟨Z637,(R (R (R Z4867 u8 8) u36 36) u72 72),Z637,Z637⟩,⟨(R u91 Z1389 91),(R (R Z6151 u47 47) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2366,Z7093,Z2366,Z2366⟩,Z3312⟩,⟨⟨Z771,(R Z5100 u22 22),Z771,Z771⟩,⟨(R u27 Z1560 27),(R (R Z6475 u47 47) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2676 116),Z7435,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3839,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u116 Z1022 116),Z5594,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1891 101),(R (R Z6788 u47 47) u111 111),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4787 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6022,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u98 Z2160 98),Z6958,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3203⟩,⟨⟨Z673,(R Z4911 u36 36),Z673,Z673⟩,⟨(R u91 Z1425 91),Z6262,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2451,Z7146,Z2451,Z2451⟩,Z3353⟩,⟨⟨(R Z803 u8 8),(R (R Z5317 u22 22) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,Z6570,Z1606,Z1606⟩,⟨(R u116 Z2696 116),(R (R Z7482 u47 47) u111 111),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5751,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1961 37),Z6830,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u27 Z524 27),(R (R Z4814 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6065,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2239 44),(R (R Z7011 u47 47) u111 111),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u10 Z689 10),Z4968,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1501,Z6320,Z1501,Z1501⟩,⟨(R u57 Z2497 57),Z7334,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3412⟩,⟨⟨(R u1 Z840 1),Z5361,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1647,Z6607,Z1647,Z1647⟩,⟨(R Z2828 u53 53),Z7540,(R Z2828 u53 53),(R Z2828 u53 53)⟩,Z3644⟩⟩,⟨⟨⟨Z191,Z4546,Z191,Z191⟩,⟨(R u21 Z1152 21),Z5849,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6885,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4845 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1355,Z6106,Z1355,Z1355⟩,⟨(R Z2325 u111 111),Z7067,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3280⟩,⟨⟨(R Z722 u74 74),Z5029,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1531,Z6371,Z1531,Z1531⟩,⟨(R u98 Z2587 98),Z7376,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3472⟩,⟨⟨Z914,(R Z5432 u22 22),Z914,Z914⟩,⟨(R u98 Z1751 98),Z6716,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2859,(R (R Z7662 u47 47) u111 111),Z2859,Z2859⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3743,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,(R Z5450 u22 22),Z932,Z932⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6723,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2868,(R (R Z7681 u47 47) u111 111),Z2868,Z2868⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4734 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1158,Z5871,Z1158,Z1158⟩,⟨Z2045,Z6892,Z2045,Z2045⟩,(R u57 Z3111 57)⟩,⟨⟨Z608,(R (R Z4855 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1377 27),Z6114,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2335,Z7074,Z2335,Z2335⟩,Z3292⟩,⟨⟨Z727,(R Z5073 u22 22),Z727,Z727⟩,⟨Z1541,(R (R Z6384 u47 47) u111 111),Z1541,Z1541⟩,⟨(R Z2618 u52 52),Z7399,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨Z989,(R Z5490 u22 22),Z989,Z989⟩,⟨Z1851,Z6768,Z1851,Z1851⟩,⟨Z2905,(R (R Z7789 u47 47) u111 111),Z2905,Z2905⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4756 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),Z5994,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2102 121),Z6940,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u54 Z3172 54)⟩,⟨⟨(R Z644 u5 5),(R (R Z4896 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1395 27),Z6166,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2376,(R (R Z7113 u47 47) u111 111),Z2376,Z2376⟩,Z3317⟩,⟨⟨(R Z776 u111 111),Z5140,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u27 Z1572 27),Z6497,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2683 116),(R (R Z7456 u47 47) u111 111),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R Z5709 u36 36),Z1029,Z1029⟩,⟨(R u101 Z1901 101),Z6798,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z466 10),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1236,Z6032,Z1236,Z1236⟩,⟨(R (R Z2219 u108 108) u111 111),Z6980,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u10 Z678 10),(R Z4927 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1447,Z6285,Z1447,Z1447⟩,⟨Z2475,Z7162,Z2475,Z2475⟩,Z3373⟩,⟨⟨Z816,Z5329,Z816,Z816⟩,⟨Z1623,Z6579,Z1623,Z1623⟩,⟨(R u101 Z2740 101),(R (R Z7507 u47 47) u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3598⟩⟩,⟨⟨⟨Z149,Z4051,Z149,Z149⟩,⟨Z1138,(R Z5771 u36 36),Z1138,Z1138⟩,⟨(R Z1983 u47 47),Z6850,(R Z1983 u47 47),(R Z1983 u47 47)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4823 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6071,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2281 37),(R (R Z7029 u47 47) u111 111),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3268⟩,⟨⟨Z701,Z4987,Z701,Z701⟩,⟨Z1510,(R (R Z6330 u47 47) u111 111),Z1510,Z1510⟩,⟨(R u121 Z2529 121),Z7344,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3420⟩,⟨⟨(R Z878 u85 85),Z5372,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1652,(R (R Z6612 u47 47) u111 111),Z1652,Z1652⟩,⟨Z2841,Z7555,Z2841,Z2841⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3749,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),(R Z5462 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1787 u36 36),Z6732,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u54 Z2875 54),Z7703,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4738 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1167,Z5958,Z1167,Z1167⟩,⟨Z2058,Z6899,Z2058,Z2058⟩,(R u57 Z3124 57)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z4859 u8 8) u36 36) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z6126,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),Z7081,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3302⟩,⟨⟨Z751,Z5084,Z751,Z751⟩,⟨Z1548,Z6458,Z1548,Z1548⟩,⟨(R u116 Z2626 116),(R (R Z7406 u47 47) u111 111),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3825,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1003,(R Z5507 u22 22),Z1003,Z1003⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6777,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u121 Z2931 121),Z7806,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4766 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1201,Z6005,Z1201,Z1201⟩,⟨Z2117,Z6947,Z2117,Z2117⟩,(R u54 Z3176 54)⟩,⟨⟨Z665,(R (R Z4901 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1400 27),Z6246,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2380,(R (R Z7123 u47 47) u111 111),Z2380,Z2380⟩,Z3325⟩,⟨⟨Z787,Z5174,Z787,Z787⟩,⟨(R u91 Z1586 91),Z6511,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2687 116),(R (R Z7463 u47 47) u111 111),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1033 116),Z5735,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1933 101),Z6805,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z482 10),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1248 u72 72),Z6047,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2226 44),Z6990,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3236 u47 47)⟩,⟨⟨(R u10 Z682 10),(R (R Z4956 u22 22) u36 36),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1476,Z6305,Z1476,Z1476⟩,⟨(R (R Z2482 u108 108) u111 111),(R (R Z7302 u47 47) u111 111),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3380⟩,⟨⟨(R Z825 u72 72),Z5345,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1631,Z6594,Z1631,Z1631⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R (R Z7517 u47 47) u111 111),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩,Z3613⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4218,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5789,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1996 101),Z6861,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z557 91),(R (R Z4827 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u10 Z1319 10),(R (R Z6082 u47 47) u111 111),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u37 Z2296 37),Z7054,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3272⟩,⟨⟨Z711,(R Z5013 u36 36),Z711,Z711⟩,⟨Z1519,Z6346,Z1519,Z1519⟩,⟨(R u54 Z2548 54),Z7362,(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3446⟩,⟨⟨Z898,Z5397,Z898,Z898⟩,⟨Z1656,Z6626,Z1656,Z1656⟩,⟨Z2851,Z7566,Z2851,Z2851⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),(R (R Z5467 u22 22) u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1813 u97 97),Z6737,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 Z2891 116),(R (R Z7725 u47 47) u111 111),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4744 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1181,Z5974,Z1181,Z1181⟩,⟨(R Z2062 u72 72),Z6924,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 Z3138 121)⟩,⟨⟨Z628,(R (R (R Z4864 u8 8) u36 36) u72 72),Z628,Z628⟩,⟨(R u91 Z1385 91),Z6146,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2356,Z7087,Z2356,Z2356⟩,Z3308⟩,⟨⟨Z758,(R Z5090 u22 22),Z758,Z758⟩,⟨(R u27 Z1554 27),Z6472,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2646,Z7428,Z2646,Z2646⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,Z5540,Z1016,Z1016⟩,⟨(R u37 Z1882 37),Z6784,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2935 121),(R (R Z7835 u47 47) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z352,(R (R Z4773 u8 8) u72 72),Z352,Z352⟩,⟨Z1219,(R (R Z6010 u47 47) u111 111),Z1219,Z1219⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6953,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z3194⟩,⟨⟨Z670,Z4907,Z670,Z670⟩,⟨(R u91 Z1422 91),Z6258,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2448 44),(R (R Z7140 u47 47) u111 111),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3341⟩,⟨⟨(R Z799 u8 8),(R Z5314 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z6525,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2692 116),Z7477,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1053 21),Z5748,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1940 101),Z6823,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z515 27),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1252 u72 72),Z6055,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2233 44),Z7007,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3259⟩,⟨⟨Z686,(R Z4963 u22 22),Z686,Z686⟩,⟨(R Z1495 u85 85),Z6317,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2486 u108 108) u111 111),(R (R Z7315 u47 47) u111 111),(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3386⟩,⟨⟨(R Z829 u72 72),Z5352,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1642,Z6600,Z1642,Z1642⟩,⟨Z2806,(R (R Z7534 u47 47) u111 111),Z2806,Z2806⟩,Z3619⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4355 u22 22),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1149 21),Z5845,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2011,(R (R Z6876 u47 47) u111 111),Z2011,Z2011⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z570,(R (R Z4836 u8 8) u72 72),Z570,Z570⟩,⟨Z1348,Z6095,Z1348,Z1348⟩,⟨(R u101 Z2311 101),Z7060,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3277⟩,⟨⟨(R Z718 u74 74),Z5021,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1528,Z6366,Z1528,Z1528⟩,⟨(R u116 Z2571 116),Z7371,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3469⟩,⟨⟨(R Z908 u22 22),Z5416,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6710,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2855,(R (R Z7655 u47 47) u111 111),Z2855,Z2855⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),(R Z5473 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1845 98),(R (R Z6743 u47 47) u111 111),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2895,Z7774,Z2895,Z2895⟩⟩,⟨⟨Z300,(R (R Z4752 u8 8) u72 72),Z300,Z300⟩,⟨Z1193,Z5984,Z1193,Z1193⟩,⟨(R u57 Z2083 57),Z6934,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z639 u5 5),(R (R Z4885 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1390 91),(R (R Z6152 u47 47) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,Z7094,Z2367,Z2367⟩,Z3313⟩,⟨⟨(R Z772 u111 111),(R Z5105 u36 36),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u27 Z1564 27),(R (R Z6476 u47 47) u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2677 116),Z7438,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3840,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u116 Z1025 116),Z5596,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1892 101),Z6791,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4788 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6026,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6973,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R Z3205 u118 118)⟩,⟨⟨Z674,Z4917,Z674,Z674⟩,⟨(R u91 Z1426 91),Z6263,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2452 44),(R (R Z7147 u47 47) u111 111),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3355⟩,⟨⟨Z806,(R Z5320 u22 22),Z806,Z806⟩,⟨Z1614,Z6571,Z1614,Z1614⟩,⟨(R u116 Z2697 116),Z7488,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z5757 u36 36),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1962 37),Z6833,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4815 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6066,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2242 44),Z7014,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3264⟩,⟨⟨(R u10 Z690 10),Z4972,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1503,Z6325,Z1503,Z1503⟩,⟨(R u121 Z2516 121),Z7335,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3413⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5362,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1648,Z6608,Z1648,Z1648⟩,⟨(R Z2829 u53 53),(R (R Z7541 u47 47) u111 111),(R Z2829 u53 53),(R Z2829 u53 53)⟩,Z3645⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4710,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1154,Z5850,Z1154,Z1154⟩,⟨(R (R Z2035 u8 8) u38 38),Z6886,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u116 Z3089 116)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4847 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1356 u74 74),Z6108,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2329,Z7068,Z2329,Z2329⟩,Z3281⟩,⟨⟨(R Z723 u74 74),Z5033,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1534,Z6372,Z1534,Z1534⟩,⟨Z2594,(R (R Z7383 u47 47) u111 111),Z2594,Z2594⟩,Z3473⟩,⟨⟨Z925,(R (R Z5433 u22 22) u36 36),Z925,Z925⟩,⟨(R u98 Z1758 98),Z6717,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u54 Z2861 54),Z7665,(R u54 Z2861 54),(R u54 Z2861 54)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31517 ok31517)
